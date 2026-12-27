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
lean_object* l_Lean_Elab_Command_elabCommandTopLevel(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Parser_isTerminalCommand(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* l_IO_FS_readFile(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_instFromJsonModuleArtifacts_fromJson(lean_object*);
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
lean_object* l_IO_FS_writeFile(lean_object*, lean_object*);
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
lean_object* l_Lean_runInitAttrsForModules(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Language_Snapshot_transform(lean_object*, lean_object*);
lean_object* l_Lean_Language_SnapshotTask_transformWith___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Linter_recordLints(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
lean_object* l_Lean_writeModule(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageLog_reportedPlusUnreported(lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Parser_parseHeader(lean_object*, lean_object*);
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
lean_object* l_Lean_Firefox_Profile_export(lean_object*, double, lean_object*, lean_object*);
lean_object* l_Lean_Firefox_instToJsonProfile_toJson(lean_object*);
extern lean_object* l_Lean_trace_profiler_serve;
lean_object* l_Lean_Firefox_Profile_serve(lean_object*);
lean_object* l_Lean_Server_findModuleRefs(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Server_ModuleRefs_toLspModuleRefs(lean_object*);
lean_object* l_Lean_Server_collectImports(lean_object*);
lean_object* l_Lean_Server_instToJsonIlean_toJson(lean_object*);
lean_object* l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_displayStats(lean_object*);
extern lean_object* l_Lean_Linter_codeQualityLogExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Language_SnapshotTree_runAndReport(lean_object*, lean_object*, uint8_t, lean_object*);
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
lean_object* l_Lean_withImporting___redArg(lean_object*);
extern lean_object* l_Lean_internal_cmdlineSnapshots;
lean_object* l_Lean_restrictMetaIfRequested(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unexpected internal error: "};
static const lean_object* l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_elabCommandAtFrontend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_elabCommandAtFrontend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Frontend_processCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "parsing"};
static const lean_object* l_Lean_Elab_Frontend_processCommand___closed__0 = (const lean_object*)&l_Lean_Elab_Frontend_processCommand___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommands(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommands(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommands___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_process___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_process___closed__0 = (const lean_object*)&l_Lean_Elab_process___closed__0_value;
static const lean_ctor_object l_Lean_Elab_process___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_process___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_process___closed__1 = (const lean_object*)&l_Lean_Elab_process___closed__1_value;
static const lean_string_object l_Lean_Elab_process___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "<input>"};
static const lean_object* l_Lean_Elab_process___closed__2 = (const lean_object*)&l_Lean_Elab_process___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_process(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_setMainModule(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_snap"};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__0 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 190, 236, 193, 206, 64, 207, 210)}};
static const lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1 = (const lean_object*)&l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint32_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__5(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3(lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend(lean_object*, lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___redArg(lean_object* v_commandState_1_, lean_object* v_a_2_){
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
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = lean_st_ref_put(v_a_2_, v___x_13_);
v___x_15_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_15_, 0, v___x_11_);
return v___x_15_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___redArg___boxed(lean_object* v_commandState_19_, lean_object* v_a_20_, lean_object* v_a_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_Elab_Frontend_setCommandState___redArg(v_commandState_19_, v_a_20_);
lean_dec(v_a_20_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState(lean_object* v_commandState_23_, lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_Lean_Elab_Frontend_setCommandState___redArg(v_commandState_23_, v_a_25_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setCommandState___boxed(lean_object* v_commandState_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lean_Elab_Frontend_setCommandState(v_commandState_28_, v_a_29_, v_a_30_);
lean_dec(v_a_30_);
lean_dec_ref(v_a_29_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___redArg(lean_object* v_x_34_, lean_object* v_a_35_, lean_object* v_a_36_){
_start:
{
lean_object* v___x_38_; lean_object* v_fileName_39_; lean_object* v_fileMap_40_; lean_object* v_commandState_41_; lean_object* v_cmdPos_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v___x_48_; uint8_t v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_38_ = lean_st_ref_get(v_a_36_);
v_fileName_39_ = lean_ctor_get(v_a_35_, 1);
v_fileMap_40_ = lean_ctor_get(v_a_35_, 2);
v_commandState_41_ = lean_ctor_get(v___x_38_, 0);
lean_inc_ref(v_commandState_41_);
v_cmdPos_42_ = lean_ctor_get(v___x_38_, 2);
lean_inc(v_cmdPos_42_);
lean_dec(v___x_38_);
v___x_43_ = lean_unsigned_to_nat(0u);
v___x_44_ = lean_box(0);
v___x_45_ = lean_box(0);
v___x_46_ = l_Lean_firstFrontendMacroScope;
v___x_47_ = lean_box(0);
v___x_48_ = 0;
v___x_49_ = 0;
lean_inc_ref(v_fileMap_40_);
lean_inc_ref(v_fileName_39_);
v___x_50_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_50_, 0, v_fileName_39_);
lean_ctor_set(v___x_50_, 1, v_fileMap_40_);
lean_ctor_set(v___x_50_, 2, v___x_43_);
lean_ctor_set(v___x_50_, 3, v_cmdPos_42_);
lean_ctor_set(v___x_50_, 4, v___x_44_);
lean_ctor_set(v___x_50_, 5, v___x_45_);
lean_ctor_set(v___x_50_, 6, v___x_46_);
lean_ctor_set(v___x_50_, 7, v___x_47_);
lean_ctor_set(v___x_50_, 8, v___x_45_);
lean_ctor_set(v___x_50_, 9, v___x_45_);
lean_ctor_set_uint8(v___x_50_, sizeof(void*)*10, v___x_48_);
lean_ctor_set_uint8(v___x_50_, sizeof(void*)*10 + 1, v___x_49_);
v___x_51_ = lean_st_mk_ref(v_commandState_41_);
lean_inc(v___x_51_);
v___x_52_ = lean_apply_3(v_x_34_, v___x_50_, v___x_51_, lean_box(0));
if (lean_ptr_tag(v___x_52_) == 0)
{
lean_object* v_a_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_62_; 
v_a_53_ = lean_ctor_get(v___x_52_, 0);
lean_inc(v_a_53_);
lean_dec_ref_known(v___x_52_, 1);
v___x_54_ = lean_st_ref_get(v___x_51_);
lean_dec(v___x_51_);
v___x_55_ = l_Lean_Elab_Frontend_setCommandState___redArg(v___x_54_, v_a_36_);
v_isSharedCheck_62_ = !lean_is_exclusive(v___x_55_);
if (v_isSharedCheck_62_ == 0)
{
lean_object* v_unused_63_; 
v_unused_63_ = lean_ctor_get(v___x_55_, 0);
lean_dec(v_unused_63_);
v___x_57_ = v___x_55_;
v_isShared_58_ = v_isSharedCheck_62_;
goto v_resetjp_56_;
}
else
{
lean_dec(v___x_55_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_62_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v___x_60_; 
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 0, v_a_53_);
v___x_60_ = v___x_57_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v_a_53_);
v___x_60_ = v_reuseFailAlloc_61_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
return v___x_60_;
}
}
}
else
{
lean_object* v_a_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_76_; 
lean_dec(v___x_51_);
v_a_64_ = lean_ctor_get(v___x_52_, 0);
v_isSharedCheck_76_ = !lean_is_exclusive(v___x_52_);
if (v_isSharedCheck_76_ == 0)
{
v___x_66_ = v___x_52_;
v_isShared_67_ = v_isSharedCheck_76_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_a_64_);
lean_dec(v___x_52_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_76_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_74_; 
v___x_68_ = l_Lean_Exception_toMessageData(v_a_64_);
lean_dec(v_a_64_);
v___x_69_ = l_Lean_MessageData_toString(v___x_68_);
v___x_70_ = ((lean_object*)(l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0));
v___x_71_ = lean_string_append(v___x_70_, v___x_69_);
lean_dec_ref(v___x_69_);
v___x_72_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_72_, 0, v___x_71_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 0, v___x_72_);
v___x_74_ = v___x_66_;
goto v_reusejp_73_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v___x_72_);
v___x_74_ = v_reuseFailAlloc_75_;
goto v_reusejp_73_;
}
v_reusejp_73_:
{
return v___x_74_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___redArg___boxed(lean_object* v_x_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_Lean_Elab_Frontend_runCommandElabM___redArg(v_x_77_, v_a_78_, v_a_79_);
lean_dec(v_a_79_);
lean_dec_ref(v_a_78_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM(lean_object* v_00_u03b1_82_, lean_object* v_x_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v___x_87_; lean_object* v_fileName_88_; lean_object* v_fileMap_89_; lean_object* v_commandState_90_; lean_object* v_cmdPos_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; uint8_t v___x_97_; uint8_t v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_87_ = lean_st_ref_get(v_a_85_);
v_fileName_88_ = lean_ctor_get(v_a_84_, 1);
v_fileMap_89_ = lean_ctor_get(v_a_84_, 2);
v_commandState_90_ = lean_ctor_get(v___x_87_, 0);
lean_inc_ref(v_commandState_90_);
v_cmdPos_91_ = lean_ctor_get(v___x_87_, 2);
lean_inc(v_cmdPos_91_);
lean_dec(v___x_87_);
v___x_92_ = lean_unsigned_to_nat(0u);
v___x_93_ = lean_box(0);
v___x_94_ = lean_box(0);
v___x_95_ = l_Lean_firstFrontendMacroScope;
v___x_96_ = lean_box(0);
v___x_97_ = 0;
v___x_98_ = 0;
lean_inc_ref(v_fileMap_89_);
lean_inc_ref(v_fileName_88_);
v___x_99_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_99_, 0, v_fileName_88_);
lean_ctor_set(v___x_99_, 1, v_fileMap_89_);
lean_ctor_set(v___x_99_, 2, v___x_92_);
lean_ctor_set(v___x_99_, 3, v_cmdPos_91_);
lean_ctor_set(v___x_99_, 4, v___x_93_);
lean_ctor_set(v___x_99_, 5, v___x_94_);
lean_ctor_set(v___x_99_, 6, v___x_95_);
lean_ctor_set(v___x_99_, 7, v___x_96_);
lean_ctor_set(v___x_99_, 8, v___x_94_);
lean_ctor_set(v___x_99_, 9, v___x_94_);
lean_ctor_set_uint8(v___x_99_, sizeof(void*)*10, v___x_97_);
lean_ctor_set_uint8(v___x_99_, sizeof(void*)*10 + 1, v___x_98_);
v___x_100_ = lean_st_mk_ref(v_commandState_90_);
lean_inc(v___x_100_);
v___x_101_ = lean_apply_3(v_x_83_, v___x_99_, v___x_100_, lean_box(0));
if (lean_ptr_tag(v___x_101_) == 0)
{
lean_object* v_a_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_111_; 
v_a_102_ = lean_ctor_get(v___x_101_, 0);
lean_inc(v_a_102_);
lean_dec_ref_known(v___x_101_, 1);
v___x_103_ = lean_st_ref_get(v___x_100_);
lean_dec(v___x_100_);
v___x_104_ = l_Lean_Elab_Frontend_setCommandState___redArg(v___x_103_, v_a_85_);
v_isSharedCheck_111_ = !lean_is_exclusive(v___x_104_);
if (v_isSharedCheck_111_ == 0)
{
lean_object* v_unused_112_; 
v_unused_112_ = lean_ctor_get(v___x_104_, 0);
lean_dec(v_unused_112_);
v___x_106_ = v___x_104_;
v_isShared_107_ = v_isSharedCheck_111_;
goto v_resetjp_105_;
}
else
{
lean_dec(v___x_104_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_111_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
lean_object* v___x_109_; 
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 0, v_a_102_);
v___x_109_ = v___x_106_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v_a_102_);
v___x_109_ = v_reuseFailAlloc_110_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
return v___x_109_;
}
}
}
else
{
lean_object* v_a_113_; lean_object* v___x_115_; uint8_t v_isShared_116_; uint8_t v_isSharedCheck_125_; 
lean_dec(v___x_100_);
v_a_113_ = lean_ctor_get(v___x_101_, 0);
v_isSharedCheck_125_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_125_ == 0)
{
v___x_115_ = v___x_101_;
v_isShared_116_ = v_isSharedCheck_125_;
goto v_resetjp_114_;
}
else
{
lean_inc(v_a_113_);
lean_dec(v___x_101_);
v___x_115_ = lean_box(0);
v_isShared_116_ = v_isSharedCheck_125_;
goto v_resetjp_114_;
}
v_resetjp_114_:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_123_; 
v___x_117_ = l_Lean_Exception_toMessageData(v_a_113_);
lean_dec(v_a_113_);
v___x_118_ = l_Lean_MessageData_toString(v___x_117_);
v___x_119_ = ((lean_object*)(l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0));
v___x_120_ = lean_string_append(v___x_119_, v___x_118_);
lean_dec_ref(v___x_118_);
v___x_121_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 0, v___x_121_);
v___x_123_ = v___x_115_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v___x_121_);
v___x_123_ = v_reuseFailAlloc_124_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
return v___x_123_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_runCommandElabM___boxed(lean_object* v_00_u03b1_126_, lean_object* v_x_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Lean_Elab_Frontend_runCommandElabM(v_00_u03b1_126_, v_x_127_, v_a_128_, v_a_129_);
lean_dec(v_a_129_);
lean_dec_ref(v_a_128_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_elabCommandAtFrontend(lean_object* v_stx_132_, lean_object* v_a_133_, lean_object* v_a_134_){
_start:
{
lean_object* v___x_136_; lean_object* v_fileName_137_; lean_object* v_fileMap_138_; lean_object* v_commandState_139_; lean_object* v_cmdPos_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; uint8_t v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_136_ = lean_st_ref_get(v_a_134_);
v_fileName_137_ = lean_ctor_get(v_a_133_, 1);
v_fileMap_138_ = lean_ctor_get(v_a_133_, 2);
v_commandState_139_ = lean_ctor_get(v___x_136_, 0);
lean_inc_ref(v_commandState_139_);
v_cmdPos_140_ = lean_ctor_get(v___x_136_, 2);
lean_inc(v_cmdPos_140_);
lean_dec(v___x_136_);
v___x_141_ = lean_unsigned_to_nat(0u);
v___x_142_ = lean_box(0);
v___x_143_ = lean_box(0);
v___x_144_ = l_Lean_firstFrontendMacroScope;
v___x_145_ = lean_box(0);
v___x_146_ = 0;
v___x_147_ = 0;
lean_inc_ref(v_fileMap_138_);
lean_inc_ref(v_fileName_137_);
v___x_148_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_148_, 0, v_fileName_137_);
lean_ctor_set(v___x_148_, 1, v_fileMap_138_);
lean_ctor_set(v___x_148_, 2, v___x_141_);
lean_ctor_set(v___x_148_, 3, v_cmdPos_140_);
lean_ctor_set(v___x_148_, 4, v___x_142_);
lean_ctor_set(v___x_148_, 5, v___x_143_);
lean_ctor_set(v___x_148_, 6, v___x_144_);
lean_ctor_set(v___x_148_, 7, v___x_145_);
lean_ctor_set(v___x_148_, 8, v___x_143_);
lean_ctor_set(v___x_148_, 9, v___x_143_);
lean_ctor_set_uint8(v___x_148_, sizeof(void*)*10, v___x_146_);
lean_ctor_set_uint8(v___x_148_, sizeof(void*)*10 + 1, v___x_147_);
v___x_149_ = lean_st_mk_ref(v_commandState_139_);
v___x_150_ = l_Lean_Elab_Command_elabCommandTopLevel(v_stx_132_, v___x_148_, v___x_149_);
lean_dec_ref_known(v___x_148_, 10);
if (lean_ptr_tag(v___x_150_) == 0)
{
lean_object* v_a_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_160_; 
v_a_151_ = lean_ctor_get(v___x_150_, 0);
lean_inc(v_a_151_);
lean_dec_ref_known(v___x_150_, 1);
v___x_152_ = lean_st_ref_get(v___x_149_);
lean_dec(v___x_149_);
v___x_153_ = l_Lean_Elab_Frontend_setCommandState___redArg(v___x_152_, v_a_134_);
v_isSharedCheck_160_ = !lean_is_exclusive(v___x_153_);
if (v_isSharedCheck_160_ == 0)
{
lean_object* v_unused_161_; 
v_unused_161_ = lean_ctor_get(v___x_153_, 0);
lean_dec(v_unused_161_);
v___x_155_ = v___x_153_;
v_isShared_156_ = v_isSharedCheck_160_;
goto v_resetjp_154_;
}
else
{
lean_dec(v___x_153_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_160_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_158_; 
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 0, v_a_151_);
v___x_158_ = v___x_155_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_a_151_);
v___x_158_ = v_reuseFailAlloc_159_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
return v___x_158_;
}
}
}
else
{
lean_object* v_a_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_174_; 
lean_dec(v___x_149_);
v_a_162_ = lean_ctor_get(v___x_150_, 0);
v_isSharedCheck_174_ = !lean_is_exclusive(v___x_150_);
if (v_isSharedCheck_174_ == 0)
{
v___x_164_ = v___x_150_;
v_isShared_165_ = v_isSharedCheck_174_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_a_162_);
lean_dec(v___x_150_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_174_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_172_; 
v___x_166_ = l_Lean_Exception_toMessageData(v_a_162_);
lean_dec(v_a_162_);
v___x_167_ = l_Lean_MessageData_toString(v___x_166_);
v___x_168_ = ((lean_object*)(l_Lean_Elab_Frontend_runCommandElabM___redArg___closed__0));
v___x_169_ = lean_string_append(v___x_168_, v___x_167_);
lean_dec_ref(v___x_167_);
v___x_170_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_170_, 0, v___x_169_);
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 0, v___x_170_);
v___x_172_ = v___x_164_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_170_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
return v___x_172_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_elabCommandAtFrontend___boxed(lean_object* v_stx_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l_Lean_Elab_Frontend_elabCommandAtFrontend(v_stx_175_, v_a_176_, v_a_177_);
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___redArg(lean_object* v_a_180_){
_start:
{
lean_object* v___x_182_; lean_object* v_parserState_183_; lean_object* v_commandState_184_; lean_object* v_commands_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_196_; 
v___x_182_ = lean_st_ref_take(v_a_180_);
v_parserState_183_ = lean_ctor_get(v___x_182_, 1);
v_commandState_184_ = lean_ctor_get(v___x_182_, 0);
v_commands_185_ = lean_ctor_get(v___x_182_, 3);
v_isSharedCheck_196_ = !lean_is_exclusive(v___x_182_);
if (v_isSharedCheck_196_ == 0)
{
lean_object* v_unused_197_; 
v_unused_197_ = lean_ctor_get(v___x_182_, 2);
lean_dec(v_unused_197_);
v___x_187_ = v___x_182_;
v_isShared_188_ = v_isSharedCheck_196_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_commands_185_);
lean_inc(v_parserState_183_);
lean_inc(v_commandState_184_);
lean_dec(v___x_182_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_196_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v_pos_189_; lean_object* v___x_190_; lean_object* v___x_192_; 
v_pos_189_ = lean_ctor_get(v_parserState_183_, 0);
lean_inc(v_pos_189_);
v___x_190_ = lean_box(0);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 2, v_pos_189_);
v___x_192_ = v___x_187_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_commandState_184_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_parserState_183_);
lean_ctor_set(v_reuseFailAlloc_195_, 2, v_pos_189_);
lean_ctor_set(v_reuseFailAlloc_195_, 3, v_commands_185_);
v___x_192_ = v_reuseFailAlloc_195_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_193_ = lean_st_ref_put(v_a_180_, v___x_192_);
v___x_194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_194_, 0, v___x_190_);
return v___x_194_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___redArg___boxed(lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v_res_200_; 
v_res_200_ = l_Lean_Elab_Frontend_updateCmdPos___redArg(v_a_198_);
lean_dec(v_a_198_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos(lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
lean_object* v___x_204_; 
v___x_204_ = l_Lean_Elab_Frontend_updateCmdPos___redArg(v_a_202_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_updateCmdPos___boxed(lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l_Lean_Elab_Frontend_updateCmdPos(v_a_205_, v_a_206_);
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___redArg(lean_object* v_a_209_){
_start:
{
lean_object* v___x_211_; lean_object* v_parserState_212_; lean_object* v___x_213_; 
v___x_211_ = lean_st_ref_get(v_a_209_);
v_parserState_212_ = lean_ctor_get(v___x_211_, 1);
lean_inc_ref(v_parserState_212_);
lean_dec(v___x_211_);
v___x_213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_213_, 0, v_parserState_212_);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___redArg___boxed(lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
lean_object* v_res_216_; 
v_res_216_ = l_Lean_Elab_Frontend_getParserState___redArg(v_a_214_);
lean_dec(v_a_214_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState(lean_object* v_a_217_, lean_object* v_a_218_){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = l_Lean_Elab_Frontend_getParserState___redArg(v_a_218_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getParserState___boxed(lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l_Lean_Elab_Frontend_getParserState(v_a_221_, v_a_222_);
lean_dec(v_a_222_);
lean_dec_ref(v_a_221_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___redArg(lean_object* v_a_225_){
_start:
{
lean_object* v___x_227_; lean_object* v_commandState_228_; lean_object* v___x_229_; 
v___x_227_ = lean_st_ref_get(v_a_225_);
v_commandState_228_ = lean_ctor_get(v___x_227_, 0);
lean_inc_ref(v_commandState_228_);
lean_dec(v___x_227_);
v___x_229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_229_, 0, v_commandState_228_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___redArg___boxed(lean_object* v_a_230_, lean_object* v_a_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l_Lean_Elab_Frontend_getCommandState___redArg(v_a_230_);
lean_dec(v_a_230_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState(lean_object* v_a_233_, lean_object* v_a_234_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = l_Lean_Elab_Frontend_getCommandState___redArg(v_a_234_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getCommandState___boxed(lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = l_Lean_Elab_Frontend_getCommandState(v_a_237_, v_a_238_);
lean_dec(v_a_238_);
lean_dec_ref(v_a_237_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___redArg(lean_object* v_ps_241_, lean_object* v_a_242_){
_start:
{
lean_object* v___x_244_; lean_object* v_commandState_245_; lean_object* v_cmdPos_246_; lean_object* v_commands_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_257_; 
v___x_244_ = lean_st_ref_take(v_a_242_);
v_commandState_245_ = lean_ctor_get(v___x_244_, 0);
v_cmdPos_246_ = lean_ctor_get(v___x_244_, 2);
v_commands_247_ = lean_ctor_get(v___x_244_, 3);
v_isSharedCheck_257_ = !lean_is_exclusive(v___x_244_);
if (v_isSharedCheck_257_ == 0)
{
lean_object* v_unused_258_; 
v_unused_258_ = lean_ctor_get(v___x_244_, 1);
lean_dec(v_unused_258_);
v___x_249_ = v___x_244_;
v_isShared_250_ = v_isSharedCheck_257_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_commands_247_);
lean_inc(v_cmdPos_246_);
lean_inc(v_commandState_245_);
lean_dec(v___x_244_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_257_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_251_ = lean_box(0);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 1, v_ps_241_);
v___x_253_ = v___x_249_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_commandState_245_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_ps_241_);
lean_ctor_set(v_reuseFailAlloc_256_, 2, v_cmdPos_246_);
lean_ctor_set(v_reuseFailAlloc_256_, 3, v_commands_247_);
v___x_253_ = v_reuseFailAlloc_256_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = lean_st_ref_put(v_a_242_, v___x_253_);
v___x_255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_255_, 0, v___x_251_);
return v___x_255_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___redArg___boxed(lean_object* v_ps_259_, lean_object* v_a_260_, lean_object* v_a_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_Lean_Elab_Frontend_setParserState___redArg(v_ps_259_, v_a_260_);
lean_dec(v_a_260_);
return v_res_262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState(lean_object* v_ps_263_, lean_object* v_a_264_, lean_object* v_a_265_){
_start:
{
lean_object* v___x_267_; 
v___x_267_ = l_Lean_Elab_Frontend_setParserState___redArg(v_ps_263_, v_a_265_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setParserState___boxed(lean_object* v_ps_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l_Lean_Elab_Frontend_setParserState(v_ps_268_, v_a_269_, v_a_270_);
lean_dec(v_a_270_);
lean_dec_ref(v_a_269_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___redArg(lean_object* v_msgs_273_, lean_object* v_a_274_){
_start:
{
lean_object* v___x_276_; lean_object* v_commandState_277_; lean_object* v_parserState_278_; lean_object* v_cmdPos_279_; lean_object* v_commands_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_310_; 
v___x_276_ = lean_st_ref_take(v_a_274_);
v_commandState_277_ = lean_ctor_get(v___x_276_, 0);
v_parserState_278_ = lean_ctor_get(v___x_276_, 1);
v_cmdPos_279_ = lean_ctor_get(v___x_276_, 2);
v_commands_280_ = lean_ctor_get(v___x_276_, 3);
v_isSharedCheck_310_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_310_ == 0)
{
v___x_282_ = v___x_276_;
v_isShared_283_ = v_isSharedCheck_310_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_commands_280_);
lean_inc(v_cmdPos_279_);
lean_inc(v_parserState_278_);
lean_inc(v_commandState_277_);
lean_dec(v___x_276_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_310_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v_env_284_; lean_object* v_scopes_285_; lean_object* v_usedQuotCtxts_286_; lean_object* v_nextMacroScope_287_; lean_object* v_maxRecDepth_288_; lean_object* v_ngen_289_; lean_object* v_auxDeclNGen_290_; lean_object* v_infoState_291_; lean_object* v_traceState_292_; lean_object* v_snapshotTasks_293_; lean_object* v_prevLinterStates_294_; lean_object* v_codeQualityEntryTasks_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_308_; 
v_env_284_ = lean_ctor_get(v_commandState_277_, 0);
v_scopes_285_ = lean_ctor_get(v_commandState_277_, 2);
v_usedQuotCtxts_286_ = lean_ctor_get(v_commandState_277_, 3);
v_nextMacroScope_287_ = lean_ctor_get(v_commandState_277_, 4);
v_maxRecDepth_288_ = lean_ctor_get(v_commandState_277_, 5);
v_ngen_289_ = lean_ctor_get(v_commandState_277_, 6);
v_auxDeclNGen_290_ = lean_ctor_get(v_commandState_277_, 7);
v_infoState_291_ = lean_ctor_get(v_commandState_277_, 8);
v_traceState_292_ = lean_ctor_get(v_commandState_277_, 9);
v_snapshotTasks_293_ = lean_ctor_get(v_commandState_277_, 10);
v_prevLinterStates_294_ = lean_ctor_get(v_commandState_277_, 11);
v_codeQualityEntryTasks_295_ = lean_ctor_get(v_commandState_277_, 12);
v_isSharedCheck_308_ = !lean_is_exclusive(v_commandState_277_);
if (v_isSharedCheck_308_ == 0)
{
lean_object* v_unused_309_; 
v_unused_309_ = lean_ctor_get(v_commandState_277_, 1);
lean_dec(v_unused_309_);
v___x_297_ = v_commandState_277_;
v_isShared_298_ = v_isSharedCheck_308_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_codeQualityEntryTasks_295_);
lean_inc(v_prevLinterStates_294_);
lean_inc(v_snapshotTasks_293_);
lean_inc(v_traceState_292_);
lean_inc(v_infoState_291_);
lean_inc(v_auxDeclNGen_290_);
lean_inc(v_ngen_289_);
lean_inc(v_maxRecDepth_288_);
lean_inc(v_nextMacroScope_287_);
lean_inc(v_usedQuotCtxts_286_);
lean_inc(v_scopes_285_);
lean_inc(v_env_284_);
lean_dec(v_commandState_277_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_308_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_299_; lean_object* v___x_301_; 
v___x_299_ = lean_box(0);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 1, v_msgs_273_);
v___x_301_ = v___x_297_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v_env_284_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_msgs_273_);
lean_ctor_set(v_reuseFailAlloc_307_, 2, v_scopes_285_);
lean_ctor_set(v_reuseFailAlloc_307_, 3, v_usedQuotCtxts_286_);
lean_ctor_set(v_reuseFailAlloc_307_, 4, v_nextMacroScope_287_);
lean_ctor_set(v_reuseFailAlloc_307_, 5, v_maxRecDepth_288_);
lean_ctor_set(v_reuseFailAlloc_307_, 6, v_ngen_289_);
lean_ctor_set(v_reuseFailAlloc_307_, 7, v_auxDeclNGen_290_);
lean_ctor_set(v_reuseFailAlloc_307_, 8, v_infoState_291_);
lean_ctor_set(v_reuseFailAlloc_307_, 9, v_traceState_292_);
lean_ctor_set(v_reuseFailAlloc_307_, 10, v_snapshotTasks_293_);
lean_ctor_set(v_reuseFailAlloc_307_, 11, v_prevLinterStates_294_);
lean_ctor_set(v_reuseFailAlloc_307_, 12, v_codeQualityEntryTasks_295_);
v___x_301_ = v_reuseFailAlloc_307_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
lean_object* v___x_303_; 
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 0, v___x_301_);
v___x_303_ = v___x_282_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_301_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_parserState_278_);
lean_ctor_set(v_reuseFailAlloc_306_, 2, v_cmdPos_279_);
lean_ctor_set(v_reuseFailAlloc_306_, 3, v_commands_280_);
v___x_303_ = v_reuseFailAlloc_306_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = lean_st_ref_put(v_a_274_, v___x_303_);
v___x_305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_305_, 0, v___x_299_);
return v___x_305_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___redArg___boxed(lean_object* v_msgs_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l_Lean_Elab_Frontend_setMessages___redArg(v_msgs_311_, v_a_312_);
lean_dec(v_a_312_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages(lean_object* v_msgs_315_, lean_object* v_a_316_, lean_object* v_a_317_){
_start:
{
lean_object* v___x_319_; 
v___x_319_ = l_Lean_Elab_Frontend_setMessages___redArg(v_msgs_315_, v_a_317_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_setMessages___boxed(lean_object* v_msgs_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l_Lean_Elab_Frontend_setMessages(v_msgs_320_, v_a_321_, v_a_322_);
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___redArg(lean_object* v_a_325_){
_start:
{
lean_object* v___x_327_; 
lean_inc_ref(v_a_325_);
v___x_327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_327_, 0, v_a_325_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___redArg___boxed(lean_object* v_a_328_, lean_object* v_a_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Lean_Elab_Frontend_getInputContext___redArg(v_a_328_);
lean_dec_ref(v_a_328_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext(lean_object* v_a_331_, lean_object* v_a_332_){
_start:
{
lean_object* v___x_334_; 
lean_inc_ref(v_a_331_);
v___x_334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_334_, 0, v_a_331_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_getInputContext___boxed(lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_res_338_; 
v_res_338_ = l_Lean_Elab_Frontend_getInputContext(v_a_335_, v_a_336_);
lean_dec(v_a_336_);
lean_dec_ref(v_a_335_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___lam__0(lean_object* v_a_339_, lean_object* v___x_340_, lean_object* v_a_341_, lean_object* v_messages_342_, lean_object* v_x_343_){
_start:
{
lean_object* v___x_344_; 
lean_inc_ref(v_a_339_);
v___x_344_ = l_Lean_Parser_parseCommand(v_a_339_, v___x_340_, v_a_341_, v_messages_342_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___lam__0___boxed(lean_object* v_a_345_, lean_object* v___x_346_, lean_object* v_a_347_, lean_object* v_messages_348_, lean_object* v_x_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l_Lean_Elab_Frontend_processCommand___lam__0(v_a_345_, v___x_346_, v_a_347_, v_messages_348_, v_x_349_);
lean_dec_ref(v_a_345_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand(lean_object* v_a_352_, lean_object* v_a_353_){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v_a_358_; lean_object* v___x_359_; lean_object* v_a_360_; lean_object* v_env_361_; lean_object* v_messages_362_; lean_object* v_scopes_363_; lean_object* v___x_364_; lean_object* v_opts_365_; lean_object* v_currNamespace_366_; lean_object* v_openDecls_367_; lean_object* v___x_368_; lean_object* v___f_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v_snd_373_; lean_object* v_fst_374_; lean_object* v_fst_375_; lean_object* v_snd_376_; lean_object* v___x_377_; lean_object* v_commandState_378_; lean_object* v_parserState_379_; lean_object* v_cmdPos_380_; lean_object* v_commands_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_411_; 
v___x_355_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_356_ = l_Lean_Elab_Frontend_updateCmdPos___redArg(v_a_353_);
lean_dec_ref(v___x_356_);
v___x_357_ = l_Lean_Elab_Frontend_getCommandState___redArg(v_a_353_);
v_a_358_ = lean_ctor_get(v___x_357_, 0);
lean_inc(v_a_358_);
lean_dec_ref(v___x_357_);
v___x_359_ = l_Lean_Elab_Frontend_getParserState___redArg(v_a_353_);
v_a_360_ = lean_ctor_get(v___x_359_, 0);
lean_inc(v_a_360_);
lean_dec_ref(v___x_359_);
v_env_361_ = lean_ctor_get(v_a_358_, 0);
lean_inc_ref(v_env_361_);
v_messages_362_ = lean_ctor_get(v_a_358_, 1);
lean_inc_ref(v_messages_362_);
v_scopes_363_ = lean_ctor_get(v_a_358_, 2);
lean_inc(v_scopes_363_);
lean_dec(v_a_358_);
v___x_364_ = l_List_head_x21___redArg(v___x_355_, v_scopes_363_);
lean_dec(v_scopes_363_);
v_opts_365_ = lean_ctor_get(v___x_364_, 1);
lean_inc_ref_n(v_opts_365_, 2);
v_currNamespace_366_ = lean_ctor_get(v___x_364_, 2);
lean_inc(v_currNamespace_366_);
v_openDecls_367_ = lean_ctor_get(v___x_364_, 3);
lean_inc(v_openDecls_367_);
lean_dec(v___x_364_);
v___x_368_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_368_, 0, v_env_361_);
lean_ctor_set(v___x_368_, 1, v_opts_365_);
lean_ctor_set(v___x_368_, 2, v_currNamespace_366_);
lean_ctor_set(v___x_368_, 3, v_openDecls_367_);
lean_inc_ref(v_a_352_);
v___f_369_ = lean_alloc_closure((void*)(l_Lean_Elab_Frontend_processCommand___lam__0___boxed), 5, 4);
lean_closure_set(v___f_369_, 0, v_a_352_);
lean_closure_set(v___f_369_, 1, v___x_368_);
lean_closure_set(v___f_369_, 2, v_a_360_);
lean_closure_set(v___f_369_, 3, v_messages_362_);
v___x_370_ = ((lean_object*)(l_Lean_Elab_Frontend_processCommand___closed__0));
v___x_371_ = lean_box(0);
v___x_372_ = lean_profileit(v___x_370_, v_opts_365_, v___f_369_, v___x_371_);
lean_dec_ref(v_opts_365_);
v_snd_373_ = lean_ctor_get(v___x_372_, 1);
lean_inc(v_snd_373_);
v_fst_374_ = lean_ctor_get(v___x_372_, 0);
lean_inc(v_fst_374_);
lean_dec(v___x_372_);
v_fst_375_ = lean_ctor_get(v_snd_373_, 0);
lean_inc(v_fst_375_);
v_snd_376_ = lean_ctor_get(v_snd_373_, 1);
lean_inc(v_snd_376_);
lean_dec(v_snd_373_);
v___x_377_ = lean_st_ref_take(v_a_353_);
v_commandState_378_ = lean_ctor_get(v___x_377_, 0);
v_parserState_379_ = lean_ctor_get(v___x_377_, 1);
v_cmdPos_380_ = lean_ctor_get(v___x_377_, 2);
v_commands_381_ = lean_ctor_get(v___x_377_, 3);
v_isSharedCheck_411_ = !lean_is_exclusive(v___x_377_);
if (v_isSharedCheck_411_ == 0)
{
v___x_383_ = v___x_377_;
v_isShared_384_ = v_isSharedCheck_411_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_commands_381_);
lean_inc(v_cmdPos_380_);
lean_inc(v_parserState_379_);
lean_inc(v_commandState_378_);
lean_dec(v___x_377_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_411_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v___x_385_; lean_object* v___x_387_; 
lean_inc(v_fst_374_);
v___x_385_ = lean_array_push(v_commands_381_, v_fst_374_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 3, v___x_385_);
v___x_387_ = v___x_383_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v_commandState_378_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v_parserState_379_);
lean_ctor_set(v_reuseFailAlloc_410_, 2, v_cmdPos_380_);
lean_ctor_set(v_reuseFailAlloc_410_, 3, v___x_385_);
v___x_387_ = v_reuseFailAlloc_410_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_388_ = lean_st_ref_put(v_a_353_, v___x_387_);
v___x_389_ = l_Lean_Elab_Frontend_setParserState___redArg(v_fst_375_, v_a_353_);
lean_dec_ref(v___x_389_);
v___x_390_ = l_Lean_Elab_Frontend_setMessages___redArg(v_snd_376_, v_a_353_);
lean_dec_ref(v___x_390_);
lean_inc(v_fst_374_);
v___x_391_ = l_Lean_Elab_Frontend_elabCommandAtFrontend(v_fst_374_, v_a_352_, v_a_353_);
if (lean_ptr_tag(v___x_391_) == 0)
{
lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_400_; 
v_isSharedCheck_400_ = !lean_is_exclusive(v___x_391_);
if (v_isSharedCheck_400_ == 0)
{
lean_object* v_unused_401_; 
v_unused_401_ = lean_ctor_get(v___x_391_, 0);
lean_dec(v_unused_401_);
v___x_393_ = v___x_391_;
v_isShared_394_ = v_isSharedCheck_400_;
goto v_resetjp_392_;
}
else
{
lean_dec(v___x_391_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_400_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
uint8_t v___x_395_; lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_395_ = l_Lean_Parser_isTerminalCommand(v_fst_374_);
v___x_396_ = lean_box(v___x_395_);
if (v_isShared_394_ == 0)
{
lean_ctor_set(v___x_393_, 0, v___x_396_);
v___x_398_ = v___x_393_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_396_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
else
{
lean_object* v_a_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_409_; 
lean_dec(v_fst_374_);
v_a_402_ = lean_ctor_get(v___x_391_, 0);
v_isSharedCheck_409_ = !lean_is_exclusive(v___x_391_);
if (v_isSharedCheck_409_ == 0)
{
v___x_404_ = v___x_391_;
v_isShared_405_ = v_isSharedCheck_409_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_a_402_);
lean_dec(v___x_391_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_409_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
lean_object* v___x_407_; 
if (v_isShared_405_ == 0)
{
v___x_407_ = v___x_404_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v_a_402_);
v___x_407_ = v_reuseFailAlloc_408_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
return v___x_407_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommand___boxed(lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_Lean_Elab_Frontend_processCommand(v_a_412_, v_a_413_);
lean_dec(v_a_413_);
lean_dec_ref(v_a_412_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommands(lean_object* v_a_416_, lean_object* v_a_417_){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = l_Lean_Elab_Frontend_processCommand(v_a_416_, v_a_417_);
if (lean_ptr_tag(v___x_419_) == 0)
{
lean_object* v_a_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_430_; 
v_a_420_ = lean_ctor_get(v___x_419_, 0);
v_isSharedCheck_430_ = !lean_is_exclusive(v___x_419_);
if (v_isSharedCheck_430_ == 0)
{
v___x_422_ = v___x_419_;
v_isShared_423_ = v_isSharedCheck_430_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_a_420_);
lean_dec(v___x_419_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_430_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
uint8_t v___x_424_; 
v___x_424_ = lean_unbox(v_a_420_);
lean_dec(v_a_420_);
if (v___x_424_ == 0)
{
lean_del_object(v___x_422_);
goto _start;
}
else
{
lean_object* v___x_426_; lean_object* v___x_428_; 
v___x_426_ = lean_box(0);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v___x_426_);
v___x_428_ = v___x_422_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_426_);
v___x_428_ = v_reuseFailAlloc_429_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
return v___x_428_;
}
}
}
}
else
{
lean_object* v_a_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_438_; 
v_a_431_ = lean_ctor_get(v___x_419_, 0);
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_419_);
if (v_isSharedCheck_438_ == 0)
{
v___x_433_ = v___x_419_;
v_isShared_434_ = v_isSharedCheck_438_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_a_431_);
lean_dec(v___x_419_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_438_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_436_; 
if (v_isShared_434_ == 0)
{
v___x_436_ = v___x_433_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_a_431_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Frontend_processCommands___boxed(lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l_Lean_Elab_Frontend_processCommands(v_a_439_, v_a_440_);
lean_dec(v_a_440_);
lean_dec_ref(v_a_439_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__3(lean_object* v_a_443_){
_start:
{
lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_444_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_445_ = l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go(v_a_443_, v___x_444_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1(lean_object* v_as_446_, size_t v_i_447_, size_t v_stop_448_, lean_object* v_b_449_){
_start:
{
lean_object* v___y_451_; uint8_t v___x_455_; 
v___x_455_ = lean_usize_dec_eq(v_i_447_, v_stop_448_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; 
v___x_456_ = lean_array_uget_borrowed(v_as_446_, v_i_447_);
if (!lean_is_scalar(v___x_456_))
{
lean_object* v_val_457_; lean_object* v___x_458_; 
v_val_457_ = lean_ctor_get(v___x_456_, 0);
lean_inc(v_val_457_);
v___x_458_ = lean_array_push(v_b_449_, v_val_457_);
v___y_451_ = v___x_458_;
goto v___jp_450_;
}
else
{
v___y_451_ = v_b_449_;
goto v___jp_450_;
}
}
else
{
return v_b_449_;
}
v___jp_450_:
{
size_t v___x_452_; size_t v___x_453_; 
v___x_452_ = ((size_t)1ULL);
v___x_453_ = lean_usize_add(v_i_447_, v___x_452_);
v_i_447_ = v___x_453_;
v_b_449_ = v___y_451_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1___boxed(lean_object* v_as_459_, lean_object* v_i_460_, lean_object* v_stop_461_, lean_object* v_b_462_){
_start:
{
size_t v_i_boxed_463_; size_t v_stop_boxed_464_; lean_object* v_res_465_; 
v_i_boxed_463_ = lean_unbox_usize(v_i_460_);
lean_dec(v_i_460_);
v_stop_boxed_464_ = lean_unbox_usize(v_stop_461_);
lean_dec(v_stop_461_);
v_res_465_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1(v_as_459_, v_i_boxed_463_, v_stop_boxed_464_, v_b_462_);
lean_dec_ref(v_as_459_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1(lean_object* v_as_468_, lean_object* v_start_469_, lean_object* v_stop_470_){
_start:
{
lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_471_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___closed__0));
v___x_472_ = lean_nat_dec_lt(v_start_469_, v_stop_470_);
if (v___x_472_ == 0)
{
return v___x_471_;
}
else
{
lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_473_ = lean_array_get_size(v_as_468_);
v___x_474_ = lean_nat_dec_le(v_stop_470_, v___x_473_);
if (v___x_474_ == 0)
{
uint8_t v___x_475_; 
v___x_475_ = lean_nat_dec_lt(v_start_469_, v___x_473_);
if (v___x_475_ == 0)
{
return v___x_471_;
}
else
{
size_t v___x_476_; size_t v___x_477_; lean_object* v___x_478_; 
v___x_476_ = lean_usize_of_nat(v_start_469_);
v___x_477_ = lean_usize_of_nat(v___x_473_);
v___x_478_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1(v_as_468_, v___x_476_, v___x_477_, v___x_471_);
return v___x_478_;
}
}
else
{
size_t v___x_479_; size_t v___x_480_; lean_object* v___x_481_; 
v___x_479_ = lean_usize_of_nat(v_start_469_);
v___x_480_ = lean_usize_of_nat(v_stop_470_);
v___x_481_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1_spec__1(v_as_468_, v___x_479_, v___x_480_, v___x_471_);
return v___x_481_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___boxed(lean_object* v_as_482_, lean_object* v_start_483_, lean_object* v_stop_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1(v_as_482_, v_start_483_, v_stop_484_);
lean_dec(v_stop_484_);
lean_dec(v_start_483_);
lean_dec_ref(v_as_482_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4(size_t v_sz_486_, size_t v_i_487_, lean_object* v_bs_488_){
_start:
{
uint8_t v___x_489_; 
v___x_489_ = lean_usize_dec_lt(v_i_487_, v_sz_486_);
if (v___x_489_ == 0)
{
return v_bs_488_;
}
else
{
lean_object* v_v_490_; lean_object* v_diagnostics_491_; lean_object* v_msgLog_492_; lean_object* v___x_493_; lean_object* v_bs_x27_494_; size_t v___x_495_; size_t v___x_496_; lean_object* v___x_497_; 
v_v_490_ = lean_array_uget_borrowed(v_bs_488_, v_i_487_);
v_diagnostics_491_ = lean_ctor_get(v_v_490_, 1);
v_msgLog_492_ = lean_ctor_get(v_diagnostics_491_, 0);
lean_inc_ref(v_msgLog_492_);
v___x_493_ = lean_unsigned_to_nat(0u);
v_bs_x27_494_ = lean_array_uset(v_bs_488_, v_i_487_, v___x_493_);
v___x_495_ = ((size_t)1ULL);
v___x_496_ = lean_usize_add(v_i_487_, v___x_495_);
v___x_497_ = lean_array_uset(v_bs_x27_494_, v_i_487_, v_msgLog_492_);
v_i_487_ = v___x_496_;
v_bs_488_ = v___x_497_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4___boxed(lean_object* v_sz_499_, lean_object* v_i_500_, lean_object* v_bs_501_){
_start:
{
size_t v_sz_boxed_502_; size_t v_i_boxed_503_; lean_object* v_res_504_; 
v_sz_boxed_502_ = lean_unbox_usize(v_sz_499_);
lean_dec(v_sz_499_);
v_i_boxed_503_ = lean_unbox_usize(v_i_500_);
lean_dec(v_i_500_);
v_res_504_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4(v_sz_boxed_502_, v_i_boxed_503_, v_bs_501_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0(size_t v_sz_505_, size_t v_i_506_, lean_object* v_bs_507_){
_start:
{
uint8_t v___x_508_; 
v___x_508_ = lean_usize_dec_lt(v_i_506_, v_sz_505_);
if (v___x_508_ == 0)
{
return v_bs_507_;
}
else
{
lean_object* v_v_509_; lean_object* v_elabSnap_510_; lean_object* v_infoTreeSnap_511_; lean_object* v___x_512_; lean_object* v_infoTree_x3f_513_; lean_object* v___x_514_; lean_object* v_bs_x27_515_; size_t v___x_516_; size_t v___x_517_; lean_object* v___x_518_; 
v_v_509_ = lean_array_uget_borrowed(v_bs_507_, v_i_506_);
v_elabSnap_510_ = lean_ctor_get(v_v_509_, 3);
v_infoTreeSnap_511_ = lean_ctor_get(v_elabSnap_510_, 3);
lean_inc_ref(v_infoTreeSnap_511_);
v___x_512_ = l_Lean_Language_SnapshotTask_get___redArg(v_infoTreeSnap_511_);
v_infoTree_x3f_513_ = lean_ctor_get(v___x_512_, 2);
lean_inc(v_infoTree_x3f_513_);
lean_dec(v___x_512_);
v___x_514_ = lean_unsigned_to_nat(0u);
v_bs_x27_515_ = lean_array_uset(v_bs_507_, v_i_506_, v___x_514_);
v___x_516_ = ((size_t)1ULL);
v___x_517_ = lean_usize_add(v_i_506_, v___x_516_);
v___x_518_ = lean_array_uset(v_bs_x27_515_, v_i_506_, v_infoTree_x3f_513_);
v_i_506_ = v___x_517_;
v_bs_507_ = v___x_518_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0___boxed(lean_object* v_sz_520_, lean_object* v_i_521_, lean_object* v_bs_522_){
_start:
{
size_t v_sz_boxed_523_; size_t v_i_boxed_524_; lean_object* v_res_525_; 
v_sz_boxed_523_ = lean_unbox_usize(v_sz_520_);
lean_dec(v_sz_520_);
v_i_boxed_524_ = lean_unbox_usize(v_i_521_);
lean_dec(v_i_521_);
v_res_525_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0(v_sz_boxed_523_, v_i_boxed_524_, v_bs_522_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2(size_t v_sz_526_, size_t v_i_527_, lean_object* v_bs_528_){
_start:
{
uint8_t v___x_529_; 
v___x_529_ = lean_usize_dec_lt(v_i_527_, v_sz_526_);
if (v___x_529_ == 0)
{
return v_bs_528_;
}
else
{
lean_object* v_v_530_; lean_object* v_stx_531_; lean_object* v___x_532_; lean_object* v_bs_x27_533_; size_t v___x_534_; size_t v___x_535_; lean_object* v___x_536_; 
v_v_530_ = lean_array_uget_borrowed(v_bs_528_, v_i_527_);
v_stx_531_ = lean_ctor_get(v_v_530_, 1);
lean_inc(v_stx_531_);
v___x_532_ = lean_unsigned_to_nat(0u);
v_bs_x27_533_ = lean_array_uset(v_bs_528_, v_i_527_, v___x_532_);
v___x_534_ = ((size_t)1ULL);
v___x_535_ = lean_usize_add(v_i_527_, v___x_534_);
v___x_536_ = lean_array_uset(v_bs_x27_533_, v_i_527_, v_stx_531_);
v_i_527_ = v___x_535_;
v_bs_528_ = v___x_536_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2___boxed(lean_object* v_sz_538_, lean_object* v_i_539_, lean_object* v_bs_540_){
_start:
{
size_t v_sz_boxed_541_; size_t v_i_boxed_542_; lean_object* v_res_543_; 
v_sz_boxed_541_ = lean_unbox_usize(v_sz_538_);
lean_dec(v_sz_538_);
v_i_boxed_542_ = lean_unbox_usize(v_i_539_);
lean_dec(v_i_539_);
v_res_543_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2(v_sz_boxed_541_, v_i_boxed_542_, v_bs_540_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5(lean_object* v_as_544_, size_t v_i_545_, size_t v_stop_546_, lean_object* v_b_547_){
_start:
{
uint8_t v___x_548_; 
v___x_548_ = lean_usize_dec_eq(v_i_545_, v_stop_546_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; lean_object* v___x_550_; size_t v___x_551_; size_t v___x_552_; 
v___x_549_ = lean_array_uget_borrowed(v_as_544_, v_i_545_);
lean_inc(v___x_549_);
v___x_550_ = l_Lean_MessageLog_append(v_b_547_, v___x_549_);
v___x_551_ = ((size_t)1ULL);
v___x_552_ = lean_usize_add(v_i_545_, v___x_551_);
v_i_545_ = v___x_552_;
v_b_547_ = v___x_550_;
goto _start;
}
else
{
return v_b_547_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5___boxed(lean_object* v_as_554_, lean_object* v_i_555_, lean_object* v_stop_556_, lean_object* v_b_557_){
_start:
{
size_t v_i_boxed_558_; size_t v_stop_boxed_559_; lean_object* v_res_560_; 
v_i_boxed_558_ = lean_unbox_usize(v_i_555_);
lean_dec(v_i_555_);
v_stop_boxed_559_ = lean_unbox_usize(v_stop_556_);
lean_dec(v_stop_556_);
v_res_560_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5(v_as_554_, v_i_boxed_558_, v_stop_boxed_559_, v_b_557_);
lean_dec_ref(v_as_554_);
return v_res_560_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0(void){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_561_ = lean_unsigned_to_nat(32u);
v___x_562_ = lean_mk_empty_array_with_capacity(v___x_561_);
v___x_563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
return v___x_563_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1(void){
_start:
{
size_t v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_564_ = ((size_t)5ULL);
v___x_565_ = lean_unsigned_to_nat(0u);
v___x_566_ = lean_unsigned_to_nat(32u);
v___x_567_ = lean_mk_empty_array_with_capacity(v___x_566_);
v___x_568_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0, &l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__0);
v___x_569_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_569_, 0, v___x_568_);
lean_ctor_set(v___x_569_, 1, v___x_567_);
lean_ctor_set(v___x_569_, 2, v___x_565_);
lean_ctor_set(v___x_569_, 3, v___x_565_);
lean_ctor_set_usize(v___x_569_, 4, v___x_564_);
return v___x_569_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2(void){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_570_ = l_Lean_NameSet_empty;
v___x_571_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1, &l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__1);
v___x_572_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
lean_ctor_set(v___x_572_, 1, v___x_571_);
lean_ctor_set(v___x_572_, 2, v___x_570_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go(lean_object* v_inputCtx_573_, lean_object* v_initialSnap_574_, lean_object* v_t_575_, lean_object* v_commands_576_){
_start:
{
lean_object* v_snap_578_; lean_object* v_parserState_579_; lean_object* v_elabSnap_580_; lean_object* v_nextCmdSnap_x3f_581_; lean_object* v_commands_582_; 
v_snap_578_ = lean_task_get_own(v_t_575_);
v_parserState_579_ = lean_ctor_get(v_snap_578_, 2);
lean_inc_ref(v_parserState_579_);
v_elabSnap_580_ = lean_ctor_get(v_snap_578_, 3);
lean_inc_ref(v_elabSnap_580_);
v_nextCmdSnap_x3f_581_ = lean_ctor_get(v_snap_578_, 4);
lean_inc(v_nextCmdSnap_x3f_581_);
v_commands_582_ = lean_array_push(v_commands_576_, v_snap_578_);
if (lean_obj_tag(v_nextCmdSnap_x3f_581_) == 1)
{
lean_object* v_val_583_; lean_object* v_task_584_; 
lean_dec_ref(v_elabSnap_580_);
lean_dec_ref(v_parserState_579_);
v_val_583_ = lean_ctor_get(v_nextCmdSnap_x3f_581_, 0);
lean_inc(v_val_583_);
lean_dec_ref_known(v_nextCmdSnap_x3f_581_, 1);
v_task_584_ = lean_ctor_get(v_val_583_, 3);
lean_inc_ref(v_task_584_);
lean_dec(v_val_583_);
v_t_575_ = v_task_584_;
v_commands_576_ = v_commands_582_;
goto _start;
}
else
{
lean_object* v___x_586_; lean_object* v___y_588_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; size_t v_sz_644_; size_t v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
lean_dec(v_nextCmdSnap_x3f_581_);
v___x_586_ = lean_unsigned_to_nat(0u);
v___x_641_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2, &l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2);
lean_inc_ref(v_initialSnap_574_);
v___x_642_ = l_Lean_Language_toSnapshotTree___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__3(v_initialSnap_574_);
v___x_643_ = l_Lean_Language_SnapshotTree_getAll(v___x_642_);
v_sz_644_ = lean_array_size(v___x_643_);
v___x_645_ = ((size_t)0ULL);
v___x_646_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__4(v_sz_644_, v___x_645_, v___x_643_);
v___x_647_ = lean_array_get_size(v___x_646_);
v___x_648_ = lean_nat_dec_lt(v___x_586_, v___x_647_);
if (v___x_648_ == 0)
{
lean_dec_ref(v___x_646_);
v___y_588_ = v___x_641_;
goto v___jp_587_;
}
else
{
size_t v___x_649_; lean_object* v___x_650_; 
v___x_649_ = lean_usize_of_nat(v___x_647_);
v___x_650_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__5(v___x_646_, v___x_645_, v___x_649_, v___x_641_);
lean_dec_ref(v___x_646_);
v___y_588_ = v___x_650_;
goto v___jp_587_;
}
v___jp_587_:
{
size_t v_sz_589_; lean_object* v_resultSnap_590_; lean_object* v___x_591_; lean_object* v_cmdState_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_638_; 
v_sz_589_ = lean_array_size(v_commands_582_);
v_resultSnap_590_ = lean_ctor_get(v_elabSnap_580_, 2);
lean_inc_ref(v_resultSnap_590_);
lean_dec_ref(v_elabSnap_580_);
v___x_591_ = l_Lean_Language_SnapshotTask_get___redArg(v_resultSnap_590_);
v_cmdState_592_ = lean_ctor_get(v___x_591_, 1);
v_isSharedCheck_638_ = !lean_is_exclusive(v___x_591_);
if (v_isSharedCheck_638_ == 0)
{
lean_object* v_unused_639_; lean_object* v_unused_640_; 
v_unused_639_ = lean_ctor_get(v___x_591_, 2);
lean_dec(v_unused_639_);
v_unused_640_ = lean_ctor_get(v___x_591_, 0);
lean_dec(v_unused_640_);
v___x_594_ = v___x_591_;
v_isShared_595_ = v_isSharedCheck_638_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_cmdState_592_);
lean_dec(v___x_591_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_638_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v_infoState_596_; lean_object* v_env_597_; lean_object* v_scopes_598_; lean_object* v_usedQuotCtxts_599_; lean_object* v_nextMacroScope_600_; lean_object* v_maxRecDepth_601_; lean_object* v_ngen_602_; lean_object* v_auxDeclNGen_603_; lean_object* v_traceState_604_; lean_object* v_snapshotTasks_605_; lean_object* v_prevLinterStates_606_; lean_object* v_codeQualityEntryTasks_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_636_; 
v_infoState_596_ = lean_ctor_get(v_cmdState_592_, 8);
v_env_597_ = lean_ctor_get(v_cmdState_592_, 0);
v_scopes_598_ = lean_ctor_get(v_cmdState_592_, 2);
v_usedQuotCtxts_599_ = lean_ctor_get(v_cmdState_592_, 3);
v_nextMacroScope_600_ = lean_ctor_get(v_cmdState_592_, 4);
v_maxRecDepth_601_ = lean_ctor_get(v_cmdState_592_, 5);
v_ngen_602_ = lean_ctor_get(v_cmdState_592_, 6);
v_auxDeclNGen_603_ = lean_ctor_get(v_cmdState_592_, 7);
v_traceState_604_ = lean_ctor_get(v_cmdState_592_, 9);
v_snapshotTasks_605_ = lean_ctor_get(v_cmdState_592_, 10);
v_prevLinterStates_606_ = lean_ctor_get(v_cmdState_592_, 11);
v_codeQualityEntryTasks_607_ = lean_ctor_get(v_cmdState_592_, 12);
v_isSharedCheck_636_ = !lean_is_exclusive(v_cmdState_592_);
if (v_isSharedCheck_636_ == 0)
{
lean_object* v_unused_637_; 
v_unused_637_ = lean_ctor_get(v_cmdState_592_, 1);
lean_dec(v_unused_637_);
v___x_609_ = v_cmdState_592_;
v_isShared_610_ = v_isSharedCheck_636_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_codeQualityEntryTasks_607_);
lean_inc(v_prevLinterStates_606_);
lean_inc(v_snapshotTasks_605_);
lean_inc(v_traceState_604_);
lean_inc(v_infoState_596_);
lean_inc(v_auxDeclNGen_603_);
lean_inc(v_ngen_602_);
lean_inc(v_maxRecDepth_601_);
lean_inc(v_nextMacroScope_600_);
lean_inc(v_usedQuotCtxts_599_);
lean_inc(v_scopes_598_);
lean_inc(v_env_597_);
lean_dec(v_cmdState_592_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_636_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
uint8_t v_enabled_611_; lean_object* v_assignment_612_; lean_object* v_lazyAssignment_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_634_; 
v_enabled_611_ = lean_ctor_get_uint8(v_infoState_596_, sizeof(void*)*3);
v_assignment_612_ = lean_ctor_get(v_infoState_596_, 0);
v_lazyAssignment_613_ = lean_ctor_get(v_infoState_596_, 1);
v_isSharedCheck_634_ = !lean_is_exclusive(v_infoState_596_);
if (v_isSharedCheck_634_ == 0)
{
lean_object* v_unused_635_; 
v_unused_635_ = lean_ctor_get(v_infoState_596_, 2);
lean_dec(v_unused_635_);
v___x_615_ = v_infoState_596_;
v_isShared_616_ = v_isSharedCheck_634_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_lazyAssignment_613_);
lean_inc(v_assignment_612_);
lean_dec(v_infoState_596_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_634_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v_pos_617_; size_t v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v_trees_622_; lean_object* v___x_624_; 
v_pos_617_ = lean_ctor_get(v_parserState_579_, 0);
lean_inc(v_pos_617_);
v___x_618_ = ((size_t)0ULL);
lean_inc_ref(v_commands_582_);
v___x_619_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__0(v_sz_589_, v___x_618_, v_commands_582_);
v___x_620_ = lean_array_get_size(v___x_619_);
v___x_621_ = l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1(v___x_619_, v___x_586_, v___x_620_);
lean_dec_ref(v___x_619_);
v_trees_622_ = l_Lean_Array_toPArray_x27___redArg(v___x_621_);
lean_dec_ref(v___x_621_);
if (v_isShared_616_ == 0)
{
lean_ctor_set(v___x_615_, 2, v_trees_622_);
v___x_624_ = v___x_615_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_assignment_612_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v_lazyAssignment_613_);
lean_ctor_set(v_reuseFailAlloc_633_, 2, v_trees_622_);
lean_ctor_set_uint8(v_reuseFailAlloc_633_, sizeof(void*)*3, v_enabled_611_);
v___x_624_ = v_reuseFailAlloc_633_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
lean_object* v___x_626_; 
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 8, v___x_624_);
lean_ctor_set(v___x_609_, 1, v___y_588_);
v___x_626_ = v___x_609_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_env_597_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v___y_588_);
lean_ctor_set(v_reuseFailAlloc_632_, 2, v_scopes_598_);
lean_ctor_set(v_reuseFailAlloc_632_, 3, v_usedQuotCtxts_599_);
lean_ctor_set(v_reuseFailAlloc_632_, 4, v_nextMacroScope_600_);
lean_ctor_set(v_reuseFailAlloc_632_, 5, v_maxRecDepth_601_);
lean_ctor_set(v_reuseFailAlloc_632_, 6, v_ngen_602_);
lean_ctor_set(v_reuseFailAlloc_632_, 7, v_auxDeclNGen_603_);
lean_ctor_set(v_reuseFailAlloc_632_, 8, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_632_, 9, v_traceState_604_);
lean_ctor_set(v_reuseFailAlloc_632_, 10, v_snapshotTasks_605_);
lean_ctor_set(v_reuseFailAlloc_632_, 11, v_prevLinterStates_606_);
lean_ctor_set(v_reuseFailAlloc_632_, 12, v_codeQualityEntryTasks_607_);
v___x_626_ = v_reuseFailAlloc_632_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_630_; 
v___x_627_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__2(v_sz_589_, v___x_618_, v_commands_582_);
v___x_628_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_628_, 0, v___x_626_);
lean_ctor_set(v___x_628_, 1, v_parserState_579_);
lean_ctor_set(v___x_628_, 2, v_pos_617_);
lean_ctor_set(v___x_628_, 3, v___x_627_);
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 2, v_initialSnap_574_);
lean_ctor_set(v___x_594_, 1, v_inputCtx_573_);
lean_ctor_set(v___x_594_, 0, v___x_628_);
v___x_630_ = v___x_594_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_628_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v_inputCtx_573_);
lean_ctor_set(v_reuseFailAlloc_631_, 2, v_initialSnap_574_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___boxed(lean_object* v_inputCtx_651_, lean_object* v_initialSnap_652_, lean_object* v_t_653_, lean_object* v_commands_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go(v_inputCtx_651_, v_initialSnap_652_, v_t_653_, v_commands_654_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommandsIncrementally(lean_object* v_inputCtx_659_, lean_object* v_parserState_660_, lean_object* v_commandState_661_, lean_object* v_old_x3f_662_){
_start:
{
lean_object* v___y_665_; 
if (!lean_is_scalar(v_old_x3f_662_))
{
lean_object* v_val_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_681_; 
v_val_671_ = lean_ctor_get(v_old_x3f_662_, 0);
v_isSharedCheck_681_ = !lean_is_exclusive(v_old_x3f_662_);
if (v_isSharedCheck_681_ == 0)
{
v___x_673_ = v_old_x3f_662_;
v_isShared_674_ = v_isSharedCheck_681_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_val_671_);
lean_dec(v_old_x3f_662_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_681_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
lean_object* v_inputCtx_675_; lean_object* v_initialSnap_676_; lean_object* v___x_677_; lean_object* v___x_679_; 
v_inputCtx_675_ = lean_ctor_get(v_val_671_, 1);
lean_inc_ref(v_inputCtx_675_);
v_initialSnap_676_ = lean_ctor_get(v_val_671_, 2);
lean_inc_ref(v_initialSnap_676_);
lean_dec(v_val_671_);
v___x_677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_677_, 0, v_inputCtx_675_);
lean_ctor_set(v___x_677_, 1, v_initialSnap_676_);
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 0, v___x_677_);
v___x_679_ = v___x_673_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_677_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
v___y_665_ = v___x_679_;
goto v___jp_664_;
}
}
}
else
{
lean_object* v___x_670_; 
v___x_670_ = lean_box(0);
v___y_665_ = v___x_670_;
goto v___jp_664_;
}
v___jp_664_:
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_666_ = l_Lean_Language_Lean_processCommands(v_inputCtx_659_, v_parserState_660_, v_commandState_661_, v___y_665_);
lean_inc_ref(v___x_666_);
v___x_667_ = lean_task_get_own(v___x_666_);
v___x_668_ = ((lean_object*)(l_Lean_Elab_IO_processCommandsIncrementally___closed__0));
v___x_669_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go(v_inputCtx_659_, v___x_667_, v___x_666_, v___x_668_);
return v___x_669_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommandsIncrementally___boxed(lean_object* v_inputCtx_682_, lean_object* v_parserState_683_, lean_object* v_commandState_684_, lean_object* v_old_x3f_685_, lean_object* v_a_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_Elab_IO_processCommandsIncrementally(v_inputCtx_682_, v_parserState_683_, v_commandState_684_, v_old_x3f_685_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommands(lean_object* v_inputCtx_688_, lean_object* v_parserState_689_, lean_object* v_commandState_690_){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v_toState_694_; lean_object* v___x_695_; 
v___x_692_ = lean_box(0);
v___x_693_ = l_Lean_Elab_IO_processCommandsIncrementally(v_inputCtx_688_, v_parserState_689_, v_commandState_690_, v___x_692_);
v_toState_694_ = lean_ctor_get(v___x_693_, 0);
lean_inc_ref(v_toState_694_);
lean_dec_ref(v___x_693_);
v___x_695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_695_, 0, v_toState_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_IO_processCommands___boxed(lean_object* v_inputCtx_696_, lean_object* v_parserState_697_, lean_object* v_commandState_698_, lean_object* v_a_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_Lean_Elab_IO_processCommands(v_inputCtx_696_, v_parserState_697_, v_commandState_698_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_process(lean_object* v_input_708_, lean_object* v_env_709_, lean_object* v_opts_710_, lean_object* v_fileName_711_){
_start:
{
lean_object* v___y_714_; 
if (!lean_is_scalar(v_fileName_711_))
{
lean_object* v_val_735_; 
v_val_735_ = lean_ctor_get(v_fileName_711_, 0);
lean_inc(v_val_735_);
lean_dec_ref_known(v_fileName_711_, 1);
v___y_714_ = v_val_735_;
goto v___jp_713_;
}
else
{
lean_object* v___x_734_; 
v___x_734_ = ((lean_object*)(l_Lean_Elab_process___closed__2));
v___y_714_ = v___x_734_;
goto v___jp_713_;
}
v___jp_713_:
{
uint8_t v___x_715_; lean_object* v___x_716_; lean_object* v_inputCtx_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v_a_722_; lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_733_; 
v___x_715_ = 1;
v___x_716_ = lean_string_utf8_byte_size(v_input_708_);
v_inputCtx_717_ = l_Lean_Parser_mkInputContext___redArg(v_input_708_, v___y_714_, v___x_715_, v___x_716_);
v___x_718_ = ((lean_object*)(l_Lean_Elab_process___closed__1));
v___x_719_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2, &l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go___closed__2);
v___x_720_ = l_Lean_Elab_Command_mkState(v_env_709_, v___x_719_, v_opts_710_);
v___x_721_ = l_Lean_Elab_IO_processCommands(v_inputCtx_717_, v___x_718_, v___x_720_);
v_a_722_ = lean_ctor_get(v___x_721_, 0);
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_721_);
if (v_isSharedCheck_733_ == 0)
{
v___x_724_ = v___x_721_;
v_isShared_725_ = v_isSharedCheck_733_;
goto v_resetjp_723_;
}
else
{
lean_inc(v_a_722_);
lean_dec(v___x_721_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_733_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v_commandState_726_; lean_object* v_env_727_; lean_object* v_messages_728_; lean_object* v___x_729_; lean_object* v___x_731_; 
v_commandState_726_ = lean_ctor_get(v_a_722_, 0);
lean_inc_ref(v_commandState_726_);
lean_dec(v_a_722_);
v_env_727_ = lean_ctor_get(v_commandState_726_, 0);
lean_inc_ref(v_env_727_);
v_messages_728_ = lean_ctor_get(v_commandState_726_, 1);
lean_inc_ref(v_messages_728_);
lean_dec_ref(v_commandState_726_);
v___x_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_729_, 0, v_env_727_);
lean_ctor_set(v___x_729_, 1, v_messages_728_);
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 0, v___x_729_);
v___x_731_ = v___x_724_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_729_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_process___boxed(lean_object* v_input_736_, lean_object* v_env_737_, lean_object* v_opts_738_, lean_object* v_fileName_739_, lean_object* v_a_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Lean_Elab_process(v_input_736_, v_env_737_, v_opts_738_, v_fileName_739_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0(lean_object* v_cmdStx_x3f_742_, lean_object* v_as_743_, size_t v_i_744_, size_t v_stop_745_, lean_object* v_b_746_){
_start:
{
lean_object* v___y_748_; uint8_t v___x_752_; 
v___x_752_ = lean_usize_dec_eq(v_i_744_, v_stop_745_);
if (v___x_752_ == 0)
{
lean_object* v___x_753_; lean_object* v_stx_x3f_754_; lean_object* v___x_755_; 
v___x_753_ = lean_array_uget_borrowed(v_as_743_, v_i_744_);
v_stx_x3f_754_ = lean_ctor_get(v___x_753_, 0);
lean_inc(v___x_753_);
v___x_755_ = l_Lean_Language_SnapshotTask_get___redArg(v___x_753_);
if (!lean_is_scalar(v_stx_x3f_754_))
{
lean_object* v___x_757_; 
lean_inc_ref(v_stx_x3f_754_);
v___x_757_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints(v___x_755_, v_stx_x3f_754_, v_b_746_);
v___y_748_ = v___x_757_;
goto v___jp_747_;
}
else
{
lean_object* v___x_756_; 
lean_inc(v_cmdStx_x3f_742_);
v___x_756_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints(v___x_755_, v_cmdStx_x3f_742_, v_b_746_);
v___y_748_ = v___x_756_;
goto v___jp_747_;
}
}
else
{
lean_dec(v_cmdStx_x3f_742_);
return v_b_746_;
}
v___jp_747_:
{
size_t v___x_749_; size_t v___x_750_; 
v___x_749_ = ((size_t)1ULL);
v___x_750_ = lean_usize_add(v_i_744_, v___x_749_);
v_i_744_ = v___x_750_;
v_b_746_ = v___y_748_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints(lean_object* v_t_758_, lean_object* v_cmdStx_x3f_759_, lean_object* v_acc_760_){
_start:
{
lean_object* v_element_761_; lean_object* v_diagnostics_762_; lean_object* v_children_763_; lean_object* v_msgLog_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_778_; 
v_element_761_ = lean_ctor_get(v_t_758_, 0);
v_diagnostics_762_ = lean_ctor_get(v_element_761_, 1);
lean_inc_ref(v_diagnostics_762_);
v_children_763_ = lean_ctor_get(v_t_758_, 1);
lean_inc_ref(v_children_763_);
lean_dec_ref(v_t_758_);
v_msgLog_764_ = lean_ctor_get(v_diagnostics_762_, 0);
v_isSharedCheck_778_ = !lean_is_exclusive(v_diagnostics_762_);
if (v_isSharedCheck_778_ == 0)
{
lean_object* v_unused_779_; 
v_unused_779_ = lean_ctor_get(v_diagnostics_762_, 1);
lean_dec(v_unused_779_);
v___x_766_ = v_diagnostics_762_;
v_isShared_767_ = v_isSharedCheck_778_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_msgLog_764_);
lean_dec(v_diagnostics_762_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_778_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v___x_769_; 
lean_inc(v_cmdStx_x3f_759_);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 1, v_msgLog_764_);
lean_ctor_set(v___x_766_, 0, v_cmdStx_x3f_759_);
v___x_769_ = v___x_766_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_cmdStx_x3f_759_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v_msgLog_764_);
v___x_769_ = v_reuseFailAlloc_777_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
lean_object* v_acc_770_; lean_object* v___x_771_; lean_object* v___x_772_; uint8_t v___x_773_; 
v_acc_770_ = lean_array_push(v_acc_760_, v___x_769_);
v___x_771_ = lean_unsigned_to_nat(0u);
v___x_772_ = lean_array_get_size(v_children_763_);
v___x_773_ = lean_nat_dec_lt(v___x_771_, v___x_772_);
if (v___x_773_ == 0)
{
lean_dec_ref(v_children_763_);
lean_dec(v_cmdStx_x3f_759_);
return v_acc_770_;
}
else
{
size_t v___x_774_; size_t v___x_775_; lean_object* v___x_776_; 
v___x_774_ = ((size_t)0ULL);
v___x_775_ = lean_usize_of_nat(v___x_772_);
v___x_776_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0(v_cmdStx_x3f_759_, v_children_763_, v___x_774_, v___x_775_, v_acc_770_);
lean_dec_ref(v_children_763_);
return v___x_776_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0___boxed(lean_object* v_cmdStx_x3f_780_, lean_object* v_as_781_, lean_object* v_i_782_, lean_object* v_stop_783_, lean_object* v_b_784_){
_start:
{
size_t v_i_boxed_785_; size_t v_stop_boxed_786_; lean_object* v_res_787_; 
v_i_boxed_785_ = lean_unbox_usize(v_i_782_);
lean_dec(v_i_782_);
v_stop_boxed_786_ = lean_unbox_usize(v_stop_783_);
lean_dec(v_stop_783_);
v_res_787_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints_spec__0(v_cmdStx_x3f_780_, v_as_781_, v_i_boxed_785_, v_stop_boxed_786_, v_b_784_);
lean_dec_ref(v_as_781_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__3(lean_object* v_filePath_788_, lean_object* v_a_789_){
_start:
{
lean_object* v_lean_x3f_790_; lean_object* v_olean_x3f_791_; lean_object* v_oleanServer_x3f_792_; lean_object* v_ilean_x3f_793_; lean_object* v_irSig_x3f_794_; lean_object* v_ir_x3f_795_; lean_object* v_c_x3f_796_; lean_object* v_bc_x3f_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_805_; 
v_lean_x3f_790_ = lean_ctor_get(v_a_789_, 0);
v_olean_x3f_791_ = lean_ctor_get(v_a_789_, 1);
v_oleanServer_x3f_792_ = lean_ctor_get(v_a_789_, 2);
v_ilean_x3f_793_ = lean_ctor_get(v_a_789_, 4);
v_irSig_x3f_794_ = lean_ctor_get(v_a_789_, 5);
v_ir_x3f_795_ = lean_ctor_get(v_a_789_, 6);
v_c_x3f_796_ = lean_ctor_get(v_a_789_, 7);
v_bc_x3f_797_ = lean_ctor_get(v_a_789_, 8);
v_isSharedCheck_805_ = !lean_is_exclusive(v_a_789_);
if (v_isSharedCheck_805_ == 0)
{
lean_object* v_unused_806_; 
v_unused_806_ = lean_ctor_get(v_a_789_, 3);
lean_dec(v_unused_806_);
v___x_799_ = v_a_789_;
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_bc_x3f_797_);
lean_inc(v_c_x3f_796_);
lean_inc(v_ir_x3f_795_);
lean_inc(v_irSig_x3f_794_);
lean_inc(v_ilean_x3f_793_);
lean_inc(v_oleanServer_x3f_792_);
lean_inc(v_olean_x3f_791_);
lean_inc(v_lean_x3f_790_);
lean_dec(v_a_789_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v___x_801_; lean_object* v___x_803_; 
v___x_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_801_, 0, v_filePath_788_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 3, v___x_801_);
v___x_803_ = v___x_799_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_lean_x3f_790_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v_olean_x3f_791_);
lean_ctor_set(v_reuseFailAlloc_804_, 2, v_oleanServer_x3f_792_);
lean_ctor_set(v_reuseFailAlloc_804_, 3, v___x_801_);
lean_ctor_set(v_reuseFailAlloc_804_, 4, v_ilean_x3f_793_);
lean_ctor_set(v_reuseFailAlloc_804_, 5, v_irSig_x3f_794_);
lean_ctor_set(v_reuseFailAlloc_804_, 6, v_ir_x3f_795_);
lean_ctor_set(v_reuseFailAlloc_804_, 7, v_c_x3f_796_);
lean_ctor_set(v_reuseFailAlloc_804_, 8, v_bc_x3f_797_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
return v___x_803_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__1(lean_object* v_filePath_807_, lean_object* v_a_808_){
_start:
{
lean_object* v_lean_x3f_809_; lean_object* v_olean_x3f_810_; lean_object* v_oleanServer_x3f_811_; lean_object* v_oleanPrivate_x3f_812_; lean_object* v_ilean_x3f_813_; lean_object* v_ir_x3f_814_; lean_object* v_c_x3f_815_; lean_object* v_bc_x3f_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_824_; 
v_lean_x3f_809_ = lean_ctor_get(v_a_808_, 0);
v_olean_x3f_810_ = lean_ctor_get(v_a_808_, 1);
v_oleanServer_x3f_811_ = lean_ctor_get(v_a_808_, 2);
v_oleanPrivate_x3f_812_ = lean_ctor_get(v_a_808_, 3);
v_ilean_x3f_813_ = lean_ctor_get(v_a_808_, 4);
v_ir_x3f_814_ = lean_ctor_get(v_a_808_, 6);
v_c_x3f_815_ = lean_ctor_get(v_a_808_, 7);
v_bc_x3f_816_ = lean_ctor_get(v_a_808_, 8);
v_isSharedCheck_824_ = !lean_is_exclusive(v_a_808_);
if (v_isSharedCheck_824_ == 0)
{
lean_object* v_unused_825_; 
v_unused_825_ = lean_ctor_get(v_a_808_, 5);
lean_dec(v_unused_825_);
v___x_818_ = v_a_808_;
v_isShared_819_ = v_isSharedCheck_824_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_bc_x3f_816_);
lean_inc(v_c_x3f_815_);
lean_inc(v_ir_x3f_814_);
lean_inc(v_ilean_x3f_813_);
lean_inc(v_oleanPrivate_x3f_812_);
lean_inc(v_oleanServer_x3f_811_);
lean_inc(v_olean_x3f_810_);
lean_inc(v_lean_x3f_809_);
lean_dec(v_a_808_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_824_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_820_; lean_object* v___x_822_; 
v___x_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_820_, 0, v_filePath_807_);
if (v_isShared_819_ == 0)
{
lean_ctor_set(v___x_818_, 5, v___x_820_);
v___x_822_ = v___x_818_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_823_; 
v_reuseFailAlloc_823_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_823_, 0, v_lean_x3f_809_);
lean_ctor_set(v_reuseFailAlloc_823_, 1, v_olean_x3f_810_);
lean_ctor_set(v_reuseFailAlloc_823_, 2, v_oleanServer_x3f_811_);
lean_ctor_set(v_reuseFailAlloc_823_, 3, v_oleanPrivate_x3f_812_);
lean_ctor_set(v_reuseFailAlloc_823_, 4, v_ilean_x3f_813_);
lean_ctor_set(v_reuseFailAlloc_823_, 5, v___x_820_);
lean_ctor_set(v_reuseFailAlloc_823_, 6, v_ir_x3f_814_);
lean_ctor_set(v_reuseFailAlloc_823_, 7, v_c_x3f_815_);
lean_ctor_set(v_reuseFailAlloc_823_, 8, v_bc_x3f_816_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__4(lean_object* v_filePath_826_, lean_object* v_a_827_){
_start:
{
lean_object* v_lean_x3f_828_; lean_object* v_olean_x3f_829_; lean_object* v_oleanPrivate_x3f_830_; lean_object* v_ilean_x3f_831_; lean_object* v_irSig_x3f_832_; lean_object* v_ir_x3f_833_; lean_object* v_c_x3f_834_; lean_object* v_bc_x3f_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_843_; 
v_lean_x3f_828_ = lean_ctor_get(v_a_827_, 0);
v_olean_x3f_829_ = lean_ctor_get(v_a_827_, 1);
v_oleanPrivate_x3f_830_ = lean_ctor_get(v_a_827_, 3);
v_ilean_x3f_831_ = lean_ctor_get(v_a_827_, 4);
v_irSig_x3f_832_ = lean_ctor_get(v_a_827_, 5);
v_ir_x3f_833_ = lean_ctor_get(v_a_827_, 6);
v_c_x3f_834_ = lean_ctor_get(v_a_827_, 7);
v_bc_x3f_835_ = lean_ctor_get(v_a_827_, 8);
v_isSharedCheck_843_ = !lean_is_exclusive(v_a_827_);
if (v_isSharedCheck_843_ == 0)
{
lean_object* v_unused_844_; 
v_unused_844_ = lean_ctor_get(v_a_827_, 2);
lean_dec(v_unused_844_);
v___x_837_ = v_a_827_;
v_isShared_838_ = v_isSharedCheck_843_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_bc_x3f_835_);
lean_inc(v_c_x3f_834_);
lean_inc(v_ir_x3f_833_);
lean_inc(v_irSig_x3f_832_);
lean_inc(v_ilean_x3f_831_);
lean_inc(v_oleanPrivate_x3f_830_);
lean_inc(v_olean_x3f_829_);
lean_inc(v_lean_x3f_828_);
lean_dec(v_a_827_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_843_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___x_839_; lean_object* v___x_841_; 
v___x_839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_839_, 0, v_filePath_826_);
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 2, v___x_839_);
v___x_841_ = v___x_837_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_lean_x3f_828_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_olean_x3f_829_);
lean_ctor_set(v_reuseFailAlloc_842_, 2, v___x_839_);
lean_ctor_set(v_reuseFailAlloc_842_, 3, v_oleanPrivate_x3f_830_);
lean_ctor_set(v_reuseFailAlloc_842_, 4, v_ilean_x3f_831_);
lean_ctor_set(v_reuseFailAlloc_842_, 5, v_irSig_x3f_832_);
lean_ctor_set(v_reuseFailAlloc_842_, 6, v_ir_x3f_833_);
lean_ctor_set(v_reuseFailAlloc_842_, 7, v_c_x3f_834_);
lean_ctor_set(v_reuseFailAlloc_842_, 8, v_bc_x3f_835_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(lean_object* v_a_845_, lean_object* v_x_846_){
_start:
{
if (!lean_is_scalar(v_x_846_))
{
lean_object* v_key_848_; lean_object* v_tail_849_; uint8_t v___x_850_; 
v_key_848_ = lean_ctor_get(v_x_846_, 0);
v_tail_849_ = lean_ctor_get(v_x_846_, 2);
v___x_850_ = lean_string_dec_eq(v_key_848_, v_a_845_);
if (v___x_850_ == 0)
{
v_x_846_ = v_tail_849_;
goto _start;
}
else
{
return v___x_850_;
}
}
else
{
uint8_t v___x_847_; 
v___x_847_ = 0;
return v___x_847_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg___boxed(lean_object* v_a_852_, lean_object* v_x_853_){
_start:
{
uint8_t v_res_854_; lean_object* v_r_855_; 
v_res_854_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(v_a_852_, v_x_853_);
lean_dec(v_x_853_);
lean_dec_ref(v_a_852_);
v_r_855_ = lean_box(v_res_854_);
return v_r_855_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg(lean_object* v_m_856_, lean_object* v_a_857_){
_start:
{
lean_object* v_buckets_858_; lean_object* v___x_859_; uint64_t v___x_860_; uint64_t v___x_861_; uint64_t v___x_862_; uint64_t v_fold_863_; uint64_t v___x_864_; uint64_t v___x_865_; uint64_t v___x_866_; size_t v___x_867_; size_t v___x_868_; size_t v___x_869_; size_t v___x_870_; size_t v___x_871_; lean_object* v___x_872_; uint8_t v___x_873_; 
v_buckets_858_ = lean_ctor_get(v_m_856_, 1);
v___x_859_ = lean_array_get_size(v_buckets_858_);
v___x_860_ = lean_string_hash(v_a_857_);
v___x_861_ = 32ULL;
v___x_862_ = lean_uint64_shift_right(v___x_860_, v___x_861_);
v_fold_863_ = lean_uint64_xor(v___x_860_, v___x_862_);
v___x_864_ = 16ULL;
v___x_865_ = lean_uint64_shift_right(v_fold_863_, v___x_864_);
v___x_866_ = lean_uint64_xor(v_fold_863_, v___x_865_);
v___x_867_ = lean_uint64_to_usize(v___x_866_);
v___x_868_ = lean_usize_of_nat(v___x_859_);
v___x_869_ = ((size_t)1ULL);
v___x_870_ = lean_usize_sub(v___x_868_, v___x_869_);
v___x_871_ = lean_usize_land(v___x_867_, v___x_870_);
v___x_872_ = lean_array_uget_borrowed(v_buckets_858_, v___x_871_);
v___x_873_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(v_a_857_, v___x_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg___boxed(lean_object* v_m_874_, lean_object* v_a_875_){
_start:
{
uint8_t v_res_876_; lean_object* v_r_877_; 
v_res_876_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg(v_m_874_, v_a_875_);
lean_dec_ref(v_a_875_);
lean_dec_ref(v_m_874_);
v_r_877_ = lean_box(v_res_876_);
return v_r_877_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg(lean_object* v_a_878_, lean_object* v_fallback_879_, lean_object* v_x_880_){
_start:
{
if (!lean_is_scalar(v_x_880_))
{
lean_object* v_key_881_; lean_object* v_value_882_; lean_object* v_tail_883_; uint8_t v___x_884_; 
v_key_881_ = lean_ctor_get(v_x_880_, 0);
v_value_882_ = lean_ctor_get(v_x_880_, 1);
v_tail_883_ = lean_ctor_get(v_x_880_, 2);
v___x_884_ = lean_string_dec_eq(v_key_881_, v_a_878_);
if (v___x_884_ == 0)
{
v_x_880_ = v_tail_883_;
goto _start;
}
else
{
lean_inc(v_value_882_);
return v_value_882_;
}
}
else
{
lean_inc(v_fallback_879_);
return v_fallback_879_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg___boxed(lean_object* v_a_886_, lean_object* v_fallback_887_, lean_object* v_x_888_){
_start:
{
lean_object* v_res_889_; 
v_res_889_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg(v_a_886_, v_fallback_887_, v_x_888_);
lean_dec(v_x_888_);
lean_dec(v_fallback_887_);
lean_dec_ref(v_a_886_);
return v_res_889_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg(lean_object* v_m_890_, lean_object* v_a_891_, lean_object* v_fallback_892_){
_start:
{
lean_object* v_buckets_893_; lean_object* v___x_894_; uint64_t v___x_895_; uint64_t v___x_896_; uint64_t v___x_897_; uint64_t v_fold_898_; uint64_t v___x_899_; uint64_t v___x_900_; uint64_t v___x_901_; size_t v___x_902_; size_t v___x_903_; size_t v___x_904_; size_t v___x_905_; size_t v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v_buckets_893_ = lean_ctor_get(v_m_890_, 1);
v___x_894_ = lean_array_get_size(v_buckets_893_);
v___x_895_ = lean_string_hash(v_a_891_);
v___x_896_ = 32ULL;
v___x_897_ = lean_uint64_shift_right(v___x_895_, v___x_896_);
v_fold_898_ = lean_uint64_xor(v___x_895_, v___x_897_);
v___x_899_ = 16ULL;
v___x_900_ = lean_uint64_shift_right(v_fold_898_, v___x_899_);
v___x_901_ = lean_uint64_xor(v_fold_898_, v___x_900_);
v___x_902_ = lean_uint64_to_usize(v___x_901_);
v___x_903_ = lean_usize_of_nat(v___x_894_);
v___x_904_ = ((size_t)1ULL);
v___x_905_ = lean_usize_sub(v___x_903_, v___x_904_);
v___x_906_ = lean_usize_land(v___x_902_, v___x_905_);
v___x_907_ = lean_array_uget_borrowed(v_buckets_893_, v___x_906_);
v___x_908_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg(v_a_891_, v_fallback_892_, v___x_907_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg___boxed(lean_object* v_m_909_, lean_object* v_a_910_, lean_object* v_fallback_911_){
_start:
{
lean_object* v_res_912_; 
v_res_912_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg(v_m_909_, v_a_910_, v_fallback_911_);
lean_dec(v_fallback_911_);
lean_dec_ref(v_a_910_);
lean_dec_ref(v_m_909_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__2(lean_object* v_filePath_913_, lean_object* v_a_914_){
_start:
{
lean_object* v_lean_x3f_915_; lean_object* v_olean_x3f_916_; lean_object* v_oleanServer_x3f_917_; lean_object* v_oleanPrivate_x3f_918_; lean_object* v_ilean_x3f_919_; lean_object* v_irSig_x3f_920_; lean_object* v_c_x3f_921_; lean_object* v_bc_x3f_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_930_; 
v_lean_x3f_915_ = lean_ctor_get(v_a_914_, 0);
v_olean_x3f_916_ = lean_ctor_get(v_a_914_, 1);
v_oleanServer_x3f_917_ = lean_ctor_get(v_a_914_, 2);
v_oleanPrivate_x3f_918_ = lean_ctor_get(v_a_914_, 3);
v_ilean_x3f_919_ = lean_ctor_get(v_a_914_, 4);
v_irSig_x3f_920_ = lean_ctor_get(v_a_914_, 5);
v_c_x3f_921_ = lean_ctor_get(v_a_914_, 7);
v_bc_x3f_922_ = lean_ctor_get(v_a_914_, 8);
v_isSharedCheck_930_ = !lean_is_exclusive(v_a_914_);
if (v_isSharedCheck_930_ == 0)
{
lean_object* v_unused_931_; 
v_unused_931_ = lean_ctor_get(v_a_914_, 6);
lean_dec(v_unused_931_);
v___x_924_ = v_a_914_;
v_isShared_925_ = v_isSharedCheck_930_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_bc_x3f_922_);
lean_inc(v_c_x3f_921_);
lean_inc(v_irSig_x3f_920_);
lean_inc(v_ilean_x3f_919_);
lean_inc(v_oleanPrivate_x3f_918_);
lean_inc(v_oleanServer_x3f_917_);
lean_inc(v_olean_x3f_916_);
lean_inc(v_lean_x3f_915_);
lean_dec(v_a_914_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_930_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_926_, 0, v_filePath_913_);
if (v_isShared_925_ == 0)
{
lean_ctor_set(v___x_924_, 6, v___x_926_);
v___x_928_ = v___x_924_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v_lean_x3f_915_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v_olean_x3f_916_);
lean_ctor_set(v_reuseFailAlloc_929_, 2, v_oleanServer_x3f_917_);
lean_ctor_set(v_reuseFailAlloc_929_, 3, v_oleanPrivate_x3f_918_);
lean_ctor_set(v_reuseFailAlloc_929_, 4, v_ilean_x3f_919_);
lean_ctor_set(v_reuseFailAlloc_929_, 5, v_irSig_x3f_920_);
lean_ctor_set(v_reuseFailAlloc_929_, 6, v___x_926_);
lean_ctor_set(v_reuseFailAlloc_929_, 7, v_c_x3f_921_);
lean_ctor_set(v_reuseFailAlloc_929_, 8, v_bc_x3f_922_);
v___x_928_ = v_reuseFailAlloc_929_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
return v___x_928_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__0(lean_object* v_filePath_932_, lean_object* v_a_933_){
_start:
{
lean_object* v_lean_x3f_934_; lean_object* v_oleanServer_x3f_935_; lean_object* v_oleanPrivate_x3f_936_; lean_object* v_ilean_x3f_937_; lean_object* v_irSig_x3f_938_; lean_object* v_ir_x3f_939_; lean_object* v_c_x3f_940_; lean_object* v_bc_x3f_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_949_; 
v_lean_x3f_934_ = lean_ctor_get(v_a_933_, 0);
v_oleanServer_x3f_935_ = lean_ctor_get(v_a_933_, 2);
v_oleanPrivate_x3f_936_ = lean_ctor_get(v_a_933_, 3);
v_ilean_x3f_937_ = lean_ctor_get(v_a_933_, 4);
v_irSig_x3f_938_ = lean_ctor_get(v_a_933_, 5);
v_ir_x3f_939_ = lean_ctor_get(v_a_933_, 6);
v_c_x3f_940_ = lean_ctor_get(v_a_933_, 7);
v_bc_x3f_941_ = lean_ctor_get(v_a_933_, 8);
v_isSharedCheck_949_ = !lean_is_exclusive(v_a_933_);
if (v_isSharedCheck_949_ == 0)
{
lean_object* v_unused_950_; 
v_unused_950_ = lean_ctor_get(v_a_933_, 1);
lean_dec(v_unused_950_);
v___x_943_ = v_a_933_;
v_isShared_944_ = v_isSharedCheck_949_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_bc_x3f_941_);
lean_inc(v_c_x3f_940_);
lean_inc(v_ir_x3f_939_);
lean_inc(v_irSig_x3f_938_);
lean_inc(v_ilean_x3f_937_);
lean_inc(v_oleanPrivate_x3f_936_);
lean_inc(v_oleanServer_x3f_935_);
lean_inc(v_lean_x3f_934_);
lean_dec(v_a_933_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_949_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v___x_945_; lean_object* v___x_947_; 
v___x_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_945_, 0, v_filePath_932_);
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 1, v___x_945_);
v___x_947_ = v___x_943_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_lean_x3f_934_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v___x_945_);
lean_ctor_set(v_reuseFailAlloc_948_, 2, v_oleanServer_x3f_935_);
lean_ctor_set(v_reuseFailAlloc_948_, 3, v_oleanPrivate_x3f_936_);
lean_ctor_set(v_reuseFailAlloc_948_, 4, v_ilean_x3f_937_);
lean_ctor_set(v_reuseFailAlloc_948_, 5, v_irSig_x3f_938_);
lean_ctor_set(v_reuseFailAlloc_948_, 6, v_ir_x3f_939_);
lean_ctor_set(v_reuseFailAlloc_948_, 7, v_c_x3f_940_);
lean_ctor_set(v_reuseFailAlloc_948_, 8, v_bc_x3f_941_);
v___x_947_ = v_reuseFailAlloc_948_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
return v___x_947_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4___redArg(lean_object* v_a_951_, lean_object* v_b_952_, lean_object* v_x_953_){
_start:
{
if (!lean_is_scalar(v_x_953_))
{
lean_object* v_key_954_; lean_object* v_value_955_; lean_object* v_tail_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_968_; 
v_key_954_ = lean_ctor_get(v_x_953_, 0);
v_value_955_ = lean_ctor_get(v_x_953_, 1);
v_tail_956_ = lean_ctor_get(v_x_953_, 2);
v_isSharedCheck_968_ = !lean_is_exclusive(v_x_953_);
if (v_isSharedCheck_968_ == 0)
{
v___x_958_ = v_x_953_;
v_isShared_959_ = v_isSharedCheck_968_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_tail_956_);
lean_inc(v_value_955_);
lean_inc(v_key_954_);
lean_dec(v_x_953_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_968_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
uint8_t v___x_960_; 
v___x_960_ = lean_string_dec_eq(v_key_954_, v_a_951_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; lean_object* v___x_963_; 
v___x_961_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4___redArg(v_a_951_, v_b_952_, v_tail_956_);
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 2, v___x_961_);
v___x_963_ = v___x_958_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_key_954_);
lean_ctor_set(v_reuseFailAlloc_964_, 1, v_value_955_);
lean_ctor_set(v_reuseFailAlloc_964_, 2, v___x_961_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
return v___x_963_;
}
}
else
{
lean_object* v___x_966_; 
lean_dec(v_value_955_);
lean_dec(v_key_954_);
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 1, v_b_952_);
lean_ctor_set(v___x_958_, 0, v_a_951_);
v___x_966_ = v___x_958_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_a_951_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_b_952_);
lean_ctor_set(v_reuseFailAlloc_967_, 2, v_tail_956_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
else
{
lean_dec(v_b_952_);
lean_dec_ref(v_a_951_);
return v_x_953_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9___redArg(lean_object* v_x_969_, lean_object* v_x_970_){
_start:
{
if (!lean_is_scalar(v_x_970_))
{
lean_object* v_key_971_; lean_object* v_value_972_; lean_object* v_tail_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_996_; 
v_key_971_ = lean_ctor_get(v_x_970_, 0);
v_value_972_ = lean_ctor_get(v_x_970_, 1);
v_tail_973_ = lean_ctor_get(v_x_970_, 2);
v_isSharedCheck_996_ = !lean_is_exclusive(v_x_970_);
if (v_isSharedCheck_996_ == 0)
{
v___x_975_ = v_x_970_;
v_isShared_976_ = v_isSharedCheck_996_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_tail_973_);
lean_inc(v_value_972_);
lean_inc(v_key_971_);
lean_dec(v_x_970_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_996_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_977_; uint64_t v___x_978_; uint64_t v___x_979_; uint64_t v___x_980_; uint64_t v_fold_981_; uint64_t v___x_982_; uint64_t v___x_983_; uint64_t v___x_984_; size_t v___x_985_; size_t v___x_986_; size_t v___x_987_; size_t v___x_988_; size_t v___x_989_; lean_object* v___x_990_; lean_object* v___x_992_; 
v___x_977_ = lean_array_get_size(v_x_969_);
v___x_978_ = lean_string_hash(v_key_971_);
v___x_979_ = 32ULL;
v___x_980_ = lean_uint64_shift_right(v___x_978_, v___x_979_);
v_fold_981_ = lean_uint64_xor(v___x_978_, v___x_980_);
v___x_982_ = 16ULL;
v___x_983_ = lean_uint64_shift_right(v_fold_981_, v___x_982_);
v___x_984_ = lean_uint64_xor(v_fold_981_, v___x_983_);
v___x_985_ = lean_uint64_to_usize(v___x_984_);
v___x_986_ = lean_usize_of_nat(v___x_977_);
v___x_987_ = ((size_t)1ULL);
v___x_988_ = lean_usize_sub(v___x_986_, v___x_987_);
v___x_989_ = lean_usize_land(v___x_985_, v___x_988_);
v___x_990_ = lean_array_uget_borrowed(v_x_969_, v___x_989_);
lean_inc(v___x_990_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 2, v___x_990_);
v___x_992_ = v___x_975_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_key_971_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v_value_972_);
lean_ctor_set(v_reuseFailAlloc_995_, 2, v___x_990_);
v___x_992_ = v_reuseFailAlloc_995_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
lean_object* v___x_993_; 
v___x_993_ = lean_array_uset(v_x_969_, v___x_989_, v___x_992_);
v_x_969_ = v___x_993_;
v_x_970_ = v_tail_973_;
goto _start;
}
}
}
else
{
return v_x_969_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4___redArg(lean_object* v_i_997_, lean_object* v_source_998_, lean_object* v_target_999_){
_start:
{
lean_object* v___x_1000_; uint8_t v___x_1001_; 
v___x_1000_ = lean_array_get_size(v_source_998_);
v___x_1001_ = lean_nat_dec_lt(v_i_997_, v___x_1000_);
if (v___x_1001_ == 0)
{
lean_dec_ref(v_source_998_);
lean_dec(v_i_997_);
return v_target_999_;
}
else
{
lean_object* v_xs_1002_; lean_object* v_es_1003_; lean_object* v___x_1004_; lean_object* v_source_1005_; lean_object* v_target_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; 
v_xs_1002_ = lean_ensure_exclusive_array(v_source_998_);
v_es_1003_ = lean_array_fget_borrowed(v_xs_1002_, v_i_997_);
v___x_1004_ = lean_box(0);
v_source_1005_ = lean_array_fset_exclusive_no_dec(v_xs_1002_, v_i_997_, v___x_1004_);
v_target_1006_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9___redArg(v_target_999_, v_es_1003_);
v___x_1007_ = lean_unsigned_to_nat(1u);
v___x_1008_ = lean_nat_add(v_i_997_, v___x_1007_);
lean_dec(v_i_997_);
v_i_997_ = v___x_1008_;
v_source_998_ = v_source_1005_;
v_target_999_ = v_target_1006_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3___redArg(lean_object* v_data_1010_){
_start:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v_nbuckets_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1011_ = lean_array_get_size(v_data_1010_);
v___x_1012_ = lean_unsigned_to_nat(2u);
v_nbuckets_1013_ = lean_nat_mul(v___x_1011_, v___x_1012_);
v___x_1014_ = lean_unsigned_to_nat(0u);
v___x_1015_ = lean_box(0);
v___x_1016_ = lean_mk_array(v_nbuckets_1013_, v___x_1015_);
v___x_1017_ = lean_array_propagate_mark(v_data_1010_, v___x_1016_);
v___x_1018_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4___redArg(v___x_1014_, v_data_1010_, v___x_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1___redArg(lean_object* v_m_1019_, lean_object* v_a_1020_, lean_object* v_b_1021_){
_start:
{
lean_object* v_size_1022_; lean_object* v_buckets_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1066_; 
v_size_1022_ = lean_ctor_get(v_m_1019_, 0);
v_buckets_1023_ = lean_ctor_get(v_m_1019_, 1);
v_isSharedCheck_1066_ = !lean_is_exclusive(v_m_1019_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1025_ = v_m_1019_;
v_isShared_1026_ = v_isSharedCheck_1066_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_buckets_1023_);
lean_inc(v_size_1022_);
lean_dec(v_m_1019_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1066_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___x_1027_; uint64_t v___x_1028_; uint64_t v___x_1029_; uint64_t v___x_1030_; uint64_t v_fold_1031_; uint64_t v___x_1032_; uint64_t v___x_1033_; uint64_t v___x_1034_; size_t v___x_1035_; size_t v___x_1036_; size_t v___x_1037_; size_t v___x_1038_; size_t v___x_1039_; lean_object* v_bkt_1040_; uint8_t v___x_1041_; 
v___x_1027_ = lean_array_get_size(v_buckets_1023_);
v___x_1028_ = lean_string_hash(v_a_1020_);
v___x_1029_ = 32ULL;
v___x_1030_ = lean_uint64_shift_right(v___x_1028_, v___x_1029_);
v_fold_1031_ = lean_uint64_xor(v___x_1028_, v___x_1030_);
v___x_1032_ = 16ULL;
v___x_1033_ = lean_uint64_shift_right(v_fold_1031_, v___x_1032_);
v___x_1034_ = lean_uint64_xor(v_fold_1031_, v___x_1033_);
v___x_1035_ = lean_uint64_to_usize(v___x_1034_);
v___x_1036_ = lean_usize_of_nat(v___x_1027_);
v___x_1037_ = ((size_t)1ULL);
v___x_1038_ = lean_usize_sub(v___x_1036_, v___x_1037_);
v___x_1039_ = lean_usize_land(v___x_1035_, v___x_1038_);
v_bkt_1040_ = lean_array_uget_borrowed(v_buckets_1023_, v___x_1039_);
v___x_1041_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(v_a_1020_, v_bkt_1040_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; lean_object* v_size_x27_1043_; lean_object* v___x_1044_; lean_object* v_buckets_x27_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1042_ = lean_unsigned_to_nat(1u);
v_size_x27_1043_ = lean_nat_add(v_size_1022_, v___x_1042_);
lean_dec(v_size_1022_);
lean_inc(v_bkt_1040_);
v___x_1044_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1044_, 0, v_a_1020_);
lean_ctor_set(v___x_1044_, 1, v_b_1021_);
lean_ctor_set(v___x_1044_, 2, v_bkt_1040_);
v_buckets_x27_1045_ = lean_array_uset(v_buckets_1023_, v___x_1039_, v___x_1044_);
v___x_1046_ = lean_unsigned_to_nat(4u);
v___x_1047_ = lean_nat_mul(v_size_x27_1043_, v___x_1046_);
v___x_1048_ = lean_unsigned_to_nat(3u);
v___x_1049_ = lean_nat_div(v___x_1047_, v___x_1048_);
lean_dec(v___x_1047_);
v___x_1050_ = lean_array_get_size(v_buckets_x27_1045_);
v___x_1051_ = lean_nat_dec_le(v___x_1049_, v___x_1050_);
lean_dec(v___x_1049_);
if (v___x_1051_ == 0)
{
lean_object* v_val_1052_; lean_object* v___x_1054_; 
v_val_1052_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3___redArg(v_buckets_x27_1045_);
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 1, v_val_1052_);
lean_ctor_set(v___x_1025_, 0, v_size_x27_1043_);
v___x_1054_ = v___x_1025_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_size_x27_1043_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v_val_1052_);
v___x_1054_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
return v___x_1054_;
}
}
else
{
lean_object* v___x_1057_; 
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 1, v_buckets_x27_1045_);
lean_ctor_set(v___x_1025_, 0, v_size_x27_1043_);
v___x_1057_ = v___x_1025_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_size_x27_1043_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v_buckets_x27_1045_);
v___x_1057_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
return v___x_1057_;
}
}
}
else
{
lean_object* v___x_1059_; lean_object* v_buckets_x27_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1064_; 
lean_inc(v_bkt_1040_);
v___x_1059_ = lean_box(0);
v_buckets_x27_1060_ = lean_array_uset(v_buckets_1023_, v___x_1039_, v___x_1059_);
v___x_1061_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4___redArg(v_a_1020_, v_b_1021_, v_bkt_1040_);
v___x_1062_ = lean_array_uset(v_buckets_x27_1060_, v___x_1039_, v___x_1061_);
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 1, v___x_1062_);
v___x_1064_ = v___x_1025_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_size_1022_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v___x_1062_);
v___x_1064_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
return v___x_1064_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3(lean_object* v_as_1075_, size_t v_sz_1076_, size_t v_i_1077_, lean_object* v_b_1078_){
_start:
{
uint8_t v___x_1079_; 
v___x_1079_ = lean_usize_dec_lt(v_i_1077_, v_sz_1076_);
if (v___x_1079_ == 0)
{
return v_b_1078_;
}
else
{
lean_object* v_fst_1080_; lean_object* v_snd_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1131_; 
v_fst_1080_ = lean_ctor_get(v_b_1078_, 0);
v_snd_1081_ = lean_ctor_get(v_b_1078_, 1);
v_isSharedCheck_1131_ = !lean_is_exclusive(v_b_1078_);
if (v_isSharedCheck_1131_ == 0)
{
v___x_1083_ = v_b_1078_;
v_isShared_1084_ = v_isSharedCheck_1131_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_snd_1081_);
lean_inc(v_fst_1080_);
lean_dec(v_b_1078_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1131_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v_order_1088_; lean_object* v_fst_1100_; lean_object* v_snd_1101_; lean_object* v_a_1104_; lean_object* v_filePath_1105_; lean_object* v___f_1106_; lean_object* v___x_1107_; 
v_a_1104_ = lean_array_uget_borrowed(v_as_1075_, v_i_1077_);
v_filePath_1105_ = lean_ctor_get(v_a_1104_, 0);
lean_inc_ref_n(v_filePath_1105_, 2);
v___f_1106_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__0), 2, 1);
lean_closure_set(v___f_1106_, 0, v_filePath_1105_);
v___x_1107_ = l_System_FilePath_extension(v_filePath_1105_);
if (lean_obj_tag(v___x_1107_) == 1)
{
lean_object* v_val_1108_; lean_object* v___x_1109_; uint8_t v___x_1110_; 
v_val_1108_ = lean_ctor_get(v___x_1107_, 0);
lean_inc(v_val_1108_);
lean_dec_ref_known(v___x_1107_, 1);
v___x_1109_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__1));
v___x_1110_ = lean_string_dec_eq(v_val_1108_, v___x_1109_);
if (v___x_1110_ == 0)
{
lean_object* v___x_1111_; uint8_t v___x_1112_; 
v___x_1111_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__2));
v___x_1112_ = lean_string_dec_eq(v_val_1108_, v___x_1111_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1113_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__3));
v___x_1114_ = lean_string_dec_eq(v_val_1108_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_object* v___x_1115_; uint8_t v___x_1116_; 
v___x_1115_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__4));
v___x_1116_ = lean_string_dec_eq(v_val_1108_, v___x_1115_);
lean_dec(v_val_1108_);
if (v___x_1116_ == 0)
{
lean_inc_ref(v_filePath_1105_);
v_fst_1100_ = v_filePath_1105_;
v_snd_1101_ = v___f_1106_;
goto v___jp_1099_;
}
else
{
lean_object* v___f_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; 
lean_dec_ref(v___f_1106_);
lean_inc_ref_n(v_filePath_1105_, 2);
v___f_1117_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__1), 2, 1);
lean_closure_set(v___f_1117_, 0, v_filePath_1105_);
v___x_1118_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__5));
v___x_1119_ = l_System_FilePath_withExtension(v_filePath_1105_, v___x_1118_);
v___x_1120_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__6));
v___x_1121_ = l_System_FilePath_withExtension(v___x_1119_, v___x_1120_);
v_fst_1100_ = v___x_1121_;
v_snd_1101_ = v___f_1117_;
goto v___jp_1099_;
}
}
else
{
lean_object* v___f_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; 
lean_dec(v_val_1108_);
lean_dec_ref(v___f_1106_);
lean_inc_ref_n(v_filePath_1105_, 2);
v___f_1122_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__2), 2, 1);
lean_closure_set(v___f_1122_, 0, v_filePath_1105_);
v___x_1123_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__6));
v___x_1124_ = l_System_FilePath_withExtension(v_filePath_1105_, v___x_1123_);
v_fst_1100_ = v___x_1124_;
v_snd_1101_ = v___f_1122_;
goto v___jp_1099_;
}
}
else
{
lean_object* v___f_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
lean_dec(v_val_1108_);
lean_dec_ref(v___f_1106_);
lean_inc_ref_n(v_filePath_1105_, 2);
v___f_1125_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__3), 2, 1);
lean_closure_set(v___f_1125_, 0, v_filePath_1105_);
v___x_1126_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__5));
v___x_1127_ = l_System_FilePath_withExtension(v_filePath_1105_, v___x_1126_);
v_fst_1100_ = v___x_1127_;
v_snd_1101_ = v___f_1125_;
goto v___jp_1099_;
}
}
else
{
lean_object* v___f_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; 
lean_dec(v_val_1108_);
lean_dec_ref(v___f_1106_);
lean_inc_ref_n(v_filePath_1105_, 2);
v___f_1128_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___lam__4), 2, 1);
lean_closure_set(v___f_1128_, 0, v_filePath_1105_);
v___x_1129_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__5));
v___x_1130_ = l_System_FilePath_withExtension(v_filePath_1105_, v___x_1129_);
v_fst_1100_ = v___x_1130_;
v_snd_1101_ = v___f_1128_;
goto v___jp_1099_;
}
}
else
{
lean_dec(v___x_1107_);
lean_inc_ref(v_filePath_1105_);
v_fst_1100_ = v_filePath_1105_;
v_snd_1101_ = v___f_1106_;
goto v___jp_1099_;
}
v___jp_1085_:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1094_; 
v___x_1089_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___closed__0));
v___x_1090_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg(v_snd_1081_, v___y_1087_, v___x_1089_);
v___x_1091_ = lean_apply_1(v___y_1086_, v___x_1090_);
v___x_1092_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1___redArg(v_snd_1081_, v___y_1087_, v___x_1091_);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 1, v___x_1092_);
lean_ctor_set(v___x_1083_, 0, v_order_1088_);
v___x_1094_ = v___x_1083_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v_order_1088_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v___x_1092_);
v___x_1094_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
size_t v___x_1095_; size_t v___x_1096_; 
v___x_1095_ = ((size_t)1ULL);
v___x_1096_ = lean_usize_add(v_i_1077_, v___x_1095_);
v_i_1077_ = v___x_1096_;
v_b_1078_ = v___x_1094_;
goto _start;
}
}
v___jp_1099_:
{
uint8_t v___x_1102_; 
v___x_1102_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg(v_snd_1081_, v_fst_1100_);
if (v___x_1102_ == 0)
{
lean_object* v___x_1103_; 
lean_inc_ref(v_fst_1100_);
v___x_1103_ = lean_array_push(v_fst_1080_, v_fst_1100_);
v___y_1086_ = v_snd_1101_;
v___y_1087_ = v_fst_1100_;
v_order_1088_ = v___x_1103_;
goto v___jp_1085_;
}
else
{
v___y_1086_ = v_snd_1101_;
v___y_1087_ = v_fst_1100_;
v_order_1088_ = v_fst_1080_;
goto v___jp_1085_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3___boxed(lean_object* v_as_1132_, lean_object* v_sz_1133_, lean_object* v_i_1134_, lean_object* v_b_1135_){
_start:
{
size_t v_sz_boxed_1136_; size_t v_i_boxed_1137_; lean_object* v_res_1138_; 
v_sz_boxed_1136_ = lean_unbox_usize(v_sz_1133_);
lean_dec(v_sz_1133_);
v_i_boxed_1137_ = lean_unbox_usize(v_i_1134_);
lean_dec(v_i_1134_);
v_res_1138_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3(v_as_1132_, v_sz_boxed_1136_, v_i_boxed_1137_, v_b_1135_);
lean_dec_ref(v_as_1132_);
return v_res_1138_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8_spec__10(lean_object* v_msg_1139_){
_start:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1140_ = l_Lean_instInhabitedModuleArtifacts_default;
v___x_1141_ = lean_panic_fn_borrowed(v___x_1140_, v_msg_1139_);
return v___x_1141_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3(void){
_start:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1145_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__2));
v___x_1146_ = lean_unsigned_to_nat(11u);
v___x_1147_ = lean_unsigned_to_nat(163u);
v___x_1148_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__1));
v___x_1149_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__0));
v___x_1150_ = l_mkPanicMessageWithDecl(v___x_1149_, v___x_1148_, v___x_1147_, v___x_1146_, v___x_1145_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8(lean_object* v_a_1151_, lean_object* v_x_1152_){
_start:
{
if (!lean_is_scalar(v_x_1152_))
{
lean_object* v_key_1155_; lean_object* v_value_1156_; lean_object* v_tail_1157_; uint8_t v___x_1158_; 
v_key_1155_ = lean_ctor_get(v_x_1152_, 0);
v_value_1156_ = lean_ctor_get(v_x_1152_, 1);
v_tail_1157_ = lean_ctor_get(v_x_1152_, 2);
v___x_1158_ = lean_string_dec_eq(v_key_1155_, v_a_1151_);
if (v___x_1158_ == 0)
{
v_x_1152_ = v_tail_1157_;
goto _start;
}
else
{
lean_inc(v_value_1156_);
return v_value_1156_;
}
}
else
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___closed__3);
v___x_1154_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8_spec__10(v___x_1153_);
return v___x_1154_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8___boxed(lean_object* v_a_1160_, lean_object* v_x_1161_){
_start:
{
lean_object* v_res_1162_; 
v_res_1162_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8(v_a_1160_, v_x_1161_);
lean_dec(v_x_1161_);
lean_dec_ref(v_a_1160_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4(lean_object* v_m_1163_, lean_object* v_a_1164_){
_start:
{
lean_object* v_buckets_1165_; lean_object* v___x_1166_; uint64_t v___x_1167_; uint64_t v___x_1168_; uint64_t v___x_1169_; uint64_t v_fold_1170_; uint64_t v___x_1171_; uint64_t v___x_1172_; uint64_t v___x_1173_; size_t v___x_1174_; size_t v___x_1175_; size_t v___x_1176_; size_t v___x_1177_; size_t v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v_buckets_1165_ = lean_ctor_get(v_m_1163_, 1);
v___x_1166_ = lean_array_get_size(v_buckets_1165_);
v___x_1167_ = lean_string_hash(v_a_1164_);
v___x_1168_ = 32ULL;
v___x_1169_ = lean_uint64_shift_right(v___x_1167_, v___x_1168_);
v_fold_1170_ = lean_uint64_xor(v___x_1167_, v___x_1169_);
v___x_1171_ = 16ULL;
v___x_1172_ = lean_uint64_shift_right(v_fold_1170_, v___x_1171_);
v___x_1173_ = lean_uint64_xor(v_fold_1170_, v___x_1172_);
v___x_1174_ = lean_uint64_to_usize(v___x_1173_);
v___x_1175_ = lean_usize_of_nat(v___x_1166_);
v___x_1176_ = ((size_t)1ULL);
v___x_1177_ = lean_usize_sub(v___x_1175_, v___x_1176_);
v___x_1178_ = lean_usize_land(v___x_1174_, v___x_1177_);
v___x_1179_ = lean_array_uget_borrowed(v_buckets_1165_, v___x_1178_);
v___x_1180_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4_spec__8(v_a_1164_, v___x_1179_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4___boxed(lean_object* v_m_1181_, lean_object* v_a_1182_){
_start:
{
lean_object* v_res_1183_; 
v_res_1183_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4(v_m_1181_, v_a_1182_);
lean_dec_ref(v_a_1182_);
lean_dec_ref(v_m_1181_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5(lean_object* v___x_1184_, size_t v_sz_1185_, size_t v_i_1186_, lean_object* v_bs_1187_){
_start:
{
uint8_t v___x_1188_; 
v___x_1188_ = lean_usize_dec_lt(v_i_1186_, v_sz_1185_);
if (v___x_1188_ == 0)
{
return v_bs_1187_;
}
else
{
lean_object* v_v_1189_; lean_object* v___x_1190_; lean_object* v_bs_x27_1191_; lean_object* v___x_1192_; size_t v___x_1193_; size_t v___x_1194_; lean_object* v___x_1195_; 
v_v_1189_ = lean_array_uget(v_bs_1187_, v_i_1186_);
v___x_1190_ = lean_unsigned_to_nat(0u);
v_bs_x27_1191_ = lean_array_uset(v_bs_1187_, v_i_1186_, v___x_1190_);
v___x_1192_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__4(v___x_1184_, v_v_1189_);
lean_dec(v_v_1189_);
v___x_1193_ = ((size_t)1ULL);
v___x_1194_ = lean_usize_add(v_i_1186_, v___x_1193_);
v___x_1195_ = lean_array_uset(v_bs_x27_1191_, v_i_1186_, v___x_1192_);
v_i_1186_ = v___x_1194_;
v_bs_1187_ = v___x_1195_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5___boxed(lean_object* v___x_1197_, lean_object* v_sz_1198_, lean_object* v_i_1199_, lean_object* v_bs_1200_){
_start:
{
size_t v_sz_boxed_1201_; size_t v_i_boxed_1202_; lean_object* v_res_1203_; 
v_sz_boxed_1201_ = lean_unbox_usize(v_sz_1198_);
lean_dec(v_sz_1198_);
v_i_boxed_1202_ = lean_unbox_usize(v_i_1199_);
lean_dec(v_i_1199_);
v_res_1203_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5(v___x_1197_, v_sz_boxed_1201_, v_i_boxed_1202_, v_bs_1200_);
lean_dec_ref(v___x_1197_);
return v_res_1203_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1(void){
_start:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
v___x_1206_ = lean_box(0);
v___x_1207_ = lean_unsigned_to_nat(16u);
v___x_1208_ = lean_mk_array(v___x_1207_, v___x_1206_);
return v___x_1208_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2(void){
_start:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v_byBase_1211_; 
v___x_1209_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1, &l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__1);
v___x_1210_ = lean_unsigned_to_nat(0u);
v_byBase_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_byBase_1211_, 0, v___x_1210_);
lean_ctor_set(v_byBase_1211_, 1, v___x_1209_);
return v_byBase_1211_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3(void){
_start:
{
lean_object* v_byBase_1212_; lean_object* v_order_1213_; lean_object* v___x_1214_; 
v_byBase_1212_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2, &l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__2);
v_order_1213_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__0));
v___x_1214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1214_, 0, v_order_1213_);
lean_ctor_set(v___x_1214_, 1, v_byBase_1212_);
return v___x_1214_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts(lean_object* v_regions_1215_){
_start:
{
lean_object* v___x_1216_; size_t v_sz_1217_; size_t v___x_1218_; lean_object* v___x_1219_; lean_object* v_fst_1220_; lean_object* v_snd_1221_; size_t v_sz_1222_; lean_object* v___x_1223_; 
v___x_1216_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3, &l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___closed__3);
v_sz_1217_ = lean_array_size(v_regions_1215_);
v___x_1218_ = ((size_t)0ULL);
v___x_1219_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__3(v_regions_1215_, v_sz_1217_, v___x_1218_, v___x_1216_);
v_fst_1220_ = lean_ctor_get(v___x_1219_, 0);
lean_inc(v_fst_1220_);
v_snd_1221_ = lean_ctor_get(v___x_1219_, 1);
lean_inc(v_snd_1221_);
lean_dec_ref(v___x_1219_);
v_sz_1222_ = lean_array_size(v_fst_1220_);
v___x_1223_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__5(v_snd_1221_, v_sz_1222_, v___x_1218_, v_fst_1220_);
lean_dec(v_snd_1221_);
return v___x_1223_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts___boxed(lean_object* v_regions_1224_){
_start:
{
lean_object* v_res_1225_; 
v_res_1225_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts(v_regions_1224_);
lean_dec_ref(v_regions_1224_);
return v_res_1225_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0(lean_object* v_00_u03b2_1226_, lean_object* v_m_1227_, lean_object* v_a_1228_, lean_object* v_fallback_1229_){
_start:
{
lean_object* v___x_1230_; 
v___x_1230_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___redArg(v_m_1227_, v_a_1228_, v_fallback_1229_);
return v___x_1230_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0___boxed(lean_object* v_00_u03b2_1231_, lean_object* v_m_1232_, lean_object* v_a_1233_, lean_object* v_fallback_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0(v_00_u03b2_1231_, v_m_1232_, v_a_1233_, v_fallback_1234_);
lean_dec(v_fallback_1234_);
lean_dec_ref(v_a_1233_);
lean_dec_ref(v_m_1232_);
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1(lean_object* v_00_u03b2_1236_, lean_object* v_m_1237_, lean_object* v_a_1238_, lean_object* v_b_1239_){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1___redArg(v_m_1237_, v_a_1238_, v_b_1239_);
return v___x_1240_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2(lean_object* v_00_u03b2_1241_, lean_object* v_m_1242_, lean_object* v_a_1243_){
_start:
{
uint8_t v___x_1244_; 
v___x_1244_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___redArg(v_m_1242_, v_a_1243_);
return v___x_1244_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2___boxed(lean_object* v_00_u03b2_1245_, lean_object* v_m_1246_, lean_object* v_a_1247_){
_start:
{
uint8_t v_res_1248_; lean_object* v_r_1249_; 
v_res_1248_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__2(v_00_u03b2_1245_, v_m_1246_, v_a_1247_);
lean_dec_ref(v_a_1247_);
lean_dec_ref(v_m_1246_);
v_r_1249_ = lean_box(v_res_1248_);
return v_r_1249_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0(lean_object* v_00_u03b2_1250_, lean_object* v_a_1251_, lean_object* v_fallback_1252_, lean_object* v_x_1253_){
_start:
{
lean_object* v___x_1254_; 
v___x_1254_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___redArg(v_a_1251_, v_fallback_1252_, v_x_1253_);
return v___x_1254_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1255_, lean_object* v_a_1256_, lean_object* v_fallback_1257_, lean_object* v_x_1258_){
_start:
{
lean_object* v_res_1259_; 
v_res_1259_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__0_spec__0(v_00_u03b2_1255_, v_a_1256_, v_fallback_1257_, v_x_1258_);
lean_dec(v_x_1258_);
lean_dec(v_fallback_1257_);
lean_dec_ref(v_a_1256_);
return v_res_1259_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2(lean_object* v_00_u03b2_1260_, lean_object* v_a_1261_, lean_object* v_x_1262_){
_start:
{
uint8_t v___x_1263_; 
v___x_1263_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___redArg(v_a_1261_, v_x_1262_);
return v___x_1263_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1264_, lean_object* v_a_1265_, lean_object* v_x_1266_){
_start:
{
uint8_t v_res_1267_; lean_object* v_r_1268_; 
v_res_1267_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__2(v_00_u03b2_1264_, v_a_1265_, v_x_1266_);
lean_dec(v_x_1266_);
lean_dec_ref(v_a_1265_);
v_r_1268_ = lean_box(v_res_1267_);
return v_r_1268_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3(lean_object* v_00_u03b2_1269_, lean_object* v_data_1270_){
_start:
{
lean_object* v___x_1271_; 
v___x_1271_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3___redArg(v_data_1270_);
return v___x_1271_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4(lean_object* v_00_u03b2_1272_, lean_object* v_a_1273_, lean_object* v_b_1274_, lean_object* v_x_1275_){
_start:
{
lean_object* v___x_1276_; 
v___x_1276_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__4___redArg(v_a_1273_, v_b_1274_, v_x_1275_);
return v___x_1276_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1277_, lean_object* v_i_1278_, lean_object* v_source_1279_, lean_object* v_target_1280_){
_start:
{
lean_object* v___x_1281_; 
v___x_1281_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4___redArg(v_i_1278_, v_source_1279_, v_target_1280_);
return v___x_1281_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9(lean_object* v_00_u03b2_1282_, lean_object* v_x_1283_, lean_object* v_x_1284_){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts_spec__1_spec__3_spec__4_spec__9___redArg(v_x_1283_, v_x_1284_);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(lean_object* v_as_1286_, size_t v_sz_1287_, size_t v_i_1288_, lean_object* v_b_1289_){
_start:
{
uint8_t v___x_1291_; 
v___x_1291_ = lean_usize_dec_lt(v_i_1288_, v_sz_1287_);
if (v___x_1291_ == 0)
{
lean_object* v___x_1292_; 
v___x_1292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1292_, 0, v_b_1289_);
return v___x_1292_;
}
else
{
lean_object* v_a_1293_; lean_object* v___x_1294_; 
v_a_1293_ = lean_array_uget_borrowed(v_as_1286_, v_i_1288_);
v___x_1294_ = lean_compacted_region_read(v_a_1293_, v_b_1289_);
if (lean_ptr_tag(v___x_1294_) == 0)
{
lean_object* v_a_1295_; lean_object* v_snd_1296_; lean_object* v___x_1297_; size_t v___x_1298_; size_t v___x_1299_; 
v_a_1295_ = lean_ctor_get(v___x_1294_, 0);
lean_inc(v_a_1295_);
lean_dec_ref_known(v___x_1294_, 1);
v_snd_1296_ = lean_ctor_get(v_a_1295_, 1);
lean_inc(v_snd_1296_);
lean_dec(v_a_1295_);
v___x_1297_ = lean_array_push(v_b_1289_, v_snd_1296_);
v___x_1298_ = ((size_t)1ULL);
v___x_1299_ = lean_usize_add(v_i_1288_, v___x_1298_);
v_i_1288_ = v___x_1299_;
v_b_1289_ = v___x_1297_;
goto _start;
}
else
{
lean_object* v_a_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1308_; 
lean_dec_ref(v_b_1289_);
v_a_1301_ = lean_ctor_get(v___x_1294_, 0);
v_isSharedCheck_1308_ = !lean_is_exclusive(v___x_1294_);
if (v_isSharedCheck_1308_ == 0)
{
v___x_1303_ = v___x_1294_;
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_a_1301_);
lean_dec(v___x_1294_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1306_; 
if (v_isShared_1304_ == 0)
{
v___x_1306_ = v___x_1303_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_a_1301_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0___boxed(lean_object* v_as_1309_, lean_object* v_sz_1310_, lean_object* v_i_1311_, lean_object* v_b_1312_, lean_object* v___y_1313_){
_start:
{
size_t v_sz_boxed_1314_; size_t v_i_boxed_1315_; lean_object* v_res_1316_; 
v_sz_boxed_1314_ = lean_unbox_usize(v_sz_1310_);
lean_dec(v_sz_1310_);
v_i_boxed_1315_ = lean_unbox_usize(v_i_1311_);
lean_dec(v_i_1311_);
v_res_1316_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(v_as_1309_, v_sz_boxed_1314_, v_i_boxed_1315_, v_b_1312_);
lean_dec_ref(v_as_1309_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions(lean_object* v_arts_1319_){
_start:
{
lean_object* v_oleanRegions_1321_; lean_object* v___x_1322_; size_t v_sz_1323_; size_t v___x_1324_; lean_object* v___x_1325_; 
v_oleanRegions_1321_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0));
lean_inc_ref(v_arts_1319_);
v___x_1322_ = l_Lean_ModuleArtifacts_oleanParts(v_arts_1319_);
v_sz_1323_ = lean_array_size(v___x_1322_);
v___x_1324_ = ((size_t)0ULL);
v___x_1325_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(v___x_1322_, v_sz_1323_, v___x_1324_, v_oleanRegions_1321_);
lean_dec_ref(v___x_1322_);
if (lean_ptr_tag(v___x_1325_) == 0)
{
lean_object* v_a_1326_; lean_object* v___x_1327_; size_t v_sz_1328_; lean_object* v___x_1329_; 
v_a_1326_ = lean_ctor_get(v___x_1325_, 0);
lean_inc(v_a_1326_);
lean_dec_ref_known(v___x_1325_, 1);
v___x_1327_ = l_Lean_ModuleArtifacts_irParts(v_arts_1319_);
v_sz_1328_ = lean_array_size(v___x_1327_);
v___x_1329_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions_spec__0(v___x_1327_, v_sz_1328_, v___x_1324_, v_oleanRegions_1321_);
lean_dec_ref(v___x_1327_);
if (lean_ptr_tag(v___x_1329_) == 0)
{
lean_object* v_a_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1338_; 
v_a_1330_ = lean_ctor_get(v___x_1329_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1329_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1332_ = v___x_1329_;
v_isShared_1333_ = v_isSharedCheck_1338_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_a_1330_);
lean_dec(v___x_1329_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1338_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1334_; lean_object* v___x_1336_; 
v___x_1334_ = l_Array_append___redArg(v_a_1326_, v_a_1330_);
lean_dec(v_a_1330_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 0, v___x_1334_);
v___x_1336_ = v___x_1332_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v___x_1334_);
v___x_1336_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
return v___x_1336_;
}
}
}
else
{
lean_dec(v_a_1326_);
return v___x_1329_;
}
}
else
{
lean_dec_ref(v_arts_1319_);
return v___x_1325_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___boxed(lean_object* v_arts_1339_, lean_object* v_a_1340_){
_start:
{
lean_object* v_res_1341_; 
v_res_1341_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions(v_arts_1339_);
return v_res_1341_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(lean_object* v_e_1342_){
_start:
{
if (lean_ptr_tag(v_e_1342_) == 0)
{
lean_object* v_a_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1353_; 
v_a_1344_ = lean_ctor_get(v_e_1342_, 0);
v_isSharedCheck_1353_ = !lean_is_exclusive(v_e_1342_);
if (v_isSharedCheck_1353_ == 0)
{
v___x_1346_ = v_e_1342_;
v_isShared_1347_ = v_isSharedCheck_1353_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_a_1344_);
lean_dec(v_e_1342_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1353_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1351_; 
v___x_1348_ = lean_io_error_to_string(v_a_1344_);
v___x_1349_ = lean_mk_io_user_error(v___x_1348_);
if (v_isShared_1347_ == 0)
{
lean_ctor_set_tag(v___x_1346_, 1);
lean_ctor_set(v___x_1346_, 0, v___x_1349_);
v___x_1351_ = v___x_1346_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v___x_1349_);
v___x_1351_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
return v___x_1351_;
}
}
}
else
{
lean_object* v_a_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1361_; 
v_a_1354_ = lean_ctor_get(v_e_1342_, 0);
v_isSharedCheck_1361_ = !lean_is_exclusive(v_e_1342_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1356_ = v_e_1342_;
v_isShared_1357_ = v_isSharedCheck_1361_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_a_1354_);
lean_dec(v_e_1342_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1361_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v___x_1359_; 
if (v_isShared_1357_ == 0)
{
lean_ctor_set_tag(v___x_1356_, 0);
v___x_1359_ = v___x_1356_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v_a_1354_);
v___x_1359_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
return v___x_1359_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg___boxed(lean_object* v_e_1362_, lean_object* v_a_1363_){
_start:
{
lean_object* v_res_1364_; 
v_res_1364_ = l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(v_e_1362_);
return v_res_1364_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0(lean_object* v_00_u03b1_1365_, lean_object* v_e_1366_){
_start:
{
lean_object* v___x_1368_; 
v___x_1368_ = l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(v_e_1366_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___boxed(lean_object* v_00_u03b1_1369_, lean_object* v_e_1370_, lean_object* v_a_1371_){
_start:
{
lean_object* v_res_1372_; 
v_res_1372_ = l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0(v_00_u03b1_1369_, v_e_1370_);
return v_res_1372_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(lean_object* v_a_1373_, lean_object* v___y_1374_, lean_object* v_a_1375_){
_start:
{
lean_object* v_fst_1377_; lean_object* v_snd_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1406_; 
v_fst_1377_ = lean_ctor_get(v_a_1375_, 0);
v_snd_1378_ = lean_ctor_get(v_a_1375_, 1);
v_isSharedCheck_1406_ = !lean_is_exclusive(v_a_1375_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1380_ = v_a_1375_;
v_isShared_1381_ = v_isSharedCheck_1406_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_snd_1378_);
lean_inc(v_fst_1377_);
lean_dec(v_a_1375_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1406_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v___x_1382_; uint8_t v___x_1383_; 
v___x_1382_ = lean_array_get_size(v_a_1373_);
v___x_1383_ = lean_nat_dec_lt(v_snd_1378_, v___x_1382_);
if (v___x_1383_ == 0)
{
lean_object* v___x_1385_; 
if (v_isShared_1381_ == 0)
{
v___x_1385_ = v___x_1380_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v_fst_1377_);
lean_ctor_set(v_reuseFailAlloc_1387_, 1, v_snd_1378_);
v___x_1385_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
lean_object* v___x_1386_; 
v___x_1386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1386_, 0, v___x_1385_);
return v___x_1386_;
}
}
else
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v___x_1388_ = l_Lean_instInhabitedModuleArtifacts_default;
v___x_1389_ = lean_array_get_borrowed(v___x_1388_, v_a_1373_, v_snd_1378_);
lean_inc(v___x_1389_);
v___x_1390_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions(v___x_1389_);
if (lean_ptr_tag(v___x_1390_) == 0)
{
lean_object* v_a_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1395_; 
v_a_1391_ = lean_ctor_get(v___x_1390_, 0);
lean_inc(v_a_1391_);
lean_dec_ref_known(v___x_1390_, 1);
v___x_1392_ = l_Array_append___redArg(v_fst_1377_, v_a_1391_);
lean_dec(v_a_1391_);
v___x_1393_ = lean_nat_add(v_snd_1378_, v___y_1374_);
lean_dec(v_snd_1378_);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 1, v___x_1393_);
lean_ctor_set(v___x_1380_, 0, v___x_1392_);
v___x_1395_ = v___x_1380_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v___x_1392_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v___x_1393_);
v___x_1395_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
v_a_1375_ = v___x_1395_;
goto _start;
}
}
else
{
lean_object* v_a_1398_; lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1405_; 
lean_del_object(v___x_1380_);
lean_dec(v_snd_1378_);
lean_dec(v_fst_1377_);
v_a_1398_ = lean_ctor_get(v___x_1390_, 0);
v_isSharedCheck_1405_ = !lean_is_exclusive(v___x_1390_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1400_ = v___x_1390_;
v_isShared_1401_ = v_isSharedCheck_1405_;
goto v_resetjp_1399_;
}
else
{
lean_inc(v_a_1398_);
lean_dec(v___x_1390_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1405_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
lean_object* v___x_1403_; 
if (v_isShared_1401_ == 0)
{
v___x_1403_ = v___x_1400_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v_a_1398_);
v___x_1403_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
return v___x_1403_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg___boxed(lean_object* v_a_1407_, lean_object* v___y_1408_, lean_object* v_a_1409_, lean_object* v___y_1410_){
_start:
{
lean_object* v_res_1411_; 
v_res_1411_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(v_a_1407_, v___y_1408_, v_a_1409_);
lean_dec(v___y_1408_);
lean_dec_ref(v_a_1407_);
return v_res_1411_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0(lean_object* v_a_1412_, lean_object* v___y_1413_, lean_object* v___x_1414_){
_start:
{
lean_object* v___x_1416_; 
v___x_1416_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(v_a_1412_, v___y_1413_, v___x_1414_);
if (lean_ptr_tag(v___x_1416_) == 0)
{
lean_object* v_a_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1425_; 
v_a_1417_ = lean_ctor_get(v___x_1416_, 0);
v_isSharedCheck_1425_ = !lean_is_exclusive(v___x_1416_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1419_ = v___x_1416_;
v_isShared_1420_ = v_isSharedCheck_1425_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_a_1417_);
lean_dec(v___x_1416_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1425_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v_fst_1421_; lean_object* v___x_1423_; 
v_fst_1421_ = lean_ctor_get(v_a_1417_, 0);
lean_inc(v_fst_1421_);
lean_dec(v_a_1417_);
if (v_isShared_1420_ == 0)
{
lean_ctor_set_tag(v___x_1419_, 1);
lean_ctor_set(v___x_1419_, 0, v_fst_1421_);
v___x_1423_ = v___x_1419_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v_fst_1421_);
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
lean_object* v_a_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1433_; 
v_a_1426_ = lean_ctor_get(v___x_1416_, 0);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___x_1416_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1428_ = v___x_1416_;
v_isShared_1429_ = v_isSharedCheck_1433_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_a_1426_);
lean_dec(v___x_1416_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1433_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1431_; 
if (v_isShared_1429_ == 0)
{
lean_ctor_set_tag(v___x_1428_, 0);
v___x_1431_ = v___x_1428_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_a_1426_);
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
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0___boxed(lean_object* v_a_1434_, lean_object* v___y_1435_, lean_object* v___x_1436_, lean_object* v___y_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0(v_a_1434_, v___y_1435_, v___x_1436_);
lean_dec(v___y_1435_);
lean_dec_ref(v_a_1434_);
return v_res_1438_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(lean_object* v_upperBound_1439_, lean_object* v_a_1440_, lean_object* v___y_1441_, lean_object* v_a_1442_, lean_object* v_b_1443_){
_start:
{
uint8_t v___x_1445_; 
v___x_1445_ = lean_nat_dec_lt(v_a_1442_, v_upperBound_1439_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; 
lean_dec(v_a_1442_);
lean_dec(v___y_1441_);
lean_dec_ref(v_a_1440_);
v___x_1446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1446_, 0, v_b_1443_);
return v___x_1446_;
}
else
{
lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___f_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; 
v___x_1447_ = lean_unsigned_to_nat(0u);
v___x_1448_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_readModuleArtifactRegions___closed__0));
lean_inc(v_a_1442_);
v___x_1449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1449_, 0, v___x_1448_);
lean_ctor_set(v___x_1449_, 1, v_a_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v_a_1440_);
v___f_1450_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1450_, 0, v_a_1440_);
lean_closure_set(v___f_1450_, 1, v___y_1441_);
lean_closure_set(v___f_1450_, 2, v___x_1449_);
v___x_1451_ = lean_io_as_task(v___f_1450_, v___x_1447_);
v___x_1452_ = lean_array_push(v_b_1443_, v___x_1451_);
v___x_1453_ = lean_unsigned_to_nat(1u);
v___x_1454_ = lean_nat_add(v_a_1442_, v___x_1453_);
lean_dec(v_a_1442_);
v_a_1442_ = v___x_1454_;
v_b_1443_ = v___x_1452_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg___boxed(lean_object* v_upperBound_1456_, lean_object* v_a_1457_, lean_object* v___y_1458_, lean_object* v_a_1459_, lean_object* v_b_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_res_1462_; 
v_res_1462_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(v_upperBound_1456_, v_a_1457_, v___y_1458_, v_a_1459_, v_b_1460_);
lean_dec(v_upperBound_1456_);
return v_res_1462_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2(lean_object* v_as_1463_, size_t v_sz_1464_, size_t v_i_1465_, lean_object* v_b_1466_){
_start:
{
uint8_t v___x_1468_; 
v___x_1468_ = lean_usize_dec_lt(v_i_1465_, v_sz_1464_);
if (v___x_1468_ == 0)
{
lean_object* v___x_1469_; 
v___x_1469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1469_, 0, v_b_1466_);
return v___x_1469_;
}
else
{
lean_object* v_a_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; 
v_a_1470_ = lean_array_uget_borrowed(v_as_1463_, v_i_1465_);
lean_inc(v_a_1470_);
v___x_1471_ = lean_task_get_own(v_a_1470_);
v___x_1472_ = l_IO_ofExcept___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__0___redArg(v___x_1471_);
if (lean_ptr_tag(v___x_1472_) == 0)
{
lean_object* v_a_1473_; lean_object* v___x_1474_; size_t v___x_1475_; size_t v___x_1476_; 
v_a_1473_ = lean_ctor_get(v___x_1472_, 0);
lean_inc(v_a_1473_);
lean_dec_ref_known(v___x_1472_, 1);
v___x_1474_ = l_Array_append___redArg(v_b_1466_, v_a_1473_);
lean_dec(v_a_1473_);
v___x_1475_ = ((size_t)1ULL);
v___x_1476_ = lean_usize_add(v_i_1465_, v___x_1475_);
v_i_1465_ = v___x_1476_;
v_b_1466_ = v___x_1474_;
goto _start;
}
else
{
lean_dec_ref(v_b_1466_);
return v___x_1472_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2___boxed(lean_object* v_as_1478_, lean_object* v_sz_1479_, lean_object* v_i_1480_, lean_object* v_b_1481_, lean_object* v___y_1482_){
_start:
{
size_t v_sz_boxed_1483_; size_t v_i_boxed_1484_; lean_object* v_res_1485_; 
v_sz_boxed_1483_ = lean_unbox_usize(v_sz_1479_);
lean_dec(v_sz_1479_);
v_i_boxed_1484_ = lean_unbox_usize(v_i_1480_);
lean_dec(v_i_1480_);
v_res_1485_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2(v_as_1478_, v_sz_boxed_1483_, v_i_boxed_1484_, v_b_1481_);
lean_dec_ref(v_as_1478_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1(size_t v_sz_1486_, size_t v_i_1487_, lean_object* v_bs_1488_){
_start:
{
uint8_t v___x_1489_; 
v___x_1489_ = lean_usize_dec_lt(v_i_1487_, v_sz_1486_);
if (v___x_1489_ == 0)
{
lean_object* v___x_1490_; 
v___x_1490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1490_, 0, v_bs_1488_);
return v___x_1490_;
}
else
{
lean_object* v_v_1491_; lean_object* v___x_1492_; 
v_v_1491_ = lean_array_uget_borrowed(v_bs_1488_, v_i_1487_);
lean_inc(v_v_1491_);
v___x_1492_ = l_Lean_instFromJsonModuleArtifacts_fromJson(v_v_1491_);
if (lean_ptr_tag(v___x_1492_) == 0)
{
lean_object* v_a_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1500_; 
lean_dec_ref(v_bs_1488_);
v_a_1493_ = lean_ctor_get(v___x_1492_, 0);
v_isSharedCheck_1500_ = !lean_is_exclusive(v___x_1492_);
if (v_isSharedCheck_1500_ == 0)
{
v___x_1495_ = v___x_1492_;
v_isShared_1496_ = v_isSharedCheck_1500_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_a_1493_);
lean_dec(v___x_1492_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1500_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v___x_1498_; 
if (v_isShared_1496_ == 0)
{
v___x_1498_ = v___x_1495_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_a_1493_);
v___x_1498_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
return v___x_1498_;
}
}
}
else
{
lean_object* v_a_1501_; lean_object* v___x_1502_; lean_object* v_bs_x27_1503_; size_t v___x_1504_; size_t v___x_1505_; lean_object* v___x_1506_; 
v_a_1501_ = lean_ctor_get(v___x_1492_, 0);
lean_inc(v_a_1501_);
lean_dec_ref_known(v___x_1492_, 1);
v___x_1502_ = lean_unsigned_to_nat(0u);
v_bs_x27_1503_ = lean_array_uset(v_bs_1488_, v_i_1487_, v___x_1502_);
v___x_1504_ = ((size_t)1ULL);
v___x_1505_ = lean_usize_add(v_i_1487_, v___x_1504_);
v___x_1506_ = lean_array_uset(v_bs_x27_1503_, v_i_1487_, v_a_1501_);
v_i_1487_ = v___x_1505_;
v_bs_1488_ = v___x_1506_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1___boxed(lean_object* v_sz_1508_, lean_object* v_i_1509_, lean_object* v_bs_1510_){
_start:
{
size_t v_sz_boxed_1511_; size_t v_i_boxed_1512_; lean_object* v_res_1513_; 
v_sz_boxed_1511_ = lean_unbox_usize(v_sz_1508_);
lean_dec(v_sz_1508_);
v_i_boxed_1512_ = lean_unbox_usize(v_i_1509_);
lean_dec(v_i_1509_);
v_res_1513_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1(v_sz_boxed_1511_, v_i_boxed_1512_, v_bs_1510_);
return v_res_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1(lean_object* v_x_1516_){
_start:
{
if (lean_obj_tag(v_x_1516_) == 4)
{
lean_object* v_elems_1517_; size_t v_sz_1518_; size_t v___x_1519_; lean_object* v___x_1520_; 
v_elems_1517_ = lean_ctor_get(v_x_1516_, 0);
lean_inc_ref(v_elems_1517_);
lean_dec_ref_known(v_x_1516_, 1);
v_sz_1518_ = lean_array_size(v_elems_1517_);
v___x_1519_ = ((size_t)0ULL);
v___x_1520_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1_spec__1(v_sz_1518_, v___x_1519_, v_elems_1517_);
return v___x_1520_;
}
else
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; 
v___x_1521_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__0));
v___x_1522_ = lean_unsigned_to_nat(80u);
v___x_1523_ = l_Lean_Json_pretty(v_x_1516_, v___x_1522_);
v___x_1524_ = lean_string_append(v___x_1521_, v___x_1523_);
lean_dec_ref(v___x_1523_);
v___x_1525_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1___closed__1));
v___x_1526_ = lean_string_append(v___x_1524_, v___x_1525_);
v___x_1527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1526_);
return v___x_1527_;
}
}
}
static uint32_t _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3(void){
_start:
{
lean_object* v___x_1531_; uint32_t v___x_1532_; 
v___x_1531_ = lean_box(0);
v___x_1532_ = lean_internal_get_hardware_concurrency(v___x_1531_);
return v___x_1532_;
}
}
static lean_object* _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4(void){
_start:
{
uint32_t v___x_1533_; lean_object* v___x_1534_; 
v___x_1533_ = lean_uint32_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3, &l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__3);
v___x_1534_ = lean_uint32_to_nat(v___x_1533_);
return v___x_1534_;
}
}
static uint8_t _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6(void){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; uint8_t v___x_1538_; 
v___x_1536_ = lean_unsigned_to_nat(4u);
v___x_1537_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4, &l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4);
v___x_1538_ = lean_nat_dec_le(v___x_1537_, v___x_1536_);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(lean_object* v_fname_1539_){
_start:
{
lean_object* v___x_1541_; lean_object* v_depsFile_1542_; lean_object* v___x_1543_; 
v___x_1541_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__0));
lean_inc_ref(v_fname_1539_);
v_depsFile_1542_ = l_System_FilePath_addExtension(v_fname_1539_, v___x_1541_);
v___x_1543_ = l_IO_FS_readFile(v_depsFile_1542_);
if (lean_ptr_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1630_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1546_ = v___x_1543_;
v_isShared_1547_ = v_isSharedCheck_1630_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_a_1544_);
lean_dec(v___x_1543_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1630_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v_a_1549_; lean_object* v___x_1559_; 
v___x_1559_ = l_Lean_Json_parse(v_a_1544_);
if (lean_ptr_tag(v___x_1559_) == 0)
{
lean_object* v_a_1560_; 
lean_dec_ref(v_fname_1539_);
v_a_1560_ = lean_ctor_get(v___x_1559_, 0);
lean_inc(v_a_1560_);
lean_dec_ref_known(v___x_1559_, 1);
v_a_1549_ = v_a_1560_;
goto v___jp_1548_;
}
else
{
lean_object* v_a_1561_; lean_object* v___x_1562_; 
v_a_1561_ = lean_ctor_get(v___x_1559_, 0);
lean_inc(v_a_1561_);
lean_dec_ref_known(v___x_1559_, 1);
v___x_1562_ = l_Lean_Array_fromJson_x3f___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__1(v_a_1561_);
if (lean_ptr_tag(v___x_1562_) == 0)
{
lean_object* v_a_1563_; 
lean_dec_ref(v_fname_1539_);
v_a_1563_ = lean_ctor_get(v___x_1562_, 0);
lean_inc(v_a_1563_);
lean_dec_ref_known(v___x_1562_, 1);
v_a_1549_ = v_a_1563_;
goto v___jp_1548_;
}
else
{
lean_object* v_a_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___y_1568_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1619_; uint8_t v___x_1629_; 
lean_del_object(v___x_1546_);
lean_dec_ref(v_depsFile_1542_);
v_a_1564_ = lean_ctor_get(v___x_1562_, 0);
lean_inc(v_a_1564_);
lean_dec_ref_known(v___x_1562_, 1);
v___x_1565_ = lean_obj_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4, &l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__4);
v___x_1566_ = lean_unsigned_to_nat(4u);
v___x_1629_ = lean_uint8_once(&l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6, &l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6_once, _init_l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__6);
if (v___x_1629_ == 0)
{
v___y_1619_ = v___x_1566_;
goto v___jp_1618_;
}
else
{
v___y_1619_ = v___x_1565_;
goto v___jp_1618_;
}
v___jp_1567_:
{
lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; 
v___x_1569_ = lean_mk_empty_array_with_capacity(v___y_1568_);
v___x_1570_ = lean_unsigned_to_nat(0u);
lean_inc(v_a_1564_);
lean_inc(v___y_1568_);
v___x_1571_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(v___y_1568_, v_a_1564_, v___y_1568_, v___x_1570_, v___x_1569_);
lean_dec(v___y_1568_);
if (lean_ptr_tag(v___x_1571_) == 0)
{
lean_object* v_a_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; size_t v_sz_1576_; size_t v___x_1577_; lean_object* v___x_1578_; 
v_a_1572_ = lean_ctor_get(v___x_1571_, 0);
lean_inc(v_a_1572_);
lean_dec_ref_known(v___x_1571_, 1);
v___x_1573_ = lean_array_get_size(v_a_1564_);
lean_dec(v_a_1564_);
v___x_1574_ = lean_nat_mul(v___x_1573_, v___x_1566_);
v___x_1575_ = lean_mk_empty_array_with_capacity(v___x_1574_);
lean_dec(v___x_1574_);
v_sz_1576_ = lean_array_size(v_a_1572_);
v___x_1577_ = ((size_t)0ULL);
v___x_1578_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__2(v_a_1572_, v_sz_1576_, v___x_1577_, v___x_1575_);
lean_dec(v_a_1572_);
if (lean_ptr_tag(v___x_1578_) == 0)
{
lean_object* v_a_1579_; lean_object* v___x_1580_; 
v_a_1579_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_a_1579_);
lean_dec_ref_known(v___x_1578_, 1);
v___x_1580_ = lean_compacted_region_read(v_fname_1539_, v_a_1579_);
lean_dec(v_a_1579_);
lean_dec_ref(v_fname_1539_);
if (lean_ptr_tag(v___x_1580_) == 0)
{
lean_object* v_a_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1589_; 
v_a_1581_ = lean_ctor_get(v___x_1580_, 0);
v_isSharedCheck_1589_ = !lean_is_exclusive(v___x_1580_);
if (v_isSharedCheck_1589_ == 0)
{
v___x_1583_ = v___x_1580_;
v_isShared_1584_ = v_isSharedCheck_1589_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_a_1581_);
lean_dec(v___x_1580_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1589_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v_fst_1585_; lean_object* v___x_1587_; 
v_fst_1585_ = lean_ctor_get(v_a_1581_, 0);
lean_inc(v_fst_1585_);
lean_dec(v_a_1581_);
if (v_isShared_1584_ == 0)
{
lean_ctor_set(v___x_1583_, 0, v_fst_1585_);
v___x_1587_ = v___x_1583_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v_fst_1585_);
v___x_1587_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
return v___x_1587_;
}
}
}
else
{
lean_object* v_a_1590_; lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1597_; 
v_a_1590_ = lean_ctor_get(v___x_1580_, 0);
v_isSharedCheck_1597_ = !lean_is_exclusive(v___x_1580_);
if (v_isSharedCheck_1597_ == 0)
{
v___x_1592_ = v___x_1580_;
v_isShared_1593_ = v_isSharedCheck_1597_;
goto v_resetjp_1591_;
}
else
{
lean_inc(v_a_1590_);
lean_dec(v___x_1580_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1597_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
lean_object* v___x_1595_; 
if (v_isShared_1593_ == 0)
{
v___x_1595_ = v___x_1592_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_a_1590_);
v___x_1595_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
return v___x_1595_;
}
}
}
}
else
{
lean_object* v_a_1598_; lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1605_; 
lean_dec_ref(v_fname_1539_);
v_a_1598_ = lean_ctor_get(v___x_1578_, 0);
v_isSharedCheck_1605_ = !lean_is_exclusive(v___x_1578_);
if (v_isSharedCheck_1605_ == 0)
{
v___x_1600_ = v___x_1578_;
v_isShared_1601_ = v_isSharedCheck_1605_;
goto v_resetjp_1599_;
}
else
{
lean_inc(v_a_1598_);
lean_dec(v___x_1578_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1605_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v___x_1603_; 
if (v_isShared_1601_ == 0)
{
v___x_1603_ = v___x_1600_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v_a_1598_);
v___x_1603_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
return v___x_1603_;
}
}
}
}
else
{
lean_object* v_a_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1613_; 
lean_dec(v_a_1564_);
lean_dec_ref(v_fname_1539_);
v_a_1606_ = lean_ctor_get(v___x_1571_, 0);
v_isSharedCheck_1613_ = !lean_is_exclusive(v___x_1571_);
if (v_isSharedCheck_1613_ == 0)
{
v___x_1608_ = v___x_1571_;
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_a_1606_);
lean_dec(v___x_1571_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1611_; 
if (v_isShared_1609_ == 0)
{
v___x_1611_ = v___x_1608_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v_a_1606_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
return v___x_1611_;
}
}
}
}
v___jp_1614_:
{
uint8_t v___x_1617_; 
v___x_1617_ = lean_nat_dec_le(v___y_1615_, v___y_1616_);
if (v___x_1617_ == 0)
{
lean_dec(v___y_1616_);
v___y_1568_ = v___y_1615_;
goto v___jp_1567_;
}
else
{
lean_dec(v___y_1615_);
v___y_1568_ = v___y_1616_;
goto v___jp_1567_;
}
}
v___jp_1618_:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; 
v___x_1620_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__5));
v___x_1621_ = lean_io_getenv(v___x_1620_);
v___x_1622_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v___x_1621_))
{
lean_object* v_val_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
v_val_1623_ = lean_ctor_get(v___x_1621_, 0);
lean_inc(v_val_1623_);
lean_dec_ref_known(v___x_1621_, 1);
v___x_1624_ = lean_unsigned_to_nat(0u);
v___x_1625_ = lean_string_utf8_byte_size(v_val_1623_);
v___x_1626_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1626_, 0, v_val_1623_);
lean_ctor_set(v___x_1626_, 1, v___x_1624_);
lean_ctor_set(v___x_1626_, 2, v___x_1625_);
v___x_1627_ = lean_string_slice_to_nat(v___x_1626_);
if (!lean_is_scalar(v___x_1627_))
{
lean_object* v_val_1628_; 
lean_dec(v___y_1619_);
v_val_1628_ = lean_ctor_get(v___x_1627_, 0);
lean_inc(v_val_1628_);
lean_dec_ref_known(v___x_1627_, 1);
v___y_1615_ = v___x_1622_;
v___y_1616_ = v_val_1628_;
goto v___jp_1614_;
}
else
{
v___y_1615_ = v___x_1622_;
v___y_1616_ = v___y_1619_;
goto v___jp_1614_;
}
}
else
{
v___y_1615_ = v___x_1622_;
v___y_1616_ = v___y_1619_;
goto v___jp_1614_;
}
}
}
}
v___jp_1548_:
{
lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1557_; 
v___x_1550_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__1));
v___x_1551_ = lean_string_append(v___x_1550_, v_depsFile_1542_);
lean_dec_ref(v_depsFile_1542_);
v___x_1552_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__2));
v___x_1553_ = lean_string_append(v___x_1551_, v___x_1552_);
v___x_1554_ = lean_string_append(v___x_1553_, v_a_1549_);
lean_dec_ref(v_a_1549_);
v___x_1555_ = lean_mk_io_user_error(v___x_1554_);
if (v_isShared_1547_ == 0)
{
lean_ctor_set_tag(v___x_1546_, 1);
lean_ctor_set(v___x_1546_, 0, v___x_1555_);
v___x_1557_ = v___x_1546_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(1, 1, 0);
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
else
{
lean_object* v_a_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1638_; 
lean_dec_ref(v_depsFile_1542_);
lean_dec_ref(v_fname_1539_);
v_a_1631_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1638_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1633_ = v___x_1543_;
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_a_1631_);
lean_dec(v___x_1543_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_a_1631_);
v___x_1636_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
return v___x_1636_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___boxed(lean_object* v_fname_1639_, lean_object* v_a_1640_){
_start:
{
lean_object* v_res_1641_; 
v_res_1641_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(v_fname_1639_);
return v_res_1641_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3(lean_object* v_a_1642_, lean_object* v___y_1643_, lean_object* v_inst_1644_, lean_object* v_a_1645_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___redArg(v_a_1642_, v___y_1643_, v_a_1645_);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3___boxed(lean_object* v_a_1648_, lean_object* v___y_1649_, lean_object* v_inst_1650_, lean_object* v_a_1651_, lean_object* v___y_1652_){
_start:
{
lean_object* v_res_1653_; 
v_res_1653_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__3(v_a_1648_, v___y_1649_, v_inst_1650_, v_a_1651_);
lean_dec(v___y_1649_);
lean_dec_ref(v_a_1648_);
return v_res_1653_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4(lean_object* v_upperBound_1654_, lean_object* v_a_1655_, lean_object* v___y_1656_, lean_object* v_inst_1657_, lean_object* v_R_1658_, lean_object* v_a_1659_, lean_object* v_b_1660_, lean_object* v_c_1661_){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___redArg(v_upperBound_1654_, v_a_1655_, v___y_1656_, v_a_1659_, v_b_1660_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4___boxed(lean_object* v_upperBound_1664_, lean_object* v_a_1665_, lean_object* v___y_1666_, lean_object* v_inst_1667_, lean_object* v_R_1668_, lean_object* v_a_1669_, lean_object* v_b_1670_, lean_object* v_c_1671_, lean_object* v___y_1672_){
_start:
{
lean_object* v_res_1673_; 
v_res_1673_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot_spec__4(v_upperBound_1664_, v_a_1665_, v___y_1666_, v_inst_1667_, v_R_1668_, v_a_1669_, v_b_1670_, v_c_1671_);
lean_dec(v_upperBound_1664_);
return v_res_1673_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0(lean_object* v_as_1674_, size_t v_sz_1675_, size_t v_i_1676_, lean_object* v_b_1677_){
_start:
{
uint8_t v___x_1679_; 
v___x_1679_ = lean_usize_dec_lt(v_i_1676_, v_sz_1675_);
if (v___x_1679_ == 0)
{
return v_b_1677_;
}
else
{
lean_object* v_a_1680_; lean_object* v_cancelTk_x3f_1681_; lean_object* v___x_1682_; 
v_a_1680_ = lean_array_uget_borrowed(v_as_1674_, v_i_1676_);
v_cancelTk_x3f_1681_ = lean_ctor_get(v_a_1680_, 2);
v___x_1682_ = lean_box(0);
if (lean_obj_tag(v_cancelTk_x3f_1681_) == 1)
{
lean_object* v_val_1689_; lean_object* v___x_1690_; 
v_val_1689_ = lean_ctor_get(v_cancelTk_x3f_1681_, 0);
v___x_1690_ = l_IO_CancelToken_set(v_val_1689_);
goto v___jp_1683_;
}
else
{
goto v___jp_1683_;
}
v___jp_1683_:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; size_t v___x_1686_; size_t v___x_1687_; 
lean_inc(v_a_1680_);
v___x_1684_ = l_Lean_Language_SnapshotTask_get___redArg(v_a_1680_);
v___x_1685_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(v___x_1684_);
lean_dec(v___x_1684_);
v___x_1686_ = ((size_t)1ULL);
v___x_1687_ = lean_usize_add(v_i_1676_, v___x_1686_);
v_i_1676_ = v___x_1687_;
v_b_1677_ = v___x_1682_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(lean_object* v_s_1691_){
_start:
{
lean_object* v_children_1693_; lean_object* v___x_1694_; size_t v_sz_1695_; size_t v___x_1696_; lean_object* v___x_1697_; 
v_children_1693_ = lean_ctor_get(v_s_1691_, 1);
v___x_1694_ = lean_box(0);
v_sz_1695_ = lean_array_size(v_children_1693_);
v___x_1696_ = ((size_t)0ULL);
v___x_1697_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0(v_children_1693_, v_sz_1695_, v___x_1696_, v___x_1694_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave___boxed(lean_object* v_s_1698_, lean_object* v_a_1699_){
_start:
{
lean_object* v_res_1700_; 
v_res_1700_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(v_s_1698_);
lean_dec_ref(v_s_1698_);
return v_res_1700_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0___boxed(lean_object* v_as_1701_, lean_object* v_sz_1702_, lean_object* v_i_1703_, lean_object* v_b_1704_, lean_object* v___y_1705_){
_start:
{
size_t v_sz_boxed_1706_; size_t v_i_boxed_1707_; lean_object* v_res_1708_; 
v_sz_boxed_1706_ = lean_unbox_usize(v_sz_1702_);
lean_dec(v_sz_1702_);
v_i_boxed_1707_ = lean_unbox_usize(v_i_1703_);
lean_dec(v_i_1703_);
v_res_1708_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave_spec__0(v_as_1701_, v_sz_boxed_1706_, v_i_boxed_1707_, v_b_1704_);
lean_dec_ref(v_as_1701_);
return v_res_1708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_setMainModule(lean_object* v_snap_1709_, lean_object* v_m_1710_){
_start:
{
lean_object* v_result_x3f_1711_; 
v_result_x3f_1711_ = lean_ctor_get(v_snap_1709_, 4);
lean_inc(v_result_x3f_1711_);
if (lean_obj_tag(v_result_x3f_1711_) == 1)
{
lean_object* v_val_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1812_; 
v_val_1712_ = lean_ctor_get(v_result_x3f_1711_, 0);
v_isSharedCheck_1812_ = !lean_is_exclusive(v_result_x3f_1711_);
if (v_isSharedCheck_1812_ == 0)
{
v___x_1714_ = v_result_x3f_1711_;
v_isShared_1715_ = v_isSharedCheck_1812_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_val_1712_);
lean_dec(v_result_x3f_1711_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1812_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v_toSnapshot_1716_; lean_object* v_metaSnap_1717_; lean_object* v_ictx_1718_; lean_object* v_stx_1719_; lean_object* v_parserState_1720_; lean_object* v_processedSnap_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1811_; 
v_toSnapshot_1716_ = lean_ctor_get(v_snap_1709_, 0);
v_metaSnap_1717_ = lean_ctor_get(v_snap_1709_, 1);
v_ictx_1718_ = lean_ctor_get(v_snap_1709_, 2);
v_stx_1719_ = lean_ctor_get(v_snap_1709_, 3);
v_parserState_1720_ = lean_ctor_get(v_val_1712_, 0);
v_processedSnap_1721_ = lean_ctor_get(v_val_1712_, 1);
v_isSharedCheck_1811_ = !lean_is_exclusive(v_val_1712_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1723_ = v_val_1712_;
v_isShared_1724_ = v_isSharedCheck_1811_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_processedSnap_1721_);
lean_inc(v_parserState_1720_);
lean_dec(v_val_1712_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1811_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v_processed_1725_; lean_object* v_result_x3f_1726_; 
v_processed_1725_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_1721_);
v_result_x3f_1726_ = lean_ctor_get(v_processed_1725_, 2);
lean_inc(v_result_x3f_1726_);
if (lean_obj_tag(v_result_x3f_1726_) == 1)
{
lean_object* v_val_1727_; lean_object* v___x_1729_; uint8_t v_isShared_1730_; uint8_t v_isSharedCheck_1810_; 
v_val_1727_ = lean_ctor_get(v_result_x3f_1726_, 0);
v_isSharedCheck_1810_ = !lean_is_exclusive(v_result_x3f_1726_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1729_ = v_result_x3f_1726_;
v_isShared_1730_ = v_isSharedCheck_1810_;
goto v_resetjp_1728_;
}
else
{
lean_inc(v_val_1727_);
lean_dec(v_result_x3f_1726_);
v___x_1729_ = lean_box(0);
v_isShared_1730_ = v_isSharedCheck_1810_;
goto v_resetjp_1728_;
}
v_resetjp_1728_:
{
lean_object* v_cmdState_1731_; lean_object* v_toSnapshot_1732_; lean_object* v_metaSnap_1733_; lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1808_; 
v_cmdState_1731_ = lean_ctor_get(v_val_1727_, 0);
lean_inc_ref(v_cmdState_1731_);
v_toSnapshot_1732_ = lean_ctor_get(v_processed_1725_, 0);
v_metaSnap_1733_ = lean_ctor_get(v_processed_1725_, 1);
v_isSharedCheck_1808_ = !lean_is_exclusive(v_processed_1725_);
if (v_isSharedCheck_1808_ == 0)
{
lean_object* v_unused_1809_; 
v_unused_1809_ = lean_ctor_get(v_processed_1725_, 2);
lean_dec(v_unused_1809_);
v___x_1735_ = v_processed_1725_;
v_isShared_1736_ = v_isSharedCheck_1808_;
goto v_resetjp_1734_;
}
else
{
lean_inc(v_metaSnap_1733_);
lean_inc(v_toSnapshot_1732_);
lean_dec(v_processed_1725_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1808_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v_firstCmdSnap_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_1806_; 
v_firstCmdSnap_1737_ = lean_ctor_get(v_val_1727_, 1);
v_isSharedCheck_1806_ = !lean_is_exclusive(v_val_1727_);
if (v_isSharedCheck_1806_ == 0)
{
lean_object* v_unused_1807_; 
v_unused_1807_ = lean_ctor_get(v_val_1727_, 0);
lean_dec(v_unused_1807_);
v___x_1739_ = v_val_1727_;
v_isShared_1740_ = v_isSharedCheck_1806_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_firstCmdSnap_1737_);
lean_dec(v_val_1727_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_1806_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v_env_1741_; lean_object* v_messages_1742_; lean_object* v_scopes_1743_; lean_object* v_usedQuotCtxts_1744_; lean_object* v_nextMacroScope_1745_; lean_object* v_maxRecDepth_1746_; lean_object* v_ngen_1747_; lean_object* v_auxDeclNGen_1748_; lean_object* v_infoState_1749_; lean_object* v_traceState_1750_; lean_object* v_snapshotTasks_1751_; lean_object* v_prevLinterStates_1752_; lean_object* v_codeQualityEntryTasks_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1805_; 
v_env_1741_ = lean_ctor_get(v_cmdState_1731_, 0);
v_messages_1742_ = lean_ctor_get(v_cmdState_1731_, 1);
v_scopes_1743_ = lean_ctor_get(v_cmdState_1731_, 2);
v_usedQuotCtxts_1744_ = lean_ctor_get(v_cmdState_1731_, 3);
v_nextMacroScope_1745_ = lean_ctor_get(v_cmdState_1731_, 4);
v_maxRecDepth_1746_ = lean_ctor_get(v_cmdState_1731_, 5);
v_ngen_1747_ = lean_ctor_get(v_cmdState_1731_, 6);
v_auxDeclNGen_1748_ = lean_ctor_get(v_cmdState_1731_, 7);
v_infoState_1749_ = lean_ctor_get(v_cmdState_1731_, 8);
v_traceState_1750_ = lean_ctor_get(v_cmdState_1731_, 9);
v_snapshotTasks_1751_ = lean_ctor_get(v_cmdState_1731_, 10);
v_prevLinterStates_1752_ = lean_ctor_get(v_cmdState_1731_, 11);
v_codeQualityEntryTasks_1753_ = lean_ctor_get(v_cmdState_1731_, 12);
v_isSharedCheck_1805_ = !lean_is_exclusive(v_cmdState_1731_);
if (v_isSharedCheck_1805_ == 0)
{
v___x_1755_ = v_cmdState_1731_;
v_isShared_1756_ = v_isSharedCheck_1805_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1753_);
lean_inc(v_prevLinterStates_1752_);
lean_inc(v_snapshotTasks_1751_);
lean_inc(v_traceState_1750_);
lean_inc(v_infoState_1749_);
lean_inc(v_auxDeclNGen_1748_);
lean_inc(v_ngen_1747_);
lean_inc(v_maxRecDepth_1746_);
lean_inc(v_nextMacroScope_1745_);
lean_inc(v_usedQuotCtxts_1744_);
lean_inc(v_scopes_1743_);
lean_inc(v_messages_1742_);
lean_inc(v_env_1741_);
lean_dec(v_cmdState_1731_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1805_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1757_; lean_object* v_mainModule_1758_; uint8_t v___x_1759_; 
v___x_1757_ = l_Lean_Environment_header(v_env_1741_);
v_mainModule_1758_ = lean_ctor_get(v___x_1757_, 0);
lean_inc(v_mainModule_1758_);
lean_dec_ref(v___x_1757_);
v___x_1759_ = lean_name_eq(v_mainModule_1758_, v_m_1710_);
lean_dec(v_mainModule_1758_);
if (v___x_1759_ == 0)
{
lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1799_; 
lean_inc(v_stx_1719_);
lean_inc_ref(v_ictx_1718_);
lean_inc_ref(v_metaSnap_1717_);
lean_inc_ref(v_toSnapshot_1716_);
v_isSharedCheck_1799_ = !lean_is_exclusive(v_snap_1709_);
if (v_isSharedCheck_1799_ == 0)
{
lean_object* v_unused_1800_; lean_object* v_unused_1801_; lean_object* v_unused_1802_; lean_object* v_unused_1803_; lean_object* v_unused_1804_; 
v_unused_1800_ = lean_ctor_get(v_snap_1709_, 4);
lean_dec(v_unused_1800_);
v_unused_1801_ = lean_ctor_get(v_snap_1709_, 3);
lean_dec(v_unused_1801_);
v_unused_1802_ = lean_ctor_get(v_snap_1709_, 2);
lean_dec(v_unused_1802_);
v_unused_1803_ = lean_ctor_get(v_snap_1709_, 1);
lean_dec(v_unused_1803_);
v_unused_1804_ = lean_ctor_get(v_snap_1709_, 0);
lean_dec(v_unused_1804_);
v___x_1761_ = v_snap_1709_;
v_isShared_1762_ = v_isSharedCheck_1799_;
goto v_resetjp_1760_;
}
else
{
lean_dec(v_snap_1709_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1799_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v_idx_1763_; lean_object* v_parentIdxs_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1797_; 
v_idx_1763_ = lean_ctor_get(v_auxDeclNGen_1748_, 1);
v_parentIdxs_1764_ = lean_ctor_get(v_auxDeclNGen_1748_, 2);
v_isSharedCheck_1797_ = !lean_is_exclusive(v_auxDeclNGen_1748_);
if (v_isSharedCheck_1797_ == 0)
{
lean_object* v_unused_1798_; 
v_unused_1798_ = lean_ctor_get(v_auxDeclNGen_1748_, 0);
lean_dec(v_unused_1798_);
v___x_1766_ = v_auxDeclNGen_1748_;
v_isShared_1767_ = v_isSharedCheck_1797_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_parentIdxs_1764_);
lean_inc(v_idx_1763_);
lean_dec(v_auxDeclNGen_1748_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1797_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v_newEnv_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1772_; 
v_newEnv_1768_ = l_Lean_Environment_setMainModule(v_env_1741_, v_m_1710_);
v___x_1769_ = lean_box(0);
v___x_1770_ = l_Lean_mkPrivateName(v_newEnv_1768_, v___x_1769_);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 0, v___x_1770_);
v___x_1772_ = v___x_1766_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1796_; 
v_reuseFailAlloc_1796_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1796_, 0, v___x_1770_);
lean_ctor_set(v_reuseFailAlloc_1796_, 1, v_idx_1763_);
lean_ctor_set(v_reuseFailAlloc_1796_, 2, v_parentIdxs_1764_);
v___x_1772_ = v_reuseFailAlloc_1796_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
lean_object* v_newCmdState_1774_; 
if (v_isShared_1756_ == 0)
{
lean_ctor_set(v___x_1755_, 7, v___x_1772_);
lean_ctor_set(v___x_1755_, 0, v_newEnv_1768_);
v_newCmdState_1774_ = v___x_1755_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v_newEnv_1768_);
lean_ctor_set(v_reuseFailAlloc_1795_, 1, v_messages_1742_);
lean_ctor_set(v_reuseFailAlloc_1795_, 2, v_scopes_1743_);
lean_ctor_set(v_reuseFailAlloc_1795_, 3, v_usedQuotCtxts_1744_);
lean_ctor_set(v_reuseFailAlloc_1795_, 4, v_nextMacroScope_1745_);
lean_ctor_set(v_reuseFailAlloc_1795_, 5, v_maxRecDepth_1746_);
lean_ctor_set(v_reuseFailAlloc_1795_, 6, v_ngen_1747_);
lean_ctor_set(v_reuseFailAlloc_1795_, 7, v___x_1772_);
lean_ctor_set(v_reuseFailAlloc_1795_, 8, v_infoState_1749_);
lean_ctor_set(v_reuseFailAlloc_1795_, 9, v_traceState_1750_);
lean_ctor_set(v_reuseFailAlloc_1795_, 10, v_snapshotTasks_1751_);
lean_ctor_set(v_reuseFailAlloc_1795_, 11, v_prevLinterStates_1752_);
lean_ctor_set(v_reuseFailAlloc_1795_, 12, v_codeQualityEntryTasks_1753_);
v_newCmdState_1774_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
lean_object* v___x_1776_; 
if (v_isShared_1740_ == 0)
{
lean_ctor_set(v___x_1739_, 0, v_newCmdState_1774_);
v___x_1776_ = v___x_1739_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v_newCmdState_1774_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v_firstCmdSnap_1737_);
v___x_1776_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
lean_object* v___x_1778_; 
if (v_isShared_1730_ == 0)
{
lean_ctor_set(v___x_1729_, 0, v___x_1776_);
v___x_1778_ = v___x_1729_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v___x_1776_);
v___x_1778_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
lean_object* v_newProcessed_1780_; 
if (v_isShared_1736_ == 0)
{
lean_ctor_set(v___x_1735_, 2, v___x_1778_);
v_newProcessed_1780_ = v___x_1735_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_toSnapshot_1732_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v_metaSnap_1733_);
lean_ctor_set(v_reuseFailAlloc_1792_, 2, v___x_1778_);
v_newProcessed_1780_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1784_; 
v___x_1781_ = lean_box(0);
v___x_1782_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_1781_, v_newProcessed_1780_);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 1, v___x_1782_);
v___x_1784_ = v___x_1723_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v_parserState_1720_);
lean_ctor_set(v_reuseFailAlloc_1791_, 1, v___x_1782_);
v___x_1784_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
lean_object* v___x_1786_; 
if (v_isShared_1715_ == 0)
{
lean_ctor_set(v___x_1714_, 0, v___x_1784_);
v___x_1786_ = v___x_1714_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1790_; 
v_reuseFailAlloc_1790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1790_, 0, v___x_1784_);
v___x_1786_ = v_reuseFailAlloc_1790_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
lean_object* v___x_1788_; 
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 4, v___x_1786_);
v___x_1788_ = v___x_1761_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v_toSnapshot_1716_);
lean_ctor_set(v_reuseFailAlloc_1789_, 1, v_metaSnap_1717_);
lean_ctor_set(v_reuseFailAlloc_1789_, 2, v_ictx_1718_);
lean_ctor_set(v_reuseFailAlloc_1789_, 3, v_stx_1719_);
lean_ctor_set(v_reuseFailAlloc_1789_, 4, v___x_1786_);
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
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_1755_);
lean_dec_ref(v_codeQualityEntryTasks_1753_);
lean_dec(v_prevLinterStates_1752_);
lean_dec_ref(v_snapshotTasks_1751_);
lean_dec_ref(v_traceState_1750_);
lean_dec_ref(v_infoState_1749_);
lean_dec_ref(v_auxDeclNGen_1748_);
lean_dec_ref(v_ngen_1747_);
lean_dec(v_maxRecDepth_1746_);
lean_dec(v_nextMacroScope_1745_);
lean_dec(v_usedQuotCtxts_1744_);
lean_dec(v_scopes_1743_);
lean_dec_ref(v_messages_1742_);
lean_dec_ref(v_env_1741_);
lean_del_object(v___x_1739_);
lean_dec_ref(v_firstCmdSnap_1737_);
lean_del_object(v___x_1735_);
lean_dec_ref(v_metaSnap_1733_);
lean_dec_ref(v_toSnapshot_1732_);
lean_del_object(v___x_1729_);
lean_del_object(v___x_1723_);
lean_dec_ref(v_parserState_1720_);
lean_del_object(v___x_1714_);
lean_dec(v_m_1710_);
return v_snap_1709_;
}
}
}
}
}
}
else
{
lean_dec(v_result_x3f_1726_);
lean_dec(v_processed_1725_);
lean_del_object(v___x_1723_);
lean_dec_ref(v_parserState_1720_);
lean_del_object(v___x_1714_);
lean_dec(v_m_1710_);
return v_snap_1709_;
}
}
}
}
else
{
lean_dec(v_result_x3f_1711_);
lean_dec(v_m_1710_);
return v_snap_1709_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax(lean_object* v_snap_1813_, lean_object* v_inputCtx_1814_){
_start:
{
lean_object* v_result_x3f_1816_; 
v_result_x3f_1816_ = lean_ctor_get(v_snap_1813_, 4);
lean_inc(v_result_x3f_1816_);
if (lean_obj_tag(v_result_x3f_1816_) == 1)
{
lean_object* v_val_1817_; lean_object* v_toSnapshot_1818_; lean_object* v_metaSnap_1819_; lean_object* v_ictx_1820_; lean_object* v_stx_1821_; lean_object* v_processedSnap_1822_; lean_object* v_processed_1823_; lean_object* v_result_x3f_1824_; 
v_val_1817_ = lean_ctor_get(v_result_x3f_1816_, 0);
v_toSnapshot_1818_ = lean_ctor_get(v_snap_1813_, 0);
v_metaSnap_1819_ = lean_ctor_get(v_snap_1813_, 1);
v_ictx_1820_ = lean_ctor_get(v_snap_1813_, 2);
v_stx_1821_ = lean_ctor_get(v_snap_1813_, 3);
v_processedSnap_1822_ = lean_ctor_get(v_val_1817_, 1);
lean_inc_ref(v_processedSnap_1822_);
v_processed_1823_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_1822_);
v_result_x3f_1824_ = lean_ctor_get(v_processed_1823_, 2);
lean_inc(v_result_x3f_1824_);
if (!lean_is_scalar(v_result_x3f_1824_))
{
lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1892_; 
v_isSharedCheck_1892_ = !lean_is_exclusive(v_result_x3f_1824_);
if (v_isSharedCheck_1892_ == 0)
{
lean_object* v_unused_1893_; 
v_unused_1893_ = lean_ctor_get(v_result_x3f_1824_, 0);
lean_dec(v_unused_1893_);
v___x_1834_ = v_result_x3f_1824_;
v_isShared_1835_ = v_isSharedCheck_1892_;
goto v_resetjp_1833_;
}
else
{
lean_dec(v_result_x3f_1824_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1892_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v_toSnapshot_1836_; lean_object* v_diagnostics_1837_; lean_object* v_msgLog_1838_; lean_object* v___x_1839_; uint8_t v___x_1840_; 
v_toSnapshot_1836_ = lean_ctor_get(v_processed_1823_, 0);
lean_inc_ref(v_toSnapshot_1836_);
lean_dec(v_processed_1823_);
v_diagnostics_1837_ = lean_ctor_get(v_toSnapshot_1836_, 1);
lean_inc_ref(v_diagnostics_1837_);
lean_dec_ref(v_toSnapshot_1836_);
v_msgLog_1838_ = lean_ctor_get(v_diagnostics_1837_, 0);
lean_inc_ref(v_msgLog_1838_);
lean_dec_ref(v_diagnostics_1837_);
v___x_1839_ = l_Lean_MessageLog_reportedPlusUnreported(v_msgLog_1838_);
v___x_1840_ = l_Lean_PersistentArray_isEmpty___redArg(v___x_1839_);
lean_dec_ref(v___x_1839_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1842_; 
lean_dec_ref_known(v_result_x3f_1816_, 1);
lean_dec_ref(v_inputCtx_1814_);
if (v_isShared_1835_ == 0)
{
lean_ctor_set_tag(v___x_1834_, 0);
lean_ctor_set(v___x_1834_, 0, v_snap_1813_);
v___x_1842_ = v___x_1834_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v_snap_1813_);
v___x_1842_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
return v___x_1842_;
}
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
lean_del_object(v___x_1834_);
v___x_1844_ = lean_unsigned_to_nat(0u);
v___x_1845_ = l_Lean_Parser_parseHeader(v_inputCtx_1814_, v___x_1844_);
if (lean_ptr_tag(v___x_1845_) == 0)
{
lean_object* v_a_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1883_; 
v_a_1846_ = lean_ctor_get(v___x_1845_, 0);
v_isSharedCheck_1883_ = !lean_is_exclusive(v___x_1845_);
if (v_isSharedCheck_1883_ == 0)
{
v___x_1848_ = v___x_1845_;
v_isShared_1849_ = v_isSharedCheck_1883_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_a_1846_);
lean_dec(v___x_1845_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1883_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v_snd_1850_; lean_object* v_fst_1851_; lean_object* v_snd_1852_; uint8_t v___x_1853_; 
v_snd_1850_ = lean_ctor_get(v_a_1846_, 1);
lean_inc(v_snd_1850_);
v_fst_1851_ = lean_ctor_get(v_a_1846_, 0);
lean_inc(v_fst_1851_);
lean_dec(v_a_1846_);
v_snd_1852_ = lean_ctor_get(v_snd_1850_, 1);
lean_inc(v_snd_1852_);
lean_dec(v_snd_1850_);
v___x_1853_ = l_Lean_MessageLog_hasErrors(v_snd_1852_);
lean_dec(v_snd_1852_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; lean_object* v___x_1855_; uint8_t v___x_1856_; 
v___x_1854_ = l_Lean_Syntax_unsetTrailing(v_fst_1851_);
lean_inc(v_stx_1821_);
v___x_1855_ = l_Lean_Syntax_unsetTrailing(v_stx_1821_);
lean_inc(v___x_1854_);
v___x_1856_ = l_Lean_Syntax_eqWithInfo(v___x_1854_, v___x_1855_);
if (v___x_1856_ == 0)
{
uint8_t v___x_1857_; 
v___x_1857_ = l_Lean_Syntax_structEq(v___x_1854_, v_stx_1821_);
if (v___x_1857_ == 0)
{
lean_object* v___x_1859_; 
lean_dec(v___x_1854_);
lean_dec_ref_known(v_result_x3f_1816_, 1);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 0, v_snap_1813_);
v___x_1859_ = v___x_1848_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v_snap_1813_);
v___x_1859_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
return v___x_1859_;
}
}
else
{
lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1871_; 
lean_inc_ref(v_ictx_1820_);
lean_inc_ref(v_metaSnap_1819_);
lean_inc_ref(v_toSnapshot_1818_);
v_isSharedCheck_1871_ = !lean_is_exclusive(v_snap_1813_);
if (v_isSharedCheck_1871_ == 0)
{
lean_object* v_unused_1872_; lean_object* v_unused_1873_; lean_object* v_unused_1874_; lean_object* v_unused_1875_; lean_object* v_unused_1876_; 
v_unused_1872_ = lean_ctor_get(v_snap_1813_, 4);
lean_dec(v_unused_1872_);
v_unused_1873_ = lean_ctor_get(v_snap_1813_, 3);
lean_dec(v_unused_1873_);
v_unused_1874_ = lean_ctor_get(v_snap_1813_, 2);
lean_dec(v_unused_1874_);
v_unused_1875_ = lean_ctor_get(v_snap_1813_, 1);
lean_dec(v_unused_1875_);
v_unused_1876_ = lean_ctor_get(v_snap_1813_, 0);
lean_dec(v_unused_1876_);
v___x_1862_ = v_snap_1813_;
v_isShared_1863_ = v_isSharedCheck_1871_;
goto v_resetjp_1861_;
}
else
{
lean_dec(v_snap_1813_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1871_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v___x_1865_; 
if (v_isShared_1863_ == 0)
{
lean_ctor_set(v___x_1862_, 3, v___x_1854_);
v___x_1865_ = v___x_1862_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v_toSnapshot_1818_);
lean_ctor_set(v_reuseFailAlloc_1870_, 1, v_metaSnap_1819_);
lean_ctor_set(v_reuseFailAlloc_1870_, 2, v_ictx_1820_);
lean_ctor_set(v_reuseFailAlloc_1870_, 3, v___x_1854_);
lean_ctor_set(v_reuseFailAlloc_1870_, 4, v_result_x3f_1816_);
v___x_1865_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
lean_object* v___x_1866_; lean_object* v___x_1868_; 
v___x_1866_ = l_Lean_Language_Lean_truncateToHeader(v___x_1865_);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 0, v___x_1866_);
v___x_1868_ = v___x_1848_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1869_; 
v_reuseFailAlloc_1869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1869_, 0, v___x_1866_);
v___x_1868_ = v_reuseFailAlloc_1869_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
return v___x_1868_;
}
}
}
}
}
else
{
lean_object* v___x_1878_; 
lean_dec(v___x_1854_);
lean_dec_ref_known(v_result_x3f_1816_, 1);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 0, v_snap_1813_);
v___x_1878_ = v___x_1848_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v_snap_1813_);
v___x_1878_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
return v___x_1878_;
}
}
}
else
{
lean_object* v___x_1881_; 
lean_dec(v_fst_1851_);
lean_dec_ref_known(v_result_x3f_1816_, 1);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 0, v_snap_1813_);
v___x_1881_ = v___x_1848_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v_snap_1813_);
v___x_1881_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
return v___x_1881_;
}
}
}
}
else
{
lean_object* v_a_1884_; lean_object* v___x_1886_; uint8_t v_isShared_1887_; uint8_t v_isSharedCheck_1891_; 
lean_dec_ref_known(v_result_x3f_1816_, 1);
lean_dec_ref(v_snap_1813_);
v_a_1884_ = lean_ctor_get(v___x_1845_, 0);
v_isSharedCheck_1891_ = !lean_is_exclusive(v___x_1845_);
if (v_isSharedCheck_1891_ == 0)
{
v___x_1886_ = v___x_1845_;
v_isShared_1887_ = v_isSharedCheck_1891_;
goto v_resetjp_1885_;
}
else
{
lean_inc(v_a_1884_);
lean_dec(v___x_1845_);
v___x_1886_ = lean_box(0);
v_isShared_1887_ = v_isSharedCheck_1891_;
goto v_resetjp_1885_;
}
v_resetjp_1885_:
{
lean_object* v___x_1889_; 
if (v_isShared_1887_ == 0)
{
v___x_1889_ = v___x_1886_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1890_; 
v_reuseFailAlloc_1890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1890_, 0, v_a_1884_);
v___x_1889_ = v_reuseFailAlloc_1890_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
return v___x_1889_;
}
}
}
}
}
}
else
{
lean_object* v___x_1826_; uint8_t v_isShared_1827_; uint8_t v_isSharedCheck_1831_; 
lean_dec(v_processed_1823_);
lean_dec_ref(v_inputCtx_1814_);
v_isSharedCheck_1831_ = !lean_is_exclusive(v_result_x3f_1816_);
if (v_isSharedCheck_1831_ == 0)
{
lean_object* v_unused_1832_; 
v_unused_1832_ = lean_ctor_get(v_result_x3f_1816_, 0);
lean_dec(v_unused_1832_);
v___x_1826_ = v_result_x3f_1816_;
v_isShared_1827_ = v_isSharedCheck_1831_;
goto v_resetjp_1825_;
}
else
{
lean_dec(v_result_x3f_1816_);
v___x_1826_ = lean_box(0);
v_isShared_1827_ = v_isSharedCheck_1831_;
goto v_resetjp_1825_;
}
v_resetjp_1825_:
{
lean_object* v___x_1829_; 
if (v_isShared_1827_ == 0)
{
lean_ctor_set_tag(v___x_1826_, 0);
lean_ctor_set(v___x_1826_, 0, v_snap_1813_);
v___x_1829_ = v___x_1826_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v_snap_1813_);
v___x_1829_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
return v___x_1829_;
}
}
}
}
else
{
lean_object* v___x_1894_; 
lean_dec(v_result_x3f_1816_);
lean_dec_ref(v_inputCtx_1814_);
v___x_1894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1894_, 0, v_snap_1813_);
return v___x_1894_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax___boxed(lean_object* v_snap_1895_, lean_object* v_inputCtx_1896_, lean_object* v_a_1897_){
_start:
{
lean_object* v_res_1898_; 
v_res_1898_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax(v_snap_1895_, v_inputCtx_1896_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3(lean_object* v_incrFile_1899_){
_start:
{
lean_object* v___x_1901_; 
v___x_1901_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(v_incrFile_1899_);
return v___x_1901_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3___boxed(lean_object* v_incrFile_1902_, lean_object* v_a_1903_){
_start:
{
lean_object* v_res_1904_; 
v_res_1904_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__3(v_incrFile_1902_);
return v_res_1904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6(lean_object* v_opts_1905_, lean_object* v_incr_1906_, lean_object* v_res_1907_){
_start:
{
lean_object* v_cmdState_1909_; lean_object* v_env_1910_; lean_object* v_initModIdxs_1911_; lean_object* v___x_1912_; 
v_cmdState_1909_ = lean_ctor_get(v_res_1907_, 0);
v_env_1910_ = lean_ctor_get(v_cmdState_1909_, 0);
v_initModIdxs_1911_ = lean_ctor_get(v_incr_1906_, 1);
v___x_1912_ = l_Lean_runInitAttrsForModules(v_env_1910_, v_initModIdxs_1911_, v_opts_1905_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6___boxed(lean_object* v_opts_1913_, lean_object* v_incr_1914_, lean_object* v_res_1915_, lean_object* v_a_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__6(v_opts_1913_, v_incr_1914_, v_res_1915_);
lean_dec_ref(v_res_1915_);
lean_dec_ref(v_incr_1914_);
lean_dec_ref(v_opts_1913_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9(){
_start:
{
lean_object* v___x_1919_; 
v___x_1919_ = lean_enable_initializer_execution();
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9___boxed(lean_object* v_a_1920_){
_start:
{
lean_object* v_res_1921_; 
v_res_1921_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__9();
return v_res_1921_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12(lean_object* v_env_1925_, lean_object* v_incrFile_1926_, lean_object* v_toSave_1927_){
_start:
{
lean_object* v___x_1929_; lean_object* v_regions_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; uint8_t v___x_1933_; lean_object* v___x_1934_; 
v___x_1929_ = l_Lean_Environment_header(v_env_1925_);
v_regions_1930_ = lean_ctor_get(v___x_1929_, 2);
lean_inc_ref(v_regions_1930_);
lean_dec_ref(v___x_1929_);
v___x_1931_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1));
v___x_1932_ = lean_box(0);
v___x_1933_ = 1;
v___x_1934_ = lean_compacted_region_save(v_incrFile_1926_, v___x_1931_, v_toSave_1927_, v_regions_1930_, v___x_1932_, v___x_1933_);
lean_dec_ref(v_regions_1930_);
return v___x_1934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___boxed(lean_object* v_env_1935_, lean_object* v_incrFile_1936_, lean_object* v_toSave_1937_, lean_object* v_a_1938_){
_start:
{
lean_object* v_res_1939_; 
v_res_1939_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12(v_env_1935_, v_incrFile_1936_, v_toSave_1937_);
lean_dec_ref(v_toSave_1937_);
lean_dec_ref(v_incrFile_1936_);
lean_dec_ref(v_env_1935_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4(lean_object* v_opts_1940_, lean_object* v_opt_1941_){
_start:
{
lean_object* v_name_1942_; lean_object* v_map_1943_; lean_object* v___x_1944_; 
v_name_1942_ = lean_ctor_get(v_opt_1941_, 0);
v_map_1943_ = lean_ctor_get(v_opts_1940_, 0);
v___x_1944_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1943_, v_name_1942_);
if (!lean_is_scalar(v___x_1944_))
{
lean_object* v_val_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1955_; 
v_val_1946_ = lean_ctor_get(v___x_1944_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1944_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1948_ = v___x_1944_;
v_isShared_1949_ = v_isSharedCheck_1955_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_val_1946_);
lean_dec(v___x_1944_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1955_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
if (lean_obj_tag(v_val_1946_) == 0)
{
lean_object* v_v_1950_; lean_object* v___x_1952_; 
v_v_1950_ = lean_ctor_get(v_val_1946_, 0);
lean_inc_ref(v_v_1950_);
lean_dec_ref_known(v_val_1946_, 1);
if (v_isShared_1949_ == 0)
{
lean_ctor_set(v___x_1948_, 0, v_v_1950_);
v___x_1952_ = v___x_1948_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_v_1950_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
else
{
lean_object* v___x_1954_; 
lean_del_object(v___x_1948_);
lean_dec(v_val_1946_);
v___x_1954_ = lean_box(0);
return v___x_1954_;
}
}
}
else
{
lean_object* v___x_1945_; 
v___x_1945_ = lean_box(0);
return v___x_1945_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4___boxed(lean_object* v_opts_1956_, lean_object* v_opt_1957_){
_start:
{
lean_object* v_res_1958_; 
v_res_1958_ = l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4(v_opts_1956_, v_opt_1957_);
lean_dec_ref(v_opt_1957_);
lean_dec_ref(v_opts_1956_);
return v_res_1958_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6(lean_object* v_opts_1959_, lean_object* v_opt_1960_){
_start:
{
lean_object* v_name_1961_; lean_object* v_defValue_1962_; lean_object* v_map_1963_; lean_object* v___x_1964_; 
v_name_1961_ = lean_ctor_get(v_opt_1960_, 0);
v_defValue_1962_ = lean_ctor_get(v_opt_1960_, 1);
v_map_1963_ = lean_ctor_get(v_opts_1959_, 0);
v___x_1964_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1963_, v_name_1961_);
if (!lean_is_scalar(v___x_1964_))
{
lean_object* v_val_1966_; 
v_val_1966_ = lean_ctor_get(v___x_1964_, 0);
lean_inc(v_val_1966_);
lean_dec_ref_known(v___x_1964_, 1);
if (lean_obj_tag(v_val_1966_) == 1)
{
uint8_t v_v_1967_; 
v_v_1967_ = lean_ctor_get_uint8(v_val_1966_, 0);
lean_dec_ref_known(v_val_1966_, 0);
return v_v_1967_;
}
else
{
uint8_t v___x_1968_; 
lean_dec(v_val_1966_);
v___x_1968_ = lean_unbox(v_defValue_1962_);
return v___x_1968_;
}
}
else
{
uint8_t v___x_1965_; 
v___x_1965_ = lean_unbox(v_defValue_1962_);
return v___x_1965_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6___boxed(lean_object* v_opts_1969_, lean_object* v_opt_1970_){
_start:
{
uint8_t v_res_1971_; lean_object* v_r_1972_; 
v_res_1971_ = l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6(v_opts_1969_, v_opt_1970_);
lean_dec_ref(v_opt_1970_);
lean_dec_ref(v_opts_1969_);
v_r_1972_ = lean_box(v_res_1971_);
return v_r_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__0(lean_object* v_x1_1973_, lean_object* v_x2_1974_){
_start:
{
lean_object* v_elabSnap_1975_; lean_object* v_resultSnap_1976_; lean_object* v___x_1977_; lean_object* v_codeQualityEntryTasks_1978_; lean_object* v___x_1979_; 
v_elabSnap_1975_ = lean_ctor_get(v_x2_1974_, 3);
lean_inc_ref(v_elabSnap_1975_);
lean_dec_ref(v_x2_1974_);
v_resultSnap_1976_ = lean_ctor_get(v_elabSnap_1975_, 2);
lean_inc_ref(v_resultSnap_1976_);
lean_dec_ref(v_elabSnap_1975_);
v___x_1977_ = l_Lean_Language_SnapshotTask_get___redArg(v_resultSnap_1976_);
v_codeQualityEntryTasks_1978_ = lean_ctor_get(v___x_1977_, 2);
lean_inc_ref(v_codeQualityEntryTasks_1978_);
lean_dec(v___x_1977_);
v___x_1979_ = l_Array_append___redArg(v_x1_1973_, v_codeQualityEntryTasks_1978_);
lean_dec_ref(v_codeQualityEntryTasks_1978_);
return v___x_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__1(lean_object* v_x_1980_, lean_object* v_x_1981_, lean_object* v_hOpt_1982_){
_start:
{
lean_inc_ref(v_hOpt_1982_);
return v_hOpt_1982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__1___boxed(lean_object* v_x_1983_, lean_object* v_x_1984_, lean_object* v_hOpt_1985_){
_start:
{
lean_object* v_res_1986_; 
v_res_1986_ = l_Lean_Elab_runFrontend___lam__1(v_x_1983_, v_x_1984_, v_hOpt_1985_);
lean_dec_ref(v_hOpt_1985_);
lean_dec_ref(v_x_1984_);
lean_dec(v_x_1983_);
return v_res_1986_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11(size_t v_sz_1987_, size_t v_i_1988_, lean_object* v_bs_1989_){
_start:
{
uint8_t v___x_1990_; 
v___x_1990_ = lean_usize_dec_lt(v_i_1988_, v_sz_1987_);
if (v___x_1990_ == 0)
{
return v_bs_1989_;
}
else
{
lean_object* v_v_1991_; lean_object* v___x_1992_; lean_object* v_bs_x27_1993_; lean_object* v___x_1994_; size_t v___x_1995_; size_t v___x_1996_; lean_object* v___x_1997_; 
v_v_1991_ = lean_array_uget(v_bs_1989_, v_i_1988_);
v___x_1992_ = lean_unsigned_to_nat(0u);
v_bs_x27_1993_ = lean_array_uset(v_bs_1989_, v_i_1988_, v___x_1992_);
v___x_1994_ = l_Lean_instToJsonModuleArtifacts_toJson(v_v_1991_);
v___x_1995_ = ((size_t)1ULL);
v___x_1996_ = lean_usize_add(v_i_1988_, v___x_1995_);
v___x_1997_ = lean_array_uset(v_bs_x27_1993_, v_i_1988_, v___x_1994_);
v_i_1988_ = v___x_1996_;
v_bs_1989_ = v___x_1997_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11___boxed(lean_object* v_sz_1999_, lean_object* v_i_2000_, lean_object* v_bs_2001_){
_start:
{
size_t v_sz_boxed_2002_; size_t v_i_boxed_2003_; lean_object* v_res_2004_; 
v_sz_boxed_2002_ = lean_unbox_usize(v_sz_1999_);
lean_dec(v_sz_1999_);
v_i_boxed_2003_ = lean_unbox_usize(v_i_2000_);
lean_dec(v_i_2000_);
v_res_2004_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11(v_sz_boxed_2002_, v_i_boxed_2003_, v_bs_2001_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8(lean_object* v_a_2005_){
_start:
{
size_t v_sz_2006_; size_t v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; 
v_sz_2006_ = lean_array_size(v_a_2005_);
v___x_2007_ = ((size_t)0ULL);
v___x_2008_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8_spec__11(v_sz_2006_, v___x_2007_, v_a_2005_);
v___x_2009_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2009_, 0, v___x_2008_);
return v___x_2009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__2(lean_object* v_a_2010_, uint8_t v___x_2011_, lean_object* v_incrFile_2012_, lean_object* v_snapToSave_2013_){
_start:
{
lean_object* v___x_2015_; lean_object* v_regions_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
v___x_2015_ = l_Lean_Environment_header(v_a_2010_);
v_regions_2016_ = lean_ctor_get(v___x_2015_, 2);
lean_inc_ref(v_regions_2016_);
lean_dec_ref(v___x_2015_);
v___x_2017_ = l_Lean_getRegularInitAttrModIdxs(v_a_2010_);
v___x_2018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2018_, 0, v_snapToSave_2013_);
lean_ctor_set(v___x_2018_, 1, v___x_2017_);
v___x_2019_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_runFrontend_unsafe__12___closed__1));
v___x_2020_ = lean_box(0);
v___x_2021_ = lean_compacted_region_save(v_incrFile_2012_, v___x_2019_, v___x_2018_, v_regions_2016_, v___x_2020_, v___x_2011_);
lean_dec_ref_known(v___x_2018_, 2);
if (lean_ptr_tag(v___x_2021_) == 0)
{
lean_object* v_a_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; 
v_a_2022_ = lean_ctor_get(v___x_2021_, 0);
lean_inc(v_a_2022_);
lean_dec_ref_known(v___x_2021_, 1);
v___x_2023_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_regionsToModuleArtifacts(v_regions_2016_);
lean_dec_ref(v_regions_2016_);
v___x_2024_ = ((lean_object*)(l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot___closed__0));
v___x_2025_ = l_System_FilePath_addExtension(v_incrFile_2012_, v___x_2024_);
v___x_2026_ = l_Lean_Array_toJson___at___00Lean_Elab_runFrontend_spec__8(v___x_2023_);
v___x_2027_ = l_Lean_Json_compress(v___x_2026_);
v___x_2028_ = l_IO_FS_writeFile(v___x_2025_, v___x_2027_);
lean_dec_ref(v___x_2027_);
lean_dec_ref(v___x_2025_);
if (lean_ptr_tag(v___x_2028_) == 0)
{
lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2036_; 
v_isSharedCheck_2036_ = !lean_is_exclusive(v___x_2028_);
if (v_isSharedCheck_2036_ == 0)
{
lean_object* v_unused_2037_; 
v_unused_2037_ = lean_ctor_get(v___x_2028_, 0);
lean_dec(v_unused_2037_);
v___x_2030_ = v___x_2028_;
v_isShared_2031_ = v_isSharedCheck_2036_;
goto v_resetjp_2029_;
}
else
{
lean_dec(v___x_2028_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2036_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v___x_2032_; lean_object* v___x_2034_; 
v___x_2032_ = lean_runtime_forget(v_a_2022_);
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 0, v___x_2032_);
v___x_2034_ = v___x_2030_;
goto v_reusejp_2033_;
}
else
{
lean_object* v_reuseFailAlloc_2035_; 
v_reuseFailAlloc_2035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2035_, 0, v___x_2032_);
v___x_2034_ = v_reuseFailAlloc_2035_;
goto v_reusejp_2033_;
}
v_reusejp_2033_:
{
return v___x_2034_;
}
}
}
else
{
lean_dec(v_a_2022_);
return v___x_2028_;
}
}
else
{
lean_object* v_a_2038_; lean_object* v___x_2040_; uint8_t v_isShared_2041_; uint8_t v_isSharedCheck_2045_; 
lean_dec_ref(v_regions_2016_);
lean_dec_ref(v_incrFile_2012_);
v_a_2038_ = lean_ctor_get(v___x_2021_, 0);
v_isSharedCheck_2045_ = !lean_is_exclusive(v___x_2021_);
if (v_isSharedCheck_2045_ == 0)
{
v___x_2040_ = v___x_2021_;
v_isShared_2041_ = v_isSharedCheck_2045_;
goto v_resetjp_2039_;
}
else
{
lean_inc(v_a_2038_);
lean_dec(v___x_2021_);
v___x_2040_ = lean_box(0);
v_isShared_2041_ = v_isSharedCheck_2045_;
goto v_resetjp_2039_;
}
v_resetjp_2039_:
{
lean_object* v___x_2043_; 
if (v_isShared_2041_ == 0)
{
v___x_2043_ = v___x_2040_;
goto v_reusejp_2042_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v_a_2038_);
v___x_2043_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2042_;
}
v_reusejp_2042_:
{
return v___x_2043_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__2___boxed(lean_object* v_a_2046_, lean_object* v___x_2047_, lean_object* v_incrFile_2048_, lean_object* v_snapToSave_2049_, lean_object* v___y_2050_){
_start:
{
uint8_t v___x_6346__boxed_2051_; lean_object* v_res_2052_; 
v___x_6346__boxed_2051_ = lean_unbox(v___x_2047_);
v_res_2052_ = l_Lean_Elab_runFrontend___lam__2(v_a_2046_, v___x_6346__boxed_2051_, v_incrFile_2048_, v_snapToSave_2049_);
lean_dec_ref(v_a_2046_);
return v_res_2052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__3(lean_object* v_fileMap_2053_, lean_object* v_a_2054_, lean_object* v___x_2055_, lean_object* v_opts_2056_, lean_object* v_val_2057_, uint8_t v___x_2058_, uint8_t v_a_2059_){
_start:
{
lean_object* v___x_2061_; lean_object* v___x_2062_; uint8_t v___x_2063_; 
v___x_2061_ = l_Lean_Linter_recordLints(v_fileMap_2053_, v_a_2054_, v___x_2055_);
v___x_2062_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_2063_ = l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6(v_opts_2056_, v___x_2062_);
if (v___x_2063_ == 0)
{
lean_object* v___x_2064_; 
v___x_2064_ = l_Lean_writeModule(v___x_2061_, v_val_2057_, v___x_2058_);
return v___x_2064_;
}
else
{
lean_object* v___x_2065_; 
v___x_2065_ = l_Lean_writeModule(v___x_2061_, v_val_2057_, v_a_2059_);
return v___x_2065_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__3___boxed(lean_object* v_fileMap_2066_, lean_object* v_a_2067_, lean_object* v___x_2068_, lean_object* v_opts_2069_, lean_object* v_val_2070_, lean_object* v___x_2071_, lean_object* v_a_2072_, lean_object* v___y_2073_){
_start:
{
uint8_t v___x_6420__boxed_2074_; uint8_t v_a_6421__boxed_2075_; lean_object* v_res_2076_; 
v___x_6420__boxed_2074_ = lean_unbox(v___x_2071_);
v_a_6421__boxed_2075_ = lean_unbox(v_a_2072_);
v_res_2076_ = l_Lean_Elab_runFrontend___lam__3(v_fileMap_2066_, v_a_2067_, v___x_2068_, v_opts_2069_, v_val_2070_, v___x_6420__boxed_2074_, v_a_6421__boxed_2075_);
lean_dec_ref(v_opts_2069_);
lean_dec_ref(v___x_2068_);
lean_dec_ref(v_fileMap_2066_);
return v_res_2076_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1(lean_object* v_as_2077_, size_t v_i_2078_, size_t v_stop_2079_, lean_object* v_b_2080_){
_start:
{
uint8_t v___x_2082_; 
v___x_2082_ = lean_usize_dec_eq(v_i_2078_, v_stop_2079_);
if (v___x_2082_ == 0)
{
lean_object* v___x_2083_; lean_object* v___x_2084_; 
v___x_2083_ = lean_array_uget_borrowed(v_as_2077_, v_i_2078_);
lean_inc(v___x_2083_);
v___x_2084_ = lean_load_dynlib(v___x_2083_);
if (lean_ptr_tag(v___x_2084_) == 0)
{
lean_object* v_a_2085_; size_t v___x_2086_; size_t v___x_2087_; 
v_a_2085_ = lean_ctor_get(v___x_2084_, 0);
lean_inc(v_a_2085_);
lean_dec_ref_known(v___x_2084_, 1);
v___x_2086_ = ((size_t)1ULL);
v___x_2087_ = lean_usize_add(v_i_2078_, v___x_2086_);
v_i_2078_ = v___x_2087_;
v_b_2080_ = v_a_2085_;
goto _start;
}
else
{
return v___x_2084_;
}
}
else
{
lean_object* v___x_2089_; 
v___x_2089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2089_, 0, v_b_2080_);
return v___x_2089_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1___boxed(lean_object* v_as_2090_, lean_object* v_i_2091_, lean_object* v_stop_2092_, lean_object* v_b_2093_, lean_object* v___y_2094_){
_start:
{
size_t v_i_boxed_2095_; size_t v_stop_boxed_2096_; lean_object* v_res_2097_; 
v_i_boxed_2095_ = lean_unbox_usize(v_i_2091_);
lean_dec(v_i_2091_);
v_stop_boxed_2096_ = lean_unbox_usize(v_stop_2092_);
lean_dec(v_stop_2092_);
v_res_2097_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1(v_as_2090_, v_i_boxed_2095_, v_stop_boxed_2096_, v_b_2093_);
lean_dec_ref(v_as_2090_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__4(lean_object* v_setup_x3f_2098_, lean_object* v___f_2099_, lean_object* v___x_2100_, lean_object* v_plugins_2101_, uint32_t v_trustLevel_2102_, uint8_t v___x_2103_, lean_object* v_mainModuleName_2104_, lean_object* v_stx_2105_, lean_object* v___y_2106_){
_start:
{
lean_object* v___y_2109_; lean_object* v___y_2110_; lean_object* v___y_2111_; uint8_t v___y_2112_; lean_object* v___y_2113_; lean_object* v___y_2114_; lean_object* v___y_2115_; 
if (lean_obj_tag(v_setup_x3f_2098_) == 1)
{
lean_object* v_val_2122_; lean_object* v_name_2123_; lean_object* v_package_x3f_2124_; uint8_t v_isModule_2125_; lean_object* v_imports_x3f_2126_; lean_object* v_importArts_2127_; lean_object* v_dynlibs_2128_; lean_object* v_plugins_2129_; lean_object* v_options_2130_; lean_object* v___x_2136_; lean_object* v___x_2137_; uint8_t v___x_2138_; 
lean_dec(v_mainModuleName_2104_);
v_val_2122_ = lean_ctor_get(v_setup_x3f_2098_, 0);
lean_inc(v_val_2122_);
lean_dec_ref_known(v_setup_x3f_2098_, 1);
v_name_2123_ = lean_ctor_get(v_val_2122_, 0);
lean_inc(v_name_2123_);
v_package_x3f_2124_ = lean_ctor_get(v_val_2122_, 1);
lean_inc(v_package_x3f_2124_);
v_isModule_2125_ = lean_ctor_get_uint8(v_val_2122_, sizeof(void*)*7);
v_imports_x3f_2126_ = lean_ctor_get(v_val_2122_, 2);
lean_inc(v_imports_x3f_2126_);
v_importArts_2127_ = lean_ctor_get(v_val_2122_, 3);
lean_inc(v_importArts_2127_);
v_dynlibs_2128_ = lean_ctor_get(v_val_2122_, 4);
lean_inc_ref(v_dynlibs_2128_);
v_plugins_2129_ = lean_ctor_get(v_val_2122_, 5);
lean_inc_ref(v_plugins_2129_);
v_options_2130_ = lean_ctor_get(v_val_2122_, 6);
lean_inc(v_options_2130_);
lean_dec(v_val_2122_);
v___x_2136_ = lean_unsigned_to_nat(0u);
v___x_2137_ = lean_array_get_size(v_dynlibs_2128_);
v___x_2138_ = lean_nat_dec_lt(v___x_2136_, v___x_2137_);
if (v___x_2138_ == 0)
{
lean_dec_ref(v_dynlibs_2128_);
goto v___jp_2131_;
}
else
{
lean_object* v___x_2139_; size_t v___x_2140_; size_t v___x_2141_; lean_object* v___x_2142_; 
v___x_2139_ = lean_box(0);
v___x_2140_ = ((size_t)0ULL);
v___x_2141_ = lean_usize_of_nat(v___x_2137_);
v___x_2142_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__1(v_dynlibs_2128_, v___x_2140_, v___x_2141_, v___x_2139_);
lean_dec_ref(v_dynlibs_2128_);
if (lean_ptr_tag(v___x_2142_) == 0)
{
lean_dec_ref_known(v___x_2142_, 1);
goto v___jp_2131_;
}
else
{
lean_object* v_a_2143_; lean_object* v___x_2145_; uint8_t v_isShared_2146_; uint8_t v_isSharedCheck_2150_; 
lean_dec(v_options_2130_);
lean_dec_ref(v_plugins_2129_);
lean_dec(v_importArts_2127_);
lean_dec(v_imports_x3f_2126_);
lean_dec(v_package_x3f_2124_);
lean_dec(v_name_2123_);
lean_dec(v_stx_2105_);
lean_dec_ref(v_plugins_2101_);
lean_dec_ref(v___x_2100_);
lean_dec_ref(v___f_2099_);
v_a_2143_ = lean_ctor_get(v___x_2142_, 0);
v_isSharedCheck_2150_ = !lean_is_exclusive(v___x_2142_);
if (v_isSharedCheck_2150_ == 0)
{
v___x_2145_ = v___x_2142_;
v_isShared_2146_ = v_isSharedCheck_2150_;
goto v_resetjp_2144_;
}
else
{
lean_inc(v_a_2143_);
lean_dec(v___x_2142_);
v___x_2145_ = lean_box(0);
v_isShared_2146_ = v_isSharedCheck_2150_;
goto v_resetjp_2144_;
}
v_resetjp_2144_:
{
lean_object* v___x_2148_; 
if (v_isShared_2146_ == 0)
{
v___x_2148_ = v___x_2145_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v_a_2143_);
v___x_2148_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
return v___x_2148_;
}
}
}
}
v___jp_2131_:
{
uint8_t v___x_2132_; uint8_t v___x_2133_; 
v___x_2132_ = l_Lean_Elab_HeaderSyntax_isModule(v_stx_2105_);
v___x_2133_ = lean_strict_or(v_isModule_2125_, v___x_2132_);
if (!lean_is_scalar(v_imports_x3f_2126_))
{
lean_object* v_val_2135_; 
lean_dec(v_stx_2105_);
v_val_2135_ = lean_ctor_get(v_imports_x3f_2126_, 0);
lean_inc(v_val_2135_);
lean_dec_ref_known(v_imports_x3f_2126_, 1);
v___y_2109_ = v_importArts_2127_;
v___y_2110_ = v_options_2130_;
v___y_2111_ = v_plugins_2129_;
v___y_2112_ = v___x_2133_;
v___y_2113_ = v_package_x3f_2124_;
v___y_2114_ = v_name_2123_;
v___y_2115_ = v_val_2135_;
goto v___jp_2108_;
}
else
{
lean_object* v___x_2134_; 
v___x_2134_ = l_Lean_Elab_HeaderSyntax_imports(v_stx_2105_, v___x_2103_);
v___y_2109_ = v_importArts_2127_;
v___y_2110_ = v_options_2130_;
v___y_2111_ = v_plugins_2129_;
v___y_2112_ = v___x_2133_;
v___y_2113_ = v_package_x3f_2124_;
v___y_2114_ = v_name_2123_;
v___y_2115_ = v___x_2134_;
goto v___jp_2108_;
}
}
}
else
{
lean_object* v___x_2151_; uint8_t v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; 
lean_dec_ref(v___f_2099_);
lean_dec(v_setup_x3f_2098_);
v___x_2151_ = lean_box(0);
v___x_2152_ = l_Lean_Elab_HeaderSyntax_isModule(v_stx_2105_);
v___x_2153_ = l_Lean_Elab_HeaderSyntax_imports(v_stx_2105_, v___x_2103_);
v___x_2154_ = lean_box(1);
v___x_2155_ = lean_alloc_ctor(0, 6, 5);
lean_ctor_set(v___x_2155_, 0, v_mainModuleName_2104_);
lean_ctor_set(v___x_2155_, 1, v___x_2151_);
lean_ctor_set(v___x_2155_, 2, v___x_2153_);
lean_ctor_set(v___x_2155_, 3, v___x_2100_);
lean_ctor_set(v___x_2155_, 4, v___x_2154_);
lean_ctor_set(v___x_2155_, 5, v_plugins_2101_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*6 + 4, v___x_2152_);
lean_ctor_set_uint32(v___x_2155_, sizeof(void*)*6, v_trustLevel_2102_);
v___x_2156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
v___x_2157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
return v___x_2157_;
}
v___jp_2108_:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2116_ = l_Lean_LeanOptions_toOptions(v___y_2110_);
v___x_2117_ = l_Lean_Options_mergeBy(v___f_2099_, v___x_2100_, v___x_2116_);
v___x_2118_ = l_Array_append___redArg(v_plugins_2101_, v___y_2111_);
lean_dec_ref(v___y_2111_);
v___x_2119_ = lean_alloc_ctor(0, 6, 5);
lean_ctor_set(v___x_2119_, 0, v___y_2114_);
lean_ctor_set(v___x_2119_, 1, v___y_2113_);
lean_ctor_set(v___x_2119_, 2, v___y_2115_);
lean_ctor_set(v___x_2119_, 3, v___x_2117_);
lean_ctor_set(v___x_2119_, 4, v___y_2109_);
lean_ctor_set(v___x_2119_, 5, v___x_2118_);
lean_ctor_set_uint8(v___x_2119_, sizeof(void*)*6 + 4, v___y_2112_);
lean_ctor_set_uint32(v___x_2119_, sizeof(void*)*6, v_trustLevel_2102_);
v___x_2120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2119_);
v___x_2121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2120_);
return v___x_2121_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__4___boxed(lean_object* v_setup_x3f_2158_, lean_object* v___f_2159_, lean_object* v___x_2160_, lean_object* v_plugins_2161_, lean_object* v_trustLevel_2162_, lean_object* v___x_2163_, lean_object* v_mainModuleName_2164_, lean_object* v_stx_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_){
_start:
{
uint32_t v_trustLevel_boxed_2168_; uint8_t v___x_6467__boxed_2169_; lean_object* v_res_2170_; 
v_trustLevel_boxed_2168_ = lean_unbox_uint32(v_trustLevel_2162_);
lean_dec(v_trustLevel_2162_);
v___x_6467__boxed_2169_ = lean_unbox(v___x_2163_);
v_res_2170_ = l_Lean_Elab_runFrontend___lam__4(v_setup_x3f_2158_, v___f_2159_, v___x_2160_, v_plugins_2161_, v_trustLevel_boxed_2168_, v___x_6467__boxed_2169_, v_mainModuleName_2164_, v_stx_2165_, v___y_2166_);
lean_dec_ref(v___y_2166_);
return v_res_2170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__5(lean_object* v_val_2171_, lean_object* v_initModIdxs_2172_, lean_object* v___x_2173_){
_start:
{
lean_object* v_cmdState_2175_; lean_object* v_env_2176_; lean_object* v___x_2177_; 
v_cmdState_2175_ = lean_ctor_get(v_val_2171_, 0);
v_env_2176_ = lean_ctor_get(v_cmdState_2175_, 0);
v___x_2177_ = l_Lean_runInitAttrsForModules(v_env_2176_, v_initModIdxs_2172_, v___x_2173_);
return v___x_2177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___lam__5___boxed(lean_object* v_val_2178_, lean_object* v_initModIdxs_2179_, lean_object* v___x_2180_, lean_object* v___y_2181_){
_start:
{
lean_object* v_res_2182_; 
v_res_2182_ = l_Lean_Elab_runFrontend___lam__5(v_val_2178_, v_initModIdxs_2179_, v___x_2180_);
lean_dec_ref(v___x_2180_);
lean_dec_ref(v_initModIdxs_2179_);
lean_dec_ref(v_val_2178_);
return v_res_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5(size_t v_sz_2183_, size_t v_i_2184_, lean_object* v_bs_2185_){
_start:
{
uint8_t v___x_2186_; 
v___x_2186_ = lean_usize_dec_lt(v_i_2184_, v_sz_2183_);
if (v___x_2186_ == 0)
{
return v_bs_2185_;
}
else
{
lean_object* v_v_2187_; lean_object* v_traces_2188_; lean_object* v___x_2189_; lean_object* v_bs_x27_2190_; size_t v___x_2191_; size_t v___x_2192_; lean_object* v___x_2193_; 
v_v_2187_ = lean_array_uget_borrowed(v_bs_2185_, v_i_2184_);
v_traces_2188_ = lean_ctor_get(v_v_2187_, 3);
lean_inc_ref(v_traces_2188_);
v___x_2189_ = lean_unsigned_to_nat(0u);
v_bs_x27_2190_ = lean_array_uset(v_bs_2185_, v_i_2184_, v___x_2189_);
v___x_2191_ = ((size_t)1ULL);
v___x_2192_ = lean_usize_add(v_i_2184_, v___x_2191_);
v___x_2193_ = lean_array_uset(v_bs_x27_2190_, v_i_2184_, v_traces_2188_);
v_i_2184_ = v___x_2192_;
v_bs_2185_ = v___x_2193_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5___boxed(lean_object* v_sz_2195_, lean_object* v_i_2196_, lean_object* v_bs_2197_){
_start:
{
size_t v_sz_boxed_2198_; size_t v_i_boxed_2199_; lean_object* v_res_2200_; 
v_sz_boxed_2198_ = lean_unbox_usize(v_sz_2195_);
lean_dec(v_sz_2195_);
v_i_boxed_2199_ = lean_unbox_usize(v_i_2196_);
lean_dec(v_i_2196_);
v_res_2200_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5(v_sz_boxed_2198_, v_i_boxed_2199_, v_bs_2197_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7(lean_object* v_as_2201_, size_t v_i_2202_, size_t v_stop_2203_, lean_object* v_b_2204_){
_start:
{
lean_object* v___y_2206_; uint8_t v___x_2210_; 
v___x_2210_ = lean_usize_dec_eq(v_i_2202_, v_stop_2203_);
if (v___x_2210_ == 0)
{
lean_object* v___x_2211_; lean_object* v_infoTree_x3f_2212_; 
v___x_2211_ = lean_array_uget_borrowed(v_as_2201_, v_i_2202_);
v_infoTree_x3f_2212_ = lean_ctor_get(v___x_2211_, 2);
if (lean_obj_tag(v_infoTree_x3f_2212_) == 1)
{
lean_object* v_val_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; 
v_val_2213_ = lean_ctor_get(v_infoTree_x3f_2212_, 0);
v___x_2214_ = lean_unsigned_to_nat(1u);
v___x_2215_ = lean_mk_empty_array_with_capacity(v___x_2214_);
lean_inc(v_val_2213_);
v___x_2216_ = lean_array_push(v___x_2215_, v_val_2213_);
v___x_2217_ = l_Array_append___redArg(v_b_2204_, v___x_2216_);
lean_dec_ref(v___x_2216_);
v___y_2206_ = v___x_2217_;
goto v___jp_2205_;
}
else
{
lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2218_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Elab_Frontend_0__Lean_Elab_IO_processCommandsIncrementally_go_spec__1___closed__0));
v___x_2219_ = l_Array_append___redArg(v_b_2204_, v___x_2218_);
v___y_2206_ = v___x_2219_;
goto v___jp_2205_;
}
}
else
{
return v_b_2204_;
}
v___jp_2205_:
{
size_t v___x_2207_; size_t v___x_2208_; 
v___x_2207_ = ((size_t)1ULL);
v___x_2208_ = lean_usize_add(v_i_2202_, v___x_2207_);
v_i_2202_ = v___x_2208_;
v_b_2204_ = v___y_2206_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7___boxed(lean_object* v_as_2220_, lean_object* v_i_2221_, lean_object* v_stop_2222_, lean_object* v_b_2223_){
_start:
{
size_t v_i_boxed_2224_; size_t v_stop_boxed_2225_; lean_object* v_res_2226_; 
v_i_boxed_2224_ = lean_unbox_usize(v_i_2221_);
lean_dec(v_i_2221_);
v_stop_boxed_2225_ = lean_unbox_usize(v_stop_2222_);
lean_dec(v_stop_2222_);
v_res_2226_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7(v_as_2220_, v_i_boxed_2224_, v_stop_boxed_2225_, v_b_2223_);
lean_dec_ref(v_as_2220_);
return v_res_2226_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9(lean_object* v_as_2227_, size_t v_i_2228_, size_t v_stop_2229_, lean_object* v_b_2230_){
_start:
{
uint8_t v___x_2231_; 
v___x_2231_ = lean_usize_dec_eq(v_i_2228_, v_stop_2229_);
if (v___x_2231_ == 0)
{
lean_object* v___x_2232_; uint8_t v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; size_t v___x_2236_; size_t v___x_2237_; 
v___x_2232_ = lean_array_uget_borrowed(v_as_2227_, v_i_2228_);
v___x_2233_ = 2;
v___x_2234_ = lean_box(v___x_2233_);
lean_inc(v___x_2232_);
v___x_2235_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_2232_, v___x_2234_, v_b_2230_);
v___x_2236_ = ((size_t)1ULL);
v___x_2237_ = lean_usize_add(v_i_2228_, v___x_2236_);
v_i_2228_ = v___x_2237_;
v_b_2230_ = v___x_2235_;
goto _start;
}
else
{
return v_b_2230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9___boxed(lean_object* v_as_2239_, lean_object* v_i_2240_, lean_object* v_stop_2241_, lean_object* v_b_2242_){
_start:
{
size_t v_i_boxed_2243_; size_t v_stop_boxed_2244_; lean_object* v_res_2245_; 
v_i_boxed_2243_ = lean_unbox_usize(v_i_2240_);
lean_dec(v_i_2240_);
v_stop_boxed_2244_ = lean_unbox_usize(v_stop_2241_);
lean_dec(v_stop_2241_);
v_res_2245_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9(v_as_2239_, v_i_boxed_2243_, v_stop_boxed_2244_, v_b_2242_);
lean_dec_ref(v_as_2239_);
return v_res_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3(lean_object* v_o_2249_, lean_object* v_k_2250_, uint8_t v_v_2251_){
_start:
{
lean_object* v_map_2252_; uint8_t v_hasTrace_2253_; lean_object* v___x_2255_; uint8_t v_isShared_2256_; uint8_t v_isSharedCheck_2267_; 
v_map_2252_ = lean_ctor_get(v_o_2249_, 0);
v_hasTrace_2253_ = lean_ctor_get_uint8(v_o_2249_, sizeof(void*)*1);
v_isSharedCheck_2267_ = !lean_is_exclusive(v_o_2249_);
if (v_isSharedCheck_2267_ == 0)
{
v___x_2255_ = v_o_2249_;
v_isShared_2256_ = v_isSharedCheck_2267_;
goto v_resetjp_2254_;
}
else
{
lean_inc(v_map_2252_);
lean_dec(v_o_2249_);
v___x_2255_ = lean_box(0);
v_isShared_2256_ = v_isSharedCheck_2267_;
goto v_resetjp_2254_;
}
v_resetjp_2254_:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2257_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2257_, 0, v_v_2251_);
lean_inc(v_k_2250_);
v___x_2258_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_2250_, v___x_2257_, v_map_2252_);
if (v_hasTrace_2253_ == 0)
{
lean_object* v___x_2259_; uint8_t v___x_2260_; lean_object* v___x_2262_; 
v___x_2259_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___closed__1));
v___x_2260_ = l_Lean_Name_isPrefixOf(v___x_2259_, v_k_2250_);
lean_dec(v_k_2250_);
if (v_isShared_2256_ == 0)
{
lean_ctor_set(v___x_2255_, 0, v___x_2258_);
v___x_2262_ = v___x_2255_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v___x_2258_);
v___x_2262_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
lean_ctor_set_uint8(v___x_2262_, sizeof(void*)*1, v___x_2260_);
return v___x_2262_;
}
}
else
{
lean_object* v___x_2265_; 
lean_dec(v_k_2250_);
if (v_isShared_2256_ == 0)
{
lean_ctor_set(v___x_2255_, 0, v___x_2258_);
v___x_2265_ = v___x_2255_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2258_);
lean_ctor_set_uint8(v_reuseFailAlloc_2266_, sizeof(void*)*1, v_hasTrace_2253_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
return v___x_2265_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3___boxed(lean_object* v_o_2268_, lean_object* v_k_2269_, lean_object* v_v_2270_){
_start:
{
uint8_t v_v_boxed_2271_; lean_object* v_res_2272_; 
v_v_boxed_2271_ = lean_unbox(v_v_2270_);
v_res_2272_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3(v_o_2268_, v_k_2269_, v_v_boxed_2271_);
return v_res_2272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0(lean_object* v_opts_2273_, lean_object* v_opt_2274_, uint8_t v_val_2275_){
_start:
{
lean_object* v_name_2276_; lean_object* v___x_2277_; 
v_name_2276_ = lean_ctor_get(v_opt_2274_, 0);
lean_inc(v_name_2276_);
lean_dec_ref(v_opt_2274_);
v___x_2277_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0_spec__3(v_opts_2273_, v_name_2276_, v_val_2275_);
return v___x_2277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0___boxed(lean_object* v_opts_2278_, lean_object* v_opt_2279_, lean_object* v_val_2280_){
_start:
{
uint8_t v_val_boxed_2281_; lean_object* v_res_2282_; 
v_val_boxed_2281_ = lean_unbox(v_val_2280_);
v_res_2282_ = l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0(v_opts_2278_, v_opt_2279_, v_val_boxed_2281_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0(lean_object* v_opts_2283_, lean_object* v_opt_2284_, uint8_t v_val_2285_){
_start:
{
lean_object* v_name_2286_; lean_object* v_map_2287_; uint8_t v___x_2288_; 
v_name_2286_ = lean_ctor_get(v_opt_2284_, 0);
v_map_2287_ = lean_ctor_get(v_opts_2283_, 0);
v___x_2288_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_2286_, v_map_2287_);
if (v___x_2288_ == 0)
{
lean_object* v___x_2289_; 
v___x_2289_ = l_Lean_Option_set___at___00Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0_spec__0(v_opts_2283_, v_opt_2284_, v_val_2285_);
return v___x_2289_;
}
else
{
lean_dec_ref(v_opt_2284_);
return v_opts_2283_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0___boxed(lean_object* v_opts_2290_, lean_object* v_opt_2291_, lean_object* v_val_2292_){
_start:
{
uint8_t v_val_boxed_2293_; lean_object* v_res_2294_; 
v_val_boxed_2293_ = lean_unbox(v_val_2292_);
v_res_2294_ = l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0(v_opts_2290_, v_opt_2291_, v_val_boxed_2293_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3___lam__0(lean_object* v_a_2295_, lean_object* v_ps_2296_){
_start:
{
lean_object* v_importedEntries_2297_; lean_object* v_state_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2307_; 
v_importedEntries_2297_ = lean_ctor_get(v_ps_2296_, 0);
v_state_2298_ = lean_ctor_get(v_ps_2296_, 1);
v_isSharedCheck_2307_ = !lean_is_exclusive(v_ps_2296_);
if (v_isSharedCheck_2307_ == 0)
{
v___x_2300_ = v_ps_2296_;
v_isShared_2301_ = v_isSharedCheck_2307_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_state_2298_);
lean_inc(v_importedEntries_2297_);
lean_dec(v_ps_2296_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2307_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2305_; 
v___x_2302_ = lean_task_get_own(v_a_2295_);
v___x_2303_ = l_Array_append___redArg(v_state_2298_, v___x_2302_);
lean_dec(v___x_2302_);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 1, v___x_2303_);
v___x_2305_ = v___x_2300_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v_importedEntries_2297_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
return v___x_2305_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3(lean_object* v_as_2308_, size_t v_sz_2309_, size_t v_i_2310_, lean_object* v_b_2311_){
_start:
{
lean_object* v_a_2314_; uint8_t v___x_2318_; 
v___x_2318_ = lean_usize_dec_lt(v_i_2310_, v_sz_2309_);
if (v___x_2318_ == 0)
{
lean_object* v___x_2319_; 
v___x_2319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2319_, 0, v_b_2311_);
return v___x_2319_;
}
else
{
lean_object* v___x_2320_; lean_object* v_toEnvExtension_2321_; lean_object* v_asyncMode_2322_; uint8_t v_logWrites_2323_; lean_object* v_a_2324_; lean_object* v___f_2325_; lean_object* v___x_2326_; 
v___x_2320_ = l_Lean_Linter_codeQualityLogExt;
v_toEnvExtension_2321_ = lean_ctor_get(v___x_2320_, 0);
v_asyncMode_2322_ = lean_ctor_get(v_toEnvExtension_2321_, 2);
v_logWrites_2323_ = lean_ctor_get_uint8(v_toEnvExtension_2321_, sizeof(void*)*6);
v_a_2324_ = lean_array_uget_borrowed(v_as_2308_, v_i_2310_);
lean_inc(v_a_2324_);
v___f_2325_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3___lam__0), 2, 1);
lean_closure_set(v___f_2325_, 0, v_a_2324_);
v___x_2326_ = lean_box(0);
if (v_logWrites_2323_ == 0)
{
lean_object* v___x_2327_; 
lean_inc_ref(v_toEnvExtension_2321_);
v___x_2327_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2321_, v_b_2311_, v___f_2325_, v_asyncMode_2322_, v___x_2326_, v___x_2318_);
v_a_2314_ = v___x_2327_;
goto v___jp_2313_;
}
else
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
lean_inc_ref_n(v_toEnvExtension_2321_, 2);
v___x_2328_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2321_, v_b_2311_);
lean_dec_ref(v_b_2311_);
v___x_2329_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2321_, v___x_2328_, v___f_2325_, v_asyncMode_2322_, v___x_2326_, v___x_2318_);
v_a_2314_ = v___x_2329_;
goto v___jp_2313_;
}
}
v___jp_2313_:
{
size_t v___x_2315_; size_t v___x_2316_; 
v___x_2315_ = ((size_t)1ULL);
v___x_2316_ = lean_usize_add(v_i_2310_, v___x_2315_);
v_i_2310_ = v___x_2316_;
v_b_2311_ = v_a_2314_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3___boxed(lean_object* v_as_2330_, lean_object* v_sz_2331_, lean_object* v_i_2332_, lean_object* v_b_2333_, lean_object* v___y_2334_){
_start:
{
size_t v_sz_boxed_2335_; size_t v_i_boxed_2336_; lean_object* v_res_2337_; 
v_sz_boxed_2335_ = lean_unbox_usize(v_sz_2331_);
lean_dec(v_sz_2331_);
v_i_boxed_2336_ = lean_unbox_usize(v_i_2332_);
lean_dec(v_i_2332_);
v_res_2337_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3(v_as_2330_, v_sz_boxed_2335_, v_i_boxed_2336_, v_b_2333_);
lean_dec_ref(v_as_2330_);
return v_res_2337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0(lean_object* v_s_2340_, lean_object* v___y_2341_){
_start:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; 
v___x_2342_ = l_Lean_Language_Snapshot_transform(v_s_2340_, v___y_2341_);
v___x_2343_ = ((lean_object*)(l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0___closed__0));
v___x_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2342_);
lean_ctor_set(v___x_2344_, 1, v___x_2343_);
return v___x_2344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0___boxed(lean_object* v_s_2345_, lean_object* v___y_2346_){
_start:
{
lean_object* v_res_2347_; 
v_res_2347_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___lam__0(v_s_2345_, v___y_2346_);
lean_dec_ref(v___y_2346_);
return v_res_2347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3(lean_object* v_t_2349_, lean_object* v_a_2350_){
_start:
{
lean_object* v___f_2351_; lean_object* v___x_2352_; 
v___f_2351_ = ((lean_object*)(l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___closed__0));
v___x_2352_ = l_Lean_Language_SnapshotTask_transformWith___redArg(v_t_2349_, v___f_2351_, v_a_2350_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3___boxed(lean_object* v_t_2353_, lean_object* v_a_2354_){
_start:
{
lean_object* v_res_2355_; 
v_res_2355_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3(v_t_2353_, v_a_2354_);
lean_dec_ref(v_a_2354_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8(lean_object* v_t_2357_, lean_object* v_a_2358_){
_start:
{
lean_object* v___x_2359_; lean_object* v___x_2360_; 
v___x_2359_ = ((lean_object*)(l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8___closed__0));
v___x_2360_ = l_Lean_Language_SnapshotTask_transformWith___redArg(v_t_2357_, v___x_2359_, v_a_2358_);
return v___x_2360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8___boxed(lean_object* v_t_2361_, lean_object* v_a_2362_){
_start:
{
lean_object* v_res_2363_; 
v_res_2363_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8(v_t_2361_, v_a_2362_);
lean_dec_ref(v_a_2362_);
return v_res_2363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___lam__0(lean_object* v_s_2364_, lean_object* v___y_2365_){
_start:
{
lean_object* v_toSnapshot_2366_; lean_object* v_metaSnap_2367_; lean_object* v_result_x3f_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___y_2372_; 
v_toSnapshot_2366_ = lean_ctor_get(v_s_2364_, 0);
lean_inc_ref(v_toSnapshot_2366_);
v_metaSnap_2367_ = lean_ctor_get(v_s_2364_, 1);
lean_inc_ref(v_metaSnap_2367_);
v_result_x3f_2368_ = lean_ctor_get(v_s_2364_, 2);
lean_inc(v_result_x3f_2368_);
lean_dec_ref(v_s_2364_);
v___x_2369_ = l_Lean_Language_Snapshot_transform(v_toSnapshot_2366_, v___y_2365_);
v___x_2370_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3(v_metaSnap_2367_, v___y_2365_);
if (!lean_is_scalar(v_result_x3f_2368_))
{
lean_object* v_val_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2388_; 
v_val_2379_ = lean_ctor_get(v_result_x3f_2368_, 0);
v_isSharedCheck_2388_ = !lean_is_exclusive(v_result_x3f_2368_);
if (v_isSharedCheck_2388_ == 0)
{
v___x_2381_ = v_result_x3f_2368_;
v_isShared_2382_ = v_isSharedCheck_2388_;
goto v_resetjp_2380_;
}
else
{
lean_inc(v_val_2379_);
lean_dec(v_result_x3f_2368_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2388_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
lean_object* v_firstCmdSnap_2383_; lean_object* v___x_2384_; lean_object* v___x_2386_; 
v_firstCmdSnap_2383_ = lean_ctor_get(v_val_2379_, 1);
lean_inc_ref(v_firstCmdSnap_2383_);
lean_dec(v_val_2379_);
v___x_2384_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4_spec__8(v_firstCmdSnap_2383_, v___y_2365_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 0, v___x_2384_);
v___x_2386_ = v___x_2381_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v___x_2384_);
v___x_2386_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
v___y_2372_ = v___x_2386_;
goto v___jp_2371_;
}
}
}
else
{
lean_object* v___x_2378_; 
v___x_2378_ = lean_box(0);
v___y_2372_ = v___x_2378_;
goto v___jp_2371_;
}
v___jp_2371_:
{
lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; 
v___x_2373_ = lean_unsigned_to_nat(1u);
v___x_2374_ = lean_mk_empty_array_with_capacity(v___x_2373_);
v___x_2375_ = lean_array_push(v___x_2374_, v___x_2370_);
v___x_2376_ = l_Lean_Language_Lean_pushOpt___redArg(v___y_2372_, v___x_2375_);
v___x_2377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2377_, 0, v___x_2369_);
lean_ctor_set(v___x_2377_, 1, v___x_2376_);
return v___x_2377_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___lam__0___boxed(lean_object* v_s_2389_, lean_object* v___y_2390_){
_start:
{
lean_object* v_res_2391_; 
v_res_2391_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___lam__0(v_s_2389_, v___y_2390_);
lean_dec_ref(v___y_2390_);
return v_res_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4(lean_object* v_t_2393_, lean_object* v_a_2394_){
_start:
{
lean_object* v___f_2395_; lean_object* v___x_2396_; 
v___f_2395_ = ((lean_object*)(l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___closed__0));
v___x_2396_ = l_Lean_Language_SnapshotTask_transformWith___redArg(v_t_2393_, v___f_2395_, v_a_2394_);
return v___x_2396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4___boxed(lean_object* v_t_2397_, lean_object* v_a_2398_){
_start:
{
lean_object* v_res_2399_; 
v_res_2399_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4(v_t_2397_, v_a_2398_);
lean_dec_ref(v_a_2398_);
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2(lean_object* v_a_2400_){
_start:
{
lean_object* v_toSnapshot_2401_; lean_object* v_metaSnap_2402_; lean_object* v_result_x3f_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___y_2408_; 
v_toSnapshot_2401_ = lean_ctor_get(v_a_2400_, 0);
lean_inc_ref(v_toSnapshot_2401_);
v_metaSnap_2402_ = lean_ctor_get(v_a_2400_, 1);
lean_inc_ref(v_metaSnap_2402_);
v_result_x3f_2403_ = lean_ctor_get(v_a_2400_, 4);
lean_inc(v_result_x3f_2403_);
lean_dec_ref(v_a_2400_);
v___x_2404_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_2405_ = l_Lean_Language_Snapshot_transform(v_toSnapshot_2401_, v___x_2404_);
v___x_2406_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__3(v_metaSnap_2402_, v___x_2404_);
if (!lean_is_scalar(v_result_x3f_2403_))
{
lean_object* v_val_2415_; lean_object* v___x_2417_; uint8_t v_isShared_2418_; uint8_t v_isSharedCheck_2424_; 
v_val_2415_ = lean_ctor_get(v_result_x3f_2403_, 0);
v_isSharedCheck_2424_ = !lean_is_exclusive(v_result_x3f_2403_);
if (v_isSharedCheck_2424_ == 0)
{
v___x_2417_ = v_result_x3f_2403_;
v_isShared_2418_ = v_isSharedCheck_2424_;
goto v_resetjp_2416_;
}
else
{
lean_inc(v_val_2415_);
lean_dec(v_result_x3f_2403_);
v___x_2417_ = lean_box(0);
v_isShared_2418_ = v_isSharedCheck_2424_;
goto v_resetjp_2416_;
}
v_resetjp_2416_:
{
lean_object* v_processedSnap_2419_; lean_object* v___x_2420_; lean_object* v___x_2422_; 
v_processedSnap_2419_ = lean_ctor_get(v_val_2415_, 1);
lean_inc_ref(v_processedSnap_2419_);
lean_dec(v_val_2415_);
v___x_2420_ = l_Lean_Language_SnapshotTask_transform___at___00Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2_spec__4(v_processedSnap_2419_, v___x_2404_);
if (v_isShared_2418_ == 0)
{
lean_ctor_set(v___x_2417_, 0, v___x_2420_);
v___x_2422_ = v___x_2417_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2423_; 
v_reuseFailAlloc_2423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2423_, 0, v___x_2420_);
v___x_2422_ = v_reuseFailAlloc_2423_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
v___y_2408_ = v___x_2422_;
goto v___jp_2407_;
}
}
}
else
{
lean_object* v___x_2414_; 
v___x_2414_ = lean_box(0);
v___y_2408_ = v___x_2414_;
goto v___jp_2407_;
}
v___jp_2407_:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; 
v___x_2409_ = lean_unsigned_to_nat(1u);
v___x_2410_ = lean_mk_empty_array_with_capacity(v___x_2409_);
v___x_2411_ = lean_array_push(v___x_2410_, v___x_2406_);
v___x_2412_ = l_Lean_Language_Lean_pushOpt___redArg(v___y_2408_, v___x_2411_);
v___x_2413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2405_);
lean_ctor_set(v___x_2413_, 1, v___x_2412_);
return v___x_2413_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend(lean_object* v_input_2428_, lean_object* v_opts_2429_, lean_object* v_fileName_2430_, lean_object* v_mainModuleName_2431_, uint32_t v_trustLevel_2432_, lean_object* v_oleanFileName_x3f_2433_, lean_object* v_ileanFileName_x3f_2434_, uint8_t v_jsonOutput_2435_, lean_object* v_errorOnKinds_2436_, lean_object* v_plugins_2437_, uint8_t v_printStats_2438_, lean_object* v_setup_x3f_2439_, lean_object* v_incrSaveFileName_x3f_2440_, lean_object* v_incrLoadFileName_x3f_2441_, lean_object* v_incrHeaderSaveFileName_x3f_2442_){
_start:
{
lean_object* v___y_2445_; lean_object* v___y_2446_; lean_object* v___f_2450_; lean_object* v___f_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; double v___x_2454_; double v___x_2455_; double v___x_2456_; uint8_t v___y_2458_; lean_object* v___y_2459_; size_t v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; uint8_t v___y_2519_; uint8_t v___y_2520_; lean_object* v___y_2521_; lean_object* v___y_2522_; size_t v___y_2523_; lean_object* v___y_2524_; lean_object* v___y_2525_; lean_object* v___y_2526_; lean_object* v___y_2527_; lean_object* v___y_2528_; lean_object* v___y_2560_; uint8_t v___y_2561_; uint8_t v___y_2562_; lean_object* v___y_2563_; lean_object* v___y_2564_; lean_object* v___y_2565_; size_t v___y_2566_; lean_object* v___y_2567_; lean_object* v___y_2568_; uint8_t v___y_2577_; uint8_t v___y_2578_; lean_object* v___y_2579_; lean_object* v___y_2580_; lean_object* v___y_2581_; uint8_t v___y_2582_; uint8_t v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; size_t v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; uint8_t v___y_2613_; uint8_t v___y_2614_; lean_object* v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2617_; uint8_t v___y_2618_; uint8_t v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2621_; lean_object* v___y_2622_; size_t v___y_2623_; lean_object* v___y_2624_; lean_object* v___y_2625_; lean_object* v___y_2626_; uint8_t v___y_2637_; lean_object* v___y_2638_; uint8_t v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; uint8_t v___y_2643_; uint8_t v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; size_t v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; uint8_t v___y_2663_; uint8_t v___y_2664_; lean_object* v___y_2665_; lean_object* v___y_2666_; uint8_t v___y_2667_; lean_object* v___y_2668_; uint8_t v___y_2669_; lean_object* v___y_2670_; lean_object* v___y_2671_; lean_object* v___y_2672_; lean_object* v___y_2673_; lean_object* v___y_2674_; uint8_t v___y_2701_; lean_object* v___y_2702_; uint8_t v___y_2703_; lean_object* v___y_2704_; lean_object* v___y_2705_; lean_object* v___y_2706_; lean_object* v___y_2707_; lean_object* v___y_2708_; uint8_t v___y_2741_; uint8_t v___y_2742_; lean_object* v___y_2743_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v_a_2746_; uint8_t v___y_2757_; uint8_t v___y_2758_; lean_object* v___y_2759_; lean_object* v___y_2760_; lean_object* v___y_2761_; lean_object* v_a_2762_; uint8_t v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; uint8_t v___y_2768_; lean_object* v___x_2820_; 
v___f_2450_ = ((lean_object*)(l_Lean_Elab_runFrontend___closed__0));
v___f_2451_ = ((lean_object*)(l_Lean_Elab_runFrontend___closed__1));
v___x_2452_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2453_ = lean_io_mono_nanos_now();
v___x_2454_ = lean_float_of_nat(v___x_2453_);
lean_dec(v___x_2453_);
v___x_2455_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2456_ = lean_float_div(v___x_2454_, v___x_2455_);
v___x_2820_ = l_Lean_restrictMetaIfRequested(v_opts_2429_);
if (lean_obj_tag(v_setup_x3f_2439_) == 1)
{
lean_object* v_val_2821_; lean_object* v_options_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; 
v_val_2821_ = lean_ctor_get(v_setup_x3f_2439_, 0);
v_options_2822_ = lean_ctor_get(v_val_2821_, 6);
lean_inc(v_options_2822_);
v___x_2823_ = l_Lean_LeanOptions_toOptions(v_options_2822_);
v___x_2824_ = l_Lean_restrictMetaIfRequested(v___x_2823_);
lean_dec_ref(v___x_2823_);
goto v___jp_2814_;
}
else
{
goto v___jp_2814_;
}
v___jp_2444_:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; 
v___x_2447_ = lean_runtime_forget(v___y_2446_);
v___x_2448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2448_, 0, v___y_2445_);
v___x_2449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2449_, 0, v___x_2448_);
return v___x_2449_;
}
v___jp_2457_:
{
lean_object* v___x_2463_; lean_object* v___x_2464_; 
v___x_2463_ = l_Lean_trace_profiler_output;
v___x_2464_ = l_Lean_Option_get_x3f___at___00Lean_Elab_runFrontend_spec__4(v___y_2462_, v___x_2463_);
if (lean_obj_tag(v___x_2464_) == 1)
{
lean_object* v_val_2465_; lean_object* v___x_2466_; size_t v_sz_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; 
v_val_2465_ = lean_ctor_get(v___x_2464_, 0);
lean_inc(v_val_2465_);
lean_dec_ref_known(v___x_2464_, 1);
lean_inc_ref(v___y_2461_);
v___x_2466_ = l_Lean_Language_SnapshotTree_getAll(v___y_2461_);
v_sz_2467_ = lean_array_size(v___x_2466_);
v___x_2468_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5(v_sz_2467_, v___y_2460_, v___x_2466_);
v___x_2469_ = l_Lean_Name_toString(v_mainModuleName_2431_, v___y_2458_);
v___x_2470_ = l_Lean_Firefox_Profile_export(v___x_2469_, v___x_2456_, v___x_2468_, v___y_2462_);
lean_dec_ref(v___y_2462_);
lean_dec_ref(v___x_2468_);
if (lean_ptr_tag(v___x_2470_) == 0)
{
lean_object* v_a_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; 
v_a_2471_ = lean_ctor_get(v___x_2470_, 0);
lean_inc(v_a_2471_);
lean_dec_ref_known(v___x_2470_, 1);
v___x_2472_ = l_Lean_Firefox_instToJsonProfile_toJson(v_a_2471_);
v___x_2473_ = l_Lean_Json_compress(v___x_2472_);
v___x_2474_ = l_IO_FS_writeFile(v_val_2465_, v___x_2473_);
lean_dec_ref(v___x_2473_);
lean_dec(v_val_2465_);
if (lean_ptr_tag(v___x_2474_) == 0)
{
lean_dec_ref_known(v___x_2474_, 1);
v___y_2445_ = v___y_2459_;
v___y_2446_ = v___y_2461_;
goto v___jp_2444_;
}
else
{
lean_object* v_a_2475_; lean_object* v___x_2477_; uint8_t v_isShared_2478_; uint8_t v_isSharedCheck_2482_; 
lean_dec_ref(v___y_2461_);
lean_dec_ref(v___y_2459_);
v_a_2475_ = lean_ctor_get(v___x_2474_, 0);
v_isSharedCheck_2482_ = !lean_is_exclusive(v___x_2474_);
if (v_isSharedCheck_2482_ == 0)
{
v___x_2477_ = v___x_2474_;
v_isShared_2478_ = v_isSharedCheck_2482_;
goto v_resetjp_2476_;
}
else
{
lean_inc(v_a_2475_);
lean_dec(v___x_2474_);
v___x_2477_ = lean_box(0);
v_isShared_2478_ = v_isSharedCheck_2482_;
goto v_resetjp_2476_;
}
v_resetjp_2476_:
{
lean_object* v___x_2480_; 
if (v_isShared_2478_ == 0)
{
v___x_2480_ = v___x_2477_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v_a_2475_);
v___x_2480_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2479_;
}
v_reusejp_2479_:
{
return v___x_2480_;
}
}
}
}
else
{
lean_object* v_a_2483_; lean_object* v___x_2485_; uint8_t v_isShared_2486_; uint8_t v_isSharedCheck_2490_; 
lean_dec(v_val_2465_);
lean_dec_ref(v___y_2461_);
lean_dec_ref(v___y_2459_);
v_a_2483_ = lean_ctor_get(v___x_2470_, 0);
v_isSharedCheck_2490_ = !lean_is_exclusive(v___x_2470_);
if (v_isSharedCheck_2490_ == 0)
{
v___x_2485_ = v___x_2470_;
v_isShared_2486_ = v_isSharedCheck_2490_;
goto v_resetjp_2484_;
}
else
{
lean_inc(v_a_2483_);
lean_dec(v___x_2470_);
v___x_2485_ = lean_box(0);
v_isShared_2486_ = v_isSharedCheck_2490_;
goto v_resetjp_2484_;
}
v_resetjp_2484_:
{
lean_object* v___x_2488_; 
if (v_isShared_2486_ == 0)
{
v___x_2488_ = v___x_2485_;
goto v_reusejp_2487_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v_a_2483_);
v___x_2488_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2487_;
}
v_reusejp_2487_:
{
return v___x_2488_;
}
}
}
}
else
{
lean_object* v___x_2491_; uint8_t v___x_2492_; 
lean_dec(v___x_2464_);
v___x_2491_ = l_Lean_trace_profiler_serve;
v___x_2492_ = l_Lean_Option_get___at___00Lean_Elab_runFrontend_spec__6(v___y_2462_, v___x_2491_);
if (v___x_2492_ == 0)
{
lean_dec_ref(v___y_2462_);
lean_dec(v_mainModuleName_2431_);
v___y_2445_ = v___y_2459_;
v___y_2446_ = v___y_2461_;
goto v___jp_2444_;
}
else
{
lean_object* v___x_2493_; size_t v_sz_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; 
lean_inc_ref(v___y_2461_);
v___x_2493_ = l_Lean_Language_SnapshotTree_getAll(v___y_2461_);
v_sz_2494_ = lean_array_size(v___x_2493_);
v___x_2495_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_runFrontend_spec__5(v_sz_2494_, v___y_2460_, v___x_2493_);
v___x_2496_ = l_Lean_Name_toString(v_mainModuleName_2431_, v___y_2458_);
v___x_2497_ = l_Lean_Firefox_Profile_export(v___x_2496_, v___x_2456_, v___x_2495_, v___y_2462_);
lean_dec_ref(v___y_2462_);
lean_dec_ref(v___x_2495_);
if (lean_ptr_tag(v___x_2497_) == 0)
{
lean_object* v_a_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; 
v_a_2498_ = lean_ctor_get(v___x_2497_, 0);
lean_inc(v_a_2498_);
lean_dec_ref_known(v___x_2497_, 1);
v___x_2499_ = l_Lean_Firefox_instToJsonProfile_toJson(v_a_2498_);
v___x_2500_ = l_Lean_Json_compress(v___x_2499_);
v___x_2501_ = l_Lean_Firefox_Profile_serve(v___x_2500_);
if (lean_ptr_tag(v___x_2501_) == 0)
{
lean_dec_ref_known(v___x_2501_, 1);
v___y_2445_ = v___y_2459_;
v___y_2446_ = v___y_2461_;
goto v___jp_2444_;
}
else
{
lean_object* v_a_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2509_; 
lean_dec_ref(v___y_2461_);
lean_dec_ref(v___y_2459_);
v_a_2502_ = lean_ctor_get(v___x_2501_, 0);
v_isSharedCheck_2509_ = !lean_is_exclusive(v___x_2501_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2504_ = v___x_2501_;
v_isShared_2505_ = v_isSharedCheck_2509_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_a_2502_);
lean_dec(v___x_2501_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2509_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v___x_2507_; 
if (v_isShared_2505_ == 0)
{
v___x_2507_ = v___x_2504_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v_a_2502_);
v___x_2507_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
return v___x_2507_;
}
}
}
}
else
{
lean_object* v_a_2510_; lean_object* v___x_2512_; uint8_t v_isShared_2513_; uint8_t v_isSharedCheck_2517_; 
lean_dec_ref(v___y_2461_);
lean_dec_ref(v___y_2459_);
v_a_2510_ = lean_ctor_get(v___x_2497_, 0);
v_isSharedCheck_2517_ = !lean_is_exclusive(v___x_2497_);
if (v_isSharedCheck_2517_ == 0)
{
v___x_2512_ = v___x_2497_;
v_isShared_2513_ = v_isSharedCheck_2517_;
goto v_resetjp_2511_;
}
else
{
lean_inc(v_a_2510_);
lean_dec(v___x_2497_);
v___x_2512_ = lean_box(0);
v_isShared_2513_ = v_isSharedCheck_2517_;
goto v_resetjp_2511_;
}
v_resetjp_2511_:
{
lean_object* v___x_2515_; 
if (v_isShared_2513_ == 0)
{
v___x_2515_ = v___x_2512_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2516_; 
v_reuseFailAlloc_2516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2516_, 0, v_a_2510_);
v___x_2515_ = v_reuseFailAlloc_2516_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
return v___x_2515_;
}
}
}
}
}
}
v___jp_2518_:
{
lean_object* v_fileMap_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v_fst_2532_; lean_object* v_snd_2533_; lean_object* v_stx_2534_; lean_object* v___x_2536_; uint8_t v_isShared_2537_; uint8_t v_isSharedCheck_2554_; 
v_fileMap_2529_ = lean_ctor_get(v___y_2522_, 2);
lean_inc_ref(v_fileMap_2529_);
lean_dec_ref(v___y_2522_);
v___x_2530_ = l_Lean_Server_findModuleRefs(v_fileMap_2529_, v___y_2528_, v___y_2520_, v___y_2520_);
lean_dec_ref(v___y_2528_);
v___x_2531_ = l_Lean_Server_ModuleRefs_toLspModuleRefs(v___x_2530_);
v_fst_2532_ = lean_ctor_get(v___x_2531_, 0);
lean_inc(v_fst_2532_);
v_snd_2533_ = lean_ctor_get(v___x_2531_, 1);
lean_inc(v_snd_2533_);
lean_dec_ref(v___x_2531_);
v_stx_2534_ = lean_ctor_get(v___y_2521_, 3);
v_isSharedCheck_2554_ = !lean_is_exclusive(v___y_2521_);
if (v_isSharedCheck_2554_ == 0)
{
lean_object* v_unused_2555_; lean_object* v_unused_2556_; lean_object* v_unused_2557_; lean_object* v_unused_2558_; 
v_unused_2555_ = lean_ctor_get(v___y_2521_, 4);
lean_dec(v_unused_2555_);
v_unused_2556_ = lean_ctor_get(v___y_2521_, 2);
lean_dec(v_unused_2556_);
v_unused_2557_ = lean_ctor_get(v___y_2521_, 1);
lean_dec(v_unused_2557_);
v_unused_2558_ = lean_ctor_get(v___y_2521_, 0);
lean_dec(v_unused_2558_);
v___x_2536_ = v___y_2521_;
v_isShared_2537_ = v_isSharedCheck_2554_;
goto v_resetjp_2535_;
}
else
{
lean_inc(v_stx_2534_);
lean_dec(v___y_2521_);
v___x_2536_ = lean_box(0);
v_isShared_2537_ = v_isSharedCheck_2554_;
goto v_resetjp_2535_;
}
v_resetjp_2535_:
{
lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2541_; 
v___x_2538_ = lean_unsigned_to_nat(6u);
v___x_2539_ = l_Lean_Server_collectImports(v_stx_2534_);
lean_inc(v_mainModuleName_2431_);
if (v_isShared_2537_ == 0)
{
lean_ctor_set(v___x_2536_, 4, v_snd_2533_);
lean_ctor_set(v___x_2536_, 3, v_fst_2532_);
lean_ctor_set(v___x_2536_, 2, v___x_2539_);
lean_ctor_set(v___x_2536_, 1, v_mainModuleName_2431_);
lean_ctor_set(v___x_2536_, 0, v___x_2538_);
v___x_2541_ = v___x_2536_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v___x_2538_);
lean_ctor_set(v_reuseFailAlloc_2553_, 1, v_mainModuleName_2431_);
lean_ctor_set(v_reuseFailAlloc_2553_, 2, v___x_2539_);
lean_ctor_set(v_reuseFailAlloc_2553_, 3, v_fst_2532_);
lean_ctor_set(v_reuseFailAlloc_2553_, 4, v_snd_2533_);
v___x_2541_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2542_ = l_Lean_Server_instToJsonIlean_toJson(v___x_2541_);
v___x_2543_ = l_Lean_Json_compress(v___x_2542_);
v___x_2544_ = l_IO_FS_writeFile(v___y_2525_, v___x_2543_);
lean_dec_ref(v___x_2543_);
if (lean_ptr_tag(v___x_2544_) == 0)
{
lean_dec_ref_known(v___x_2544_, 1);
v___y_2458_ = v___y_2519_;
v___y_2459_ = v___y_2524_;
v___y_2460_ = v___y_2523_;
v___y_2461_ = v___y_2527_;
v___y_2462_ = v___y_2526_;
goto v___jp_2457_;
}
else
{
lean_object* v_a_2545_; lean_object* v___x_2547_; uint8_t v_isShared_2548_; uint8_t v_isSharedCheck_2552_; 
lean_dec_ref(v___y_2527_);
lean_dec_ref(v___y_2526_);
lean_dec_ref(v___y_2524_);
lean_dec(v_mainModuleName_2431_);
v_a_2545_ = lean_ctor_get(v___x_2544_, 0);
v_isSharedCheck_2552_ = !lean_is_exclusive(v___x_2544_);
if (v_isSharedCheck_2552_ == 0)
{
v___x_2547_ = v___x_2544_;
v_isShared_2548_ = v_isSharedCheck_2552_;
goto v_resetjp_2546_;
}
else
{
lean_inc(v_a_2545_);
lean_dec(v___x_2544_);
v___x_2547_ = lean_box(0);
v_isShared_2548_ = v_isSharedCheck_2552_;
goto v_resetjp_2546_;
}
v_resetjp_2546_:
{
lean_object* v___x_2550_; 
if (v_isShared_2548_ == 0)
{
v___x_2550_ = v___x_2547_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v_a_2545_);
v___x_2550_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
return v___x_2550_;
}
}
}
}
}
}
v___jp_2559_:
{
if (lean_obj_tag(v_ileanFileName_x3f_2434_) == 1)
{
lean_object* v_val_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; uint8_t v___x_2573_; 
v_val_2569_ = lean_ctor_get(v_ileanFileName_x3f_2434_, 0);
lean_inc_ref(v___y_2567_);
v___x_2570_ = l_Lean_Language_SnapshotTree_getAll(v___y_2567_);
v___x_2571_ = lean_mk_empty_array_with_capacity(v___y_2560_);
v___x_2572_ = lean_array_get_size(v___x_2570_);
v___x_2573_ = lean_nat_dec_lt(v___y_2560_, v___x_2572_);
lean_dec(v___y_2560_);
if (v___x_2573_ == 0)
{
lean_dec_ref(v___x_2570_);
v___y_2519_ = v___y_2561_;
v___y_2520_ = v___y_2562_;
v___y_2521_ = v___y_2564_;
v___y_2522_ = v___y_2563_;
v___y_2523_ = v___y_2566_;
v___y_2524_ = v___y_2565_;
v___y_2525_ = v_val_2569_;
v___y_2526_ = v___y_2568_;
v___y_2527_ = v___y_2567_;
v___y_2528_ = v___x_2571_;
goto v___jp_2518_;
}
else
{
size_t v___x_2574_; lean_object* v___x_2575_; 
v___x_2574_ = lean_usize_of_nat(v___x_2572_);
v___x_2575_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__7(v___x_2570_, v___y_2566_, v___x_2574_, v___x_2571_);
lean_dec_ref(v___x_2570_);
v___y_2519_ = v___y_2561_;
v___y_2520_ = v___y_2562_;
v___y_2521_ = v___y_2564_;
v___y_2522_ = v___y_2563_;
v___y_2523_ = v___y_2566_;
v___y_2524_ = v___y_2565_;
v___y_2525_ = v_val_2569_;
v___y_2526_ = v___y_2568_;
v___y_2527_ = v___y_2567_;
v___y_2528_ = v___x_2575_;
goto v___jp_2518_;
}
}
else
{
lean_dec_ref(v___y_2564_);
lean_dec_ref(v___y_2563_);
lean_dec(v___y_2560_);
v___y_2458_ = v___y_2561_;
v___y_2459_ = v___y_2565_;
v___y_2460_ = v___y_2566_;
v___y_2461_ = v___y_2567_;
v___y_2462_ = v___y_2568_;
goto v___jp_2457_;
}
}
v___jp_2576_:
{
if (v___y_2583_ == 0)
{
if (lean_obj_tag(v_oleanFileName_x3f_2433_) == 1)
{
lean_object* v_val_2591_; lean_object* v_fileMap_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___f_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; 
v_val_2591_ = lean_ctor_get(v_oleanFileName_x3f_2433_, 0);
lean_inc(v_val_2591_);
lean_dec_ref_known(v_oleanFileName_x3f_2433_, 1);
v_fileMap_2592_ = lean_ctor_get(v___y_2585_, 2);
v___x_2593_ = ((lean_object*)(l_Lean_Elab_runFrontend___closed__2));
v___x_2594_ = lean_box(0);
v___x_2595_ = lean_mk_empty_array_with_capacity(v___y_2581_);
lean_inc_ref(v___y_2590_);
v___x_2596_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_collectCommandLints(v___y_2590_, v___x_2594_, v___x_2595_);
v___x_2597_ = lean_box(v___y_2577_);
v___x_2598_ = lean_box(v___y_2578_);
lean_inc_ref(v_fileMap_2592_);
v___f_2599_ = lean_alloc_closure((void*)(l_Lean_Elab_runFrontend___lam__3___boxed), 8, 7);
lean_closure_set(v___f_2599_, 0, v_fileMap_2592_);
lean_closure_set(v___f_2599_, 1, v___y_2579_);
lean_closure_set(v___f_2599_, 2, v___x_2596_);
lean_closure_set(v___f_2599_, 3, v___y_2580_);
lean_closure_set(v___f_2599_, 4, v_val_2591_);
lean_closure_set(v___f_2599_, 5, v___x_2597_);
lean_closure_set(v___f_2599_, 6, v___x_2598_);
v___x_2600_ = lean_box(0);
v___x_2601_ = l_Lean_profileitIOUnsafe___redArg(v___x_2593_, v___y_2589_, v___f_2599_, v___x_2600_);
lean_dec_ref(v___y_2589_);
if (lean_ptr_tag(v___x_2601_) == 0)
{
lean_dec_ref_known(v___x_2601_, 1);
v___y_2560_ = v___y_2581_;
v___y_2561_ = v___y_2582_;
v___y_2562_ = v___y_2583_;
v___y_2563_ = v___y_2585_;
v___y_2564_ = v___y_2584_;
v___y_2565_ = v___y_2587_;
v___y_2566_ = v___y_2586_;
v___y_2567_ = v___y_2590_;
v___y_2568_ = v___y_2588_;
goto v___jp_2559_;
}
else
{
lean_object* v_a_2602_; lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2609_; 
lean_dec_ref(v___y_2590_);
lean_dec_ref(v___y_2588_);
lean_dec_ref(v___y_2587_);
lean_dec_ref(v___y_2585_);
lean_dec_ref(v___y_2584_);
lean_dec(v___y_2581_);
lean_dec(v_mainModuleName_2431_);
v_a_2602_ = lean_ctor_get(v___x_2601_, 0);
v_isSharedCheck_2609_ = !lean_is_exclusive(v___x_2601_);
if (v_isSharedCheck_2609_ == 0)
{
v___x_2604_ = v___x_2601_;
v_isShared_2605_ = v_isSharedCheck_2609_;
goto v_resetjp_2603_;
}
else
{
lean_inc(v_a_2602_);
lean_dec(v___x_2601_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2609_;
goto v_resetjp_2603_;
}
v_resetjp_2603_:
{
lean_object* v___x_2607_; 
if (v_isShared_2605_ == 0)
{
v___x_2607_ = v___x_2604_;
goto v_reusejp_2606_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v_a_2602_);
v___x_2607_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2606_;
}
v_reusejp_2606_:
{
return v___x_2607_;
}
}
}
}
else
{
lean_dec_ref(v___y_2589_);
lean_dec_ref(v___y_2580_);
lean_dec_ref(v___y_2579_);
lean_dec(v_oleanFileName_x3f_2433_);
v___y_2560_ = v___y_2581_;
v___y_2561_ = v___y_2582_;
v___y_2562_ = v___y_2583_;
v___y_2563_ = v___y_2585_;
v___y_2564_ = v___y_2584_;
v___y_2565_ = v___y_2587_;
v___y_2566_ = v___y_2586_;
v___y_2567_ = v___y_2590_;
v___y_2568_ = v___y_2588_;
goto v___jp_2559_;
}
}
else
{
lean_object* v___x_2610_; lean_object* v___x_2611_; 
lean_dec_ref(v___y_2590_);
lean_dec_ref(v___y_2589_);
lean_dec_ref(v___y_2588_);
lean_dec_ref(v___y_2587_);
lean_dec_ref(v___y_2585_);
lean_dec_ref(v___y_2584_);
lean_dec(v___y_2581_);
lean_dec_ref(v___y_2580_);
lean_dec_ref(v___y_2579_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v___x_2610_ = lean_box(0);
v___x_2611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2611_, 0, v___x_2610_);
return v___x_2611_;
}
}
v___jp_2612_:
{
if (v_printStats_2438_ == 0)
{
v___y_2577_ = v___y_2613_;
v___y_2578_ = v___y_2614_;
v___y_2579_ = v___y_2615_;
v___y_2580_ = v___y_2616_;
v___y_2581_ = v___y_2617_;
v___y_2582_ = v___y_2618_;
v___y_2583_ = v___y_2619_;
v___y_2584_ = v___y_2621_;
v___y_2585_ = v___y_2620_;
v___y_2586_ = v___y_2623_;
v___y_2587_ = v___y_2622_;
v___y_2588_ = v___y_2626_;
v___y_2589_ = v___y_2625_;
v___y_2590_ = v___y_2624_;
goto v___jp_2576_;
}
else
{
lean_object* v___x_2627_; 
v___x_2627_ = l_Lean_Environment_displayStats(v___y_2622_);
if (lean_ptr_tag(v___x_2627_) == 0)
{
lean_dec_ref_known(v___x_2627_, 1);
v___y_2577_ = v___y_2613_;
v___y_2578_ = v___y_2614_;
v___y_2579_ = v___y_2615_;
v___y_2580_ = v___y_2616_;
v___y_2581_ = v___y_2617_;
v___y_2582_ = v___y_2618_;
v___y_2583_ = v___y_2619_;
v___y_2584_ = v___y_2621_;
v___y_2585_ = v___y_2620_;
v___y_2586_ = v___y_2623_;
v___y_2587_ = v___y_2622_;
v___y_2588_ = v___y_2626_;
v___y_2589_ = v___y_2625_;
v___y_2590_ = v___y_2624_;
goto v___jp_2576_;
}
else
{
lean_object* v_a_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2635_; 
lean_dec_ref(v___y_2626_);
lean_dec_ref(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec_ref(v___y_2622_);
lean_dec_ref(v___y_2621_);
lean_dec_ref(v___y_2620_);
lean_dec(v___y_2617_);
lean_dec_ref(v___y_2616_);
lean_dec_ref(v___y_2615_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v_a_2628_ = lean_ctor_get(v___x_2627_, 0);
v_isSharedCheck_2635_ = !lean_is_exclusive(v___x_2627_);
if (v_isSharedCheck_2635_ == 0)
{
v___x_2630_ = v___x_2627_;
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_a_2628_);
lean_dec(v___x_2627_);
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
}
v___jp_2636_:
{
if (lean_obj_tag(v_incrHeaderSaveFileName_x3f_2442_) == 1)
{
lean_object* v_val_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; 
v_val_2651_ = lean_ctor_get(v_incrHeaderSaveFileName_x3f_2442_, 0);
lean_inc(v_val_2651_);
lean_dec_ref_known(v_incrHeaderSaveFileName_x3f_2442_, 1);
lean_inc_ref(v___y_2646_);
v___x_2652_ = l_Lean_Language_Lean_truncateToHeader(v___y_2646_);
v___x_2653_ = lean_apply_3(v___y_2638_, v_val_2651_, v___x_2652_, lean_box(0));
if (lean_ptr_tag(v___x_2653_) == 0)
{
lean_dec_ref_known(v___x_2653_, 1);
lean_inc_ref(v___y_2640_);
v___y_2613_ = v___y_2637_;
v___y_2614_ = v___y_2639_;
v___y_2615_ = v___y_2640_;
v___y_2616_ = v___y_2641_;
v___y_2617_ = v___y_2642_;
v___y_2618_ = v___y_2643_;
v___y_2619_ = v___y_2644_;
v___y_2620_ = v___y_2645_;
v___y_2621_ = v___y_2646_;
v___y_2622_ = v___y_2640_;
v___y_2623_ = v___y_2647_;
v___y_2624_ = v___y_2650_;
v___y_2625_ = v___y_2649_;
v___y_2626_ = v___y_2648_;
goto v___jp_2612_;
}
else
{
lean_object* v_a_2654_; lean_object* v___x_2656_; uint8_t v_isShared_2657_; uint8_t v_isSharedCheck_2661_; 
lean_dec_ref(v___y_2650_);
lean_dec_ref(v___y_2649_);
lean_dec_ref(v___y_2648_);
lean_dec_ref(v___y_2646_);
lean_dec_ref(v___y_2645_);
lean_dec(v___y_2642_);
lean_dec_ref(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v_a_2654_ = lean_ctor_get(v___x_2653_, 0);
v_isSharedCheck_2661_ = !lean_is_exclusive(v___x_2653_);
if (v_isSharedCheck_2661_ == 0)
{
v___x_2656_ = v___x_2653_;
v_isShared_2657_ = v_isSharedCheck_2661_;
goto v_resetjp_2655_;
}
else
{
lean_inc(v_a_2654_);
lean_dec(v___x_2653_);
v___x_2656_ = lean_box(0);
v_isShared_2657_ = v_isSharedCheck_2661_;
goto v_resetjp_2655_;
}
v_resetjp_2655_:
{
lean_object* v___x_2659_; 
if (v_isShared_2657_ == 0)
{
v___x_2659_ = v___x_2656_;
goto v_reusejp_2658_;
}
else
{
lean_object* v_reuseFailAlloc_2660_; 
v_reuseFailAlloc_2660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2660_, 0, v_a_2654_);
v___x_2659_ = v_reuseFailAlloc_2660_;
goto v_reusejp_2658_;
}
v_reusejp_2658_:
{
return v___x_2659_;
}
}
}
}
else
{
lean_dec_ref(v___y_2638_);
lean_dec(v_incrHeaderSaveFileName_x3f_2442_);
lean_inc_ref(v___y_2640_);
v___y_2613_ = v___y_2637_;
v___y_2614_ = v___y_2639_;
v___y_2615_ = v___y_2640_;
v___y_2616_ = v___y_2641_;
v___y_2617_ = v___y_2642_;
v___y_2618_ = v___y_2643_;
v___y_2619_ = v___y_2644_;
v___y_2620_ = v___y_2645_;
v___y_2621_ = v___y_2646_;
v___y_2622_ = v___y_2640_;
v___y_2623_ = v___y_2647_;
v___y_2624_ = v___y_2650_;
v___y_2625_ = v___y_2649_;
v___y_2626_ = v___y_2648_;
goto v___jp_2612_;
}
}
v___jp_2662_:
{
size_t v_sz_2675_; size_t v___x_2676_; lean_object* v___x_2677_; 
v_sz_2675_ = lean_array_size(v___y_2674_);
v___x_2676_ = ((size_t)0ULL);
v___x_2677_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_runFrontend_spec__3(v___y_2674_, v_sz_2675_, v___x_2676_, v___y_2668_);
lean_dec_ref(v___y_2674_);
if (lean_ptr_tag(v___x_2677_) == 0)
{
lean_object* v_a_2678_; lean_object* v___x_2679_; lean_object* v___f_2680_; 
v_a_2678_ = lean_ctor_get(v___x_2677_, 0);
lean_inc_n(v_a_2678_, 2);
lean_dec_ref_known(v___x_2677_, 1);
v___x_2679_ = lean_box(v___y_2663_);
v___f_2680_ = lean_alloc_closure((void*)(l_Lean_Elab_runFrontend___lam__2___boxed), 5, 2);
lean_closure_set(v___f_2680_, 0, v_a_2678_);
lean_closure_set(v___f_2680_, 1, v___x_2679_);
if (lean_obj_tag(v_incrSaveFileName_x3f_2440_) == 1)
{
lean_object* v_val_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; 
v_val_2681_ = lean_ctor_get(v_incrSaveFileName_x3f_2440_, 0);
lean_inc(v_val_2681_);
lean_dec_ref_known(v_incrSaveFileName_x3f_2440_, 1);
v___x_2682_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_resolveCancelTokensForSave(v___y_2673_);
lean_inc_ref(v___y_2670_);
v___x_2683_ = l_Lean_Elab_runFrontend___lam__2(v_a_2678_, v___y_2663_, v_val_2681_, v___y_2670_);
if (lean_ptr_tag(v___x_2683_) == 0)
{
lean_dec_ref_known(v___x_2683_, 1);
lean_inc_ref(v___y_2665_);
v___y_2637_ = v___y_2663_;
v___y_2638_ = v___f_2680_;
v___y_2639_ = v___y_2664_;
v___y_2640_ = v_a_2678_;
v___y_2641_ = v___y_2665_;
v___y_2642_ = v___y_2666_;
v___y_2643_ = v___y_2667_;
v___y_2644_ = v___y_2669_;
v___y_2645_ = v___y_2671_;
v___y_2646_ = v___y_2670_;
v___y_2647_ = v___x_2676_;
v___y_2648_ = v___y_2672_;
v___y_2649_ = v___y_2665_;
v___y_2650_ = v___y_2673_;
goto v___jp_2636_;
}
else
{
lean_object* v_a_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2691_; 
lean_dec_ref(v___f_2680_);
lean_dec(v_a_2678_);
lean_dec_ref(v___y_2673_);
lean_dec_ref(v___y_2672_);
lean_dec_ref(v___y_2671_);
lean_dec_ref(v___y_2670_);
lean_dec(v___y_2666_);
lean_dec_ref(v___y_2665_);
lean_dec(v_incrHeaderSaveFileName_x3f_2442_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v_a_2684_ = lean_ctor_get(v___x_2683_, 0);
v_isSharedCheck_2691_ = !lean_is_exclusive(v___x_2683_);
if (v_isSharedCheck_2691_ == 0)
{
v___x_2686_ = v___x_2683_;
v_isShared_2687_ = v_isSharedCheck_2691_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_a_2684_);
lean_dec(v___x_2683_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2691_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v___x_2689_; 
if (v_isShared_2687_ == 0)
{
v___x_2689_ = v___x_2686_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v_a_2684_);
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
else
{
lean_dec(v_incrSaveFileName_x3f_2440_);
lean_inc_ref(v___y_2665_);
v___y_2637_ = v___y_2663_;
v___y_2638_ = v___f_2680_;
v___y_2639_ = v___y_2664_;
v___y_2640_ = v_a_2678_;
v___y_2641_ = v___y_2665_;
v___y_2642_ = v___y_2666_;
v___y_2643_ = v___y_2667_;
v___y_2644_ = v___y_2669_;
v___y_2645_ = v___y_2671_;
v___y_2646_ = v___y_2670_;
v___y_2647_ = v___x_2676_;
v___y_2648_ = v___y_2672_;
v___y_2649_ = v___y_2665_;
v___y_2650_ = v___y_2673_;
goto v___jp_2636_;
}
}
else
{
lean_object* v_a_2692_; lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2699_; 
lean_dec_ref(v___y_2673_);
lean_dec_ref(v___y_2672_);
lean_dec_ref(v___y_2671_);
lean_dec_ref(v___y_2670_);
lean_dec(v___y_2666_);
lean_dec_ref(v___y_2665_);
lean_dec(v_incrHeaderSaveFileName_x3f_2442_);
lean_dec(v_incrSaveFileName_x3f_2440_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v_a_2692_ = lean_ctor_get(v___x_2677_, 0);
v_isSharedCheck_2699_ = !lean_is_exclusive(v___x_2677_);
if (v_isSharedCheck_2699_ == 0)
{
v___x_2694_ = v___x_2677_;
v_isShared_2695_ = v_isSharedCheck_2699_;
goto v_resetjp_2693_;
}
else
{
lean_inc(v_a_2692_);
lean_dec(v___x_2677_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2699_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
lean_object* v___x_2697_; 
if (v_isShared_2695_ == 0)
{
v___x_2697_ = v___x_2694_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v_a_2692_);
v___x_2697_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
return v___x_2697_;
}
}
}
}
v___jp_2700_:
{
lean_object* v___x_2709_; 
lean_inc_ref(v___y_2707_);
v___x_2709_ = l_Lean_Language_SnapshotTree_runAndReport(v___y_2707_, v___y_2706_, v_jsonOutput_2435_, v___y_2708_);
lean_dec(v___y_2708_);
if (lean_ptr_tag(v___x_2709_) == 0)
{
lean_object* v_a_2710_; lean_object* v___x_2712_; uint8_t v_isShared_2713_; uint8_t v_isSharedCheck_2731_; 
v_a_2710_ = lean_ctor_get(v___x_2709_, 0);
v_isSharedCheck_2731_ = !lean_is_exclusive(v___x_2709_);
if (v_isSharedCheck_2731_ == 0)
{
v___x_2712_ = v___x_2709_;
v_isShared_2713_ = v_isSharedCheck_2731_;
goto v_resetjp_2711_;
}
else
{
lean_inc(v_a_2710_);
lean_dec(v___x_2709_);
v___x_2712_ = lean_box(0);
v_isShared_2713_ = v_isSharedCheck_2731_;
goto v_resetjp_2711_;
}
v_resetjp_2711_:
{
lean_object* v___x_2714_; 
lean_inc_ref(v___y_2705_);
v___x_2714_ = l_Lean_Language_Lean_waitForFinalCmdState_x3f(v___y_2705_);
if (lean_obj_tag(v___x_2714_) == 1)
{
lean_object* v_val_2715_; lean_object* v_env_2716_; lean_object* v_scopes_2717_; lean_object* v___x_2718_; lean_object* v_opts_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; 
lean_del_object(v___x_2712_);
v_val_2715_ = lean_ctor_get(v___x_2714_, 0);
lean_inc(v_val_2715_);
lean_dec_ref_known(v___x_2714_, 1);
v_env_2716_ = lean_ctor_get(v_val_2715_, 0);
lean_inc_ref(v_env_2716_);
v_scopes_2717_ = lean_ctor_get(v_val_2715_, 2);
lean_inc(v_scopes_2717_);
lean_dec(v_val_2715_);
lean_inc(v___y_2702_);
v___x_2718_ = l_List_get_x21Internal___redArg(v___x_2452_, v_scopes_2717_, v___y_2702_);
lean_dec(v_scopes_2717_);
v_opts_2719_ = lean_ctor_get(v___x_2718_, 1);
lean_inc_ref(v_opts_2719_);
lean_dec(v___x_2718_);
v___x_2720_ = lean_mk_empty_array_with_capacity(v___y_2702_);
lean_inc_ref(v___x_2720_);
lean_inc_ref(v___y_2705_);
v___x_2721_ = l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(v___y_2705_, v___x_2720_, v___f_2450_);
if (!lean_is_scalar(v___x_2721_))
{
lean_object* v_val_2724_; uint8_t v___x_2725_; uint8_t v___x_2726_; 
lean_dec_ref(v___x_2720_);
v_val_2724_ = lean_ctor_get(v___x_2721_, 0);
lean_inc(v_val_2724_);
lean_dec_ref_known(v___x_2721_, 1);
v___x_2725_ = lean_unbox(v_a_2710_);
v___x_2726_ = lean_unbox(v_a_2710_);
lean_dec(v_a_2710_);
v___y_2663_ = v___y_2701_;
v___y_2664_ = v___x_2725_;
v___y_2665_ = v_opts_2719_;
v___y_2666_ = v___y_2702_;
v___y_2667_ = v___y_2703_;
v___y_2668_ = v_env_2716_;
v___y_2669_ = v___x_2726_;
v___y_2670_ = v___y_2705_;
v___y_2671_ = v___y_2704_;
v___y_2672_ = v___y_2706_;
v___y_2673_ = v___y_2707_;
v___y_2674_ = v_val_2724_;
goto v___jp_2662_;
}
else
{
uint8_t v___x_2722_; uint8_t v___x_2723_; 
v___x_2722_ = lean_unbox(v_a_2710_);
v___x_2723_ = lean_unbox(v_a_2710_);
lean_dec(v_a_2710_);
v___y_2663_ = v___y_2701_;
v___y_2664_ = v___x_2722_;
v___y_2665_ = v_opts_2719_;
v___y_2666_ = v___y_2702_;
v___y_2667_ = v___y_2703_;
v___y_2668_ = v_env_2716_;
v___y_2669_ = v___x_2723_;
v___y_2670_ = v___y_2705_;
v___y_2671_ = v___y_2704_;
v___y_2672_ = v___y_2706_;
v___y_2673_ = v___y_2707_;
v___y_2674_ = v___x_2720_;
goto v___jp_2662_;
}
}
else
{
lean_object* v___x_2727_; lean_object* v___x_2729_; 
lean_dec(v___x_2714_);
lean_dec(v_a_2710_);
lean_dec_ref(v___y_2707_);
lean_dec_ref(v___y_2706_);
lean_dec_ref(v___y_2705_);
lean_dec_ref(v___y_2704_);
lean_dec(v___y_2702_);
lean_dec(v_incrHeaderSaveFileName_x3f_2442_);
lean_dec(v_incrSaveFileName_x3f_2440_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v___x_2727_ = lean_box(0);
if (v_isShared_2713_ == 0)
{
lean_ctor_set(v___x_2712_, 0, v___x_2727_);
v___x_2729_ = v___x_2712_;
goto v_reusejp_2728_;
}
else
{
lean_object* v_reuseFailAlloc_2730_; 
v_reuseFailAlloc_2730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2730_, 0, v___x_2727_);
v___x_2729_ = v_reuseFailAlloc_2730_;
goto v_reusejp_2728_;
}
v_reusejp_2728_:
{
return v___x_2729_;
}
}
}
}
else
{
lean_object* v_a_2732_; lean_object* v___x_2734_; uint8_t v_isShared_2735_; uint8_t v_isSharedCheck_2739_; 
lean_dec_ref(v___y_2707_);
lean_dec_ref(v___y_2706_);
lean_dec_ref(v___y_2705_);
lean_dec_ref(v___y_2704_);
lean_dec(v___y_2702_);
lean_dec(v_incrHeaderSaveFileName_x3f_2442_);
lean_dec(v_incrSaveFileName_x3f_2440_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v_a_2732_ = lean_ctor_get(v___x_2709_, 0);
v_isSharedCheck_2739_ = !lean_is_exclusive(v___x_2709_);
if (v_isSharedCheck_2739_ == 0)
{
v___x_2734_ = v___x_2709_;
v_isShared_2735_ = v_isSharedCheck_2739_;
goto v_resetjp_2733_;
}
else
{
lean_inc(v_a_2732_);
lean_dec(v___x_2709_);
v___x_2734_ = lean_box(0);
v_isShared_2735_ = v_isSharedCheck_2739_;
goto v_resetjp_2733_;
}
v_resetjp_2733_:
{
lean_object* v___x_2737_; 
if (v_isShared_2735_ == 0)
{
v___x_2737_ = v___x_2734_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v_a_2732_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
return v___x_2737_;
}
}
}
}
v___jp_2740_:
{
lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; uint8_t v___x_2752_; 
v___x_2747_ = l_Lean_Language_Lean_process(v___y_2743_, v_a_2746_, v___y_2744_);
lean_inc_ref(v___x_2747_);
v___x_2748_ = l_Lean_Language_toSnapshotTree___at___00Lean_Elab_runFrontend_spec__2(v___x_2747_);
v___x_2749_ = lean_box(1);
v___x_2750_ = lean_unsigned_to_nat(0u);
v___x_2751_ = lean_array_get_size(v_errorOnKinds_2436_);
v___x_2752_ = lean_nat_dec_lt(v___x_2750_, v___x_2751_);
if (v___x_2752_ == 0)
{
v___y_2701_ = v___y_2741_;
v___y_2702_ = v___x_2750_;
v___y_2703_ = v___y_2742_;
v___y_2704_ = v___y_2744_;
v___y_2705_ = v___x_2747_;
v___y_2706_ = v___y_2745_;
v___y_2707_ = v___x_2748_;
v___y_2708_ = v___x_2749_;
goto v___jp_2700_;
}
else
{
size_t v___x_2753_; size_t v___x_2754_; lean_object* v___x_2755_; 
v___x_2753_ = ((size_t)0ULL);
v___x_2754_ = lean_usize_of_nat(v___x_2751_);
v___x_2755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_runFrontend_spec__9(v_errorOnKinds_2436_, v___x_2753_, v___x_2754_, v___x_2749_);
v___y_2701_ = v___y_2741_;
v___y_2702_ = v___x_2750_;
v___y_2703_ = v___y_2742_;
v___y_2704_ = v___y_2744_;
v___y_2705_ = v___x_2747_;
v___y_2706_ = v___y_2745_;
v___y_2707_ = v___x_2748_;
v___y_2708_ = v___x_2755_;
goto v___jp_2700_;
}
}
v___jp_2756_:
{
lean_object* v___x_2763_; 
v___x_2763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2763_, 0, v_a_2762_);
v___y_2741_ = v___y_2757_;
v___y_2742_ = v___y_2758_;
v___y_2743_ = v___y_2759_;
v___y_2744_ = v___y_2760_;
v___y_2745_ = v___y_2761_;
v_a_2746_ = v___x_2763_;
goto v___jp_2740_;
}
v___jp_2764_:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___f_2774_; 
lean_inc_ref(v___y_2766_);
v___x_2769_ = l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0(v_opts_2429_, v___y_2766_, v___y_2768_);
v___x_2770_ = l_Lean_Elab_async;
v___x_2771_ = l_Lean_Option_setIfNotSet___at___00Lean_Elab_runFrontend_spec__0(v___x_2769_, v___x_2770_, v___y_2765_);
v___x_2772_ = lean_box_uint32(v_trustLevel_2432_);
v___x_2773_ = lean_box(v___y_2765_);
lean_inc(v_mainModuleName_2431_);
lean_inc_ref(v___x_2771_);
v___f_2774_ = lean_alloc_closure((void*)(l_Lean_Elab_runFrontend___lam__4___boxed), 10, 7);
lean_closure_set(v___f_2774_, 0, v_setup_x3f_2439_);
lean_closure_set(v___f_2774_, 1, v___f_2451_);
lean_closure_set(v___f_2774_, 2, v___x_2771_);
lean_closure_set(v___f_2774_, 3, v_plugins_2437_);
lean_closure_set(v___f_2774_, 4, v___x_2772_);
lean_closure_set(v___f_2774_, 5, v___x_2773_);
lean_closure_set(v___f_2774_, 6, v_mainModuleName_2431_);
if (!lean_is_scalar(v_incrLoadFileName_x3f_2441_))
{
lean_object* v_val_2776_; lean_object* v___x_2777_; 
v_val_2776_ = lean_ctor_get(v_incrLoadFileName_x3f_2441_, 0);
lean_inc(v_val_2776_);
lean_dec_ref_known(v_incrLoadFileName_x3f_2441_, 1);
v___x_2777_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_loadIncrSnapshot(v_val_2776_);
if (lean_ptr_tag(v___x_2777_) == 0)
{
lean_object* v_a_2778_; lean_object* v_snap_2779_; lean_object* v_initModIdxs_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; 
v_a_2778_ = lean_ctor_get(v___x_2777_, 0);
lean_inc(v_a_2778_);
lean_dec_ref_known(v___x_2777_, 1);
v_snap_2779_ = lean_ctor_get(v_a_2778_, 0);
lean_inc_ref(v_snap_2779_);
v_initModIdxs_2780_ = lean_ctor_get(v_a_2778_, 1);
lean_inc_ref(v_initModIdxs_2780_);
lean_dec(v_a_2778_);
lean_inc(v_mainModuleName_2431_);
v___x_2781_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_setMainModule(v_snap_2779_, v_mainModuleName_2431_);
lean_inc_ref(v___y_2767_);
v___x_2782_ = l___private_Lean_Elab_Frontend_0__Lean_Elab_adoptHeaderSyntax(v___x_2781_, v___y_2767_);
if (lean_ptr_tag(v___x_2782_) == 0)
{
lean_object* v_a_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v_a_2783_ = lean_ctor_get(v___x_2782_, 0);
lean_inc_n(v_a_2783_, 2);
lean_dec_ref_known(v___x_2782_, 1);
v___x_2784_ = l_Lean_Language_Lean_HeaderParsedSnapshot_processedResult(v_a_2783_);
v___x_2785_ = l_Lean_Language_SnapshotTask_get___redArg(v___x_2784_);
if (lean_obj_tag(v___x_2785_) == 1)
{
lean_object* v_val_2786_; lean_object* v___f_2787_; lean_object* v___x_2788_; 
v_val_2786_ = lean_ctor_get(v___x_2785_, 0);
lean_inc(v_val_2786_);
lean_dec_ref_known(v___x_2785_, 1);
lean_inc_ref(v___x_2771_);
v___f_2787_ = lean_alloc_closure((void*)(l_Lean_Elab_runFrontend___lam__5___boxed), 4, 3);
lean_closure_set(v___f_2787_, 0, v_val_2786_);
lean_closure_set(v___f_2787_, 1, v_initModIdxs_2780_);
lean_closure_set(v___f_2787_, 2, v___x_2771_);
v___x_2788_ = l_Lean_withImporting___redArg(v___f_2787_);
if (lean_ptr_tag(v___x_2788_) == 0)
{
lean_object* v___x_2789_; 
lean_dec_ref_known(v___x_2788_, 1);
v___x_2789_ = lean_enable_initializer_execution();
v___y_2757_ = v___y_2765_;
v___y_2758_ = v___y_2765_;
v___y_2759_ = v___f_2774_;
v___y_2760_ = v___y_2767_;
v___y_2761_ = v___x_2771_;
v_a_2762_ = v_a_2783_;
goto v___jp_2756_;
}
else
{
lean_object* v_a_2790_; lean_object* v___x_2792_; uint8_t v_isShared_2793_; uint8_t v_isSharedCheck_2797_; 
lean_dec(v_a_2783_);
lean_dec_ref(v___f_2774_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___y_2767_);
lean_dec(v_incrHeaderSaveFileName_x3f_2442_);
lean_dec(v_incrSaveFileName_x3f_2440_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v_a_2790_ = lean_ctor_get(v___x_2788_, 0);
v_isSharedCheck_2797_ = !lean_is_exclusive(v___x_2788_);
if (v_isSharedCheck_2797_ == 0)
{
v___x_2792_ = v___x_2788_;
v_isShared_2793_ = v_isSharedCheck_2797_;
goto v_resetjp_2791_;
}
else
{
lean_inc(v_a_2790_);
lean_dec(v___x_2788_);
v___x_2792_ = lean_box(0);
v_isShared_2793_ = v_isSharedCheck_2797_;
goto v_resetjp_2791_;
}
v_resetjp_2791_:
{
lean_object* v___x_2795_; 
if (v_isShared_2793_ == 0)
{
v___x_2795_ = v___x_2792_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v_a_2790_);
v___x_2795_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
return v___x_2795_;
}
}
}
}
else
{
lean_dec(v___x_2785_);
lean_dec_ref(v_initModIdxs_2780_);
v___y_2757_ = v___y_2765_;
v___y_2758_ = v___y_2765_;
v___y_2759_ = v___f_2774_;
v___y_2760_ = v___y_2767_;
v___y_2761_ = v___x_2771_;
v_a_2762_ = v_a_2783_;
goto v___jp_2756_;
}
}
else
{
lean_object* v_a_2798_; lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2805_; 
lean_dec_ref(v_initModIdxs_2780_);
lean_dec_ref(v___f_2774_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___y_2767_);
lean_dec(v_incrHeaderSaveFileName_x3f_2442_);
lean_dec(v_incrSaveFileName_x3f_2440_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v_a_2798_ = lean_ctor_get(v___x_2782_, 0);
v_isSharedCheck_2805_ = !lean_is_exclusive(v___x_2782_);
if (v_isSharedCheck_2805_ == 0)
{
v___x_2800_ = v___x_2782_;
v_isShared_2801_ = v_isSharedCheck_2805_;
goto v_resetjp_2799_;
}
else
{
lean_inc(v_a_2798_);
lean_dec(v___x_2782_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2805_;
goto v_resetjp_2799_;
}
v_resetjp_2799_:
{
lean_object* v___x_2803_; 
if (v_isShared_2801_ == 0)
{
v___x_2803_ = v___x_2800_;
goto v_reusejp_2802_;
}
else
{
lean_object* v_reuseFailAlloc_2804_; 
v_reuseFailAlloc_2804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2804_, 0, v_a_2798_);
v___x_2803_ = v_reuseFailAlloc_2804_;
goto v_reusejp_2802_;
}
v_reusejp_2802_:
{
return v___x_2803_;
}
}
}
}
else
{
lean_object* v_a_2806_; lean_object* v___x_2808_; uint8_t v_isShared_2809_; uint8_t v_isSharedCheck_2813_; 
lean_dec_ref(v___f_2774_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___y_2767_);
lean_dec(v_incrHeaderSaveFileName_x3f_2442_);
lean_dec(v_incrSaveFileName_x3f_2440_);
lean_dec(v_oleanFileName_x3f_2433_);
lean_dec(v_mainModuleName_2431_);
v_a_2806_ = lean_ctor_get(v___x_2777_, 0);
v_isSharedCheck_2813_ = !lean_is_exclusive(v___x_2777_);
if (v_isSharedCheck_2813_ == 0)
{
v___x_2808_ = v___x_2777_;
v_isShared_2809_ = v_isSharedCheck_2813_;
goto v_resetjp_2807_;
}
else
{
lean_inc(v_a_2806_);
lean_dec(v___x_2777_);
v___x_2808_ = lean_box(0);
v_isShared_2809_ = v_isSharedCheck_2813_;
goto v_resetjp_2807_;
}
v_resetjp_2807_:
{
lean_object* v___x_2811_; 
if (v_isShared_2809_ == 0)
{
v___x_2811_ = v___x_2808_;
goto v_reusejp_2810_;
}
else
{
lean_object* v_reuseFailAlloc_2812_; 
v_reuseFailAlloc_2812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2812_, 0, v_a_2806_);
v___x_2811_ = v_reuseFailAlloc_2812_;
goto v_reusejp_2810_;
}
v_reusejp_2810_:
{
return v___x_2811_;
}
}
}
}
else
{
lean_object* v___x_2775_; 
v___x_2775_ = lean_box(0);
v___y_2741_ = v___y_2765_;
v___y_2742_ = v___y_2765_;
v___y_2743_ = v___f_2774_;
v___y_2744_ = v___y_2767_;
v___y_2745_ = v___x_2771_;
v_a_2746_ = v___x_2775_;
goto v___jp_2740_;
}
}
v___jp_2814_:
{
uint8_t v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2815_ = 1;
v___x_2816_ = lean_string_utf8_byte_size(v_input_2428_);
v___x_2817_ = l_Lean_Parser_mkInputContext___redArg(v_input_2428_, v_fileName_2430_, v___x_2815_, v___x_2816_);
v___x_2818_ = l_Lean_internal_cmdlineSnapshots;
if (!lean_is_scalar(v_incrSaveFileName_x3f_2440_))
{
uint8_t v___x_2819_; 
v___x_2819_ = 0;
v___y_2765_ = v___x_2815_;
v___y_2766_ = v___x_2818_;
v___y_2767_ = v___x_2817_;
v___y_2768_ = v___x_2819_;
goto v___jp_2764_;
}
else
{
v___y_2765_ = v___x_2815_;
v___y_2766_ = v___x_2818_;
v___y_2767_ = v___x_2817_;
v___y_2768_ = v___x_2815_;
goto v___jp_2764_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runFrontend___boxed(lean_object* v_input_2825_, lean_object* v_opts_2826_, lean_object* v_fileName_2827_, lean_object* v_mainModuleName_2828_, lean_object* v_trustLevel_2829_, lean_object* v_oleanFileName_x3f_2830_, lean_object* v_ileanFileName_x3f_2831_, lean_object* v_jsonOutput_2832_, lean_object* v_errorOnKinds_2833_, lean_object* v_plugins_2834_, lean_object* v_printStats_2835_, lean_object* v_setup_x3f_2836_, lean_object* v_incrSaveFileName_x3f_2837_, lean_object* v_incrLoadFileName_x3f_2838_, lean_object* v_incrHeaderSaveFileName_x3f_2839_, lean_object* v_a_2840_){
_start:
{
uint32_t v_trustLevel_boxed_2841_; uint8_t v_jsonOutput_boxed_2842_; uint8_t v_printStats_boxed_2843_; lean_object* v_res_2844_; 
v_trustLevel_boxed_2841_ = lean_unbox_uint32(v_trustLevel_2829_);
lean_dec(v_trustLevel_2829_);
v_jsonOutput_boxed_2842_ = lean_unbox(v_jsonOutput_2832_);
v_printStats_boxed_2843_ = lean_unbox(v_printStats_2835_);
v_res_2844_ = l_Lean_Elab_runFrontend(v_input_2825_, v_opts_2826_, v_fileName_2827_, v_mainModuleName_2828_, v_trustLevel_boxed_2841_, v_oleanFileName_x3f_2830_, v_ileanFileName_x3f_2831_, v_jsonOutput_boxed_2842_, v_errorOnKinds_2833_, v_plugins_2834_, v_printStats_boxed_2843_, v_setup_x3f_2836_, v_incrSaveFileName_x3f_2837_, v_incrLoadFileName_x3f_2838_, v_incrHeaderSaveFileName_x3f_2839_);
lean_dec_ref(v_errorOnKinds_2833_);
lean_dec(v_ileanFileName_x3f_2831_);
return v_res_2844_;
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
