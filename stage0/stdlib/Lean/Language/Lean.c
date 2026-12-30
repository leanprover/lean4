// Lean compiler output
// Module: Lean.Language.Lean
// Imports: public import Lean.Language.Util public import Lean.Language.Lean.Types public import Lean.Language.Lean.Util public import Lean.Elab.Import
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
extern lean_object* l_Lean_firstFrontendMacroScope;
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Array_toPArray_x27___redArg(lean_object*);
lean_object* l_Lean_List_toPArray_x27___redArg(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_io_promise_new();
lean_object* l_IO_CancelToken_new();
lean_object* l_Lean_Syntax_unsetTrailing(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_IO_Promise_result_x21___redArg(lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* l_Lean_Language_Snapshot_transform(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
extern lean_object* l_Lean_Elab_instInhabitedInfoTree_default;
lean_object* l_Lean_Language_SnapshotTask_ReportingRange_ofOptionInheriting(lean_object*);
uint8_t l_Lean_Parser_isTerminalCommand(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(lean_object*);
lean_object* l_Lean_Elab_InfoState_substituteLazy(lean_object*);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_st_mk_ref(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Language_SnapshotTree_trace(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_MessageLog_empty;
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l_Lean_Language_SnapshotTree_waitAll(lean_object*);
lean_object* lean_io_bind_task(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_elabCommandTopLevel(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_runModuleLintersAsync(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Language_instImpl_00___x40_Lean_Language_Basic_3093936625____hygCtx___hyg_8_;
extern lean_object* l_Lean_internal_cmdlineSnapshots;
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
extern lean_object* l_Lean_Language_Snapshot_Diagnostics_empty;
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
uint8_t l_Lean_Elab_isAbortExceptionId(lean_object*);
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* l_Lean_Core_stderrAsMessages;
extern lean_object* l_ByteArray_empty;
lean_object* l_IO_FS_Stream_ofBuffer(lean_object*);
lean_object* lean_get_set_stdout(lean_object*);
lean_object* lean_get_set_stdin(lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* lean_get_set_stderr(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_InfoTree_format(lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_DeclNameGenerator_ofPrefix(lean_object*);
lean_object* l_Lean_Language_SnapshotTask_defaultReportingRange(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Language_instInhabitedDynamicSnapshot;
lean_object* l_Lean_Language_instInhabitedSnapshotTask_default___redArg(lean_object*);
lean_object* l_Lean_Language_SnapshotTask_finished___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Language_instInhabitedSnapshotTree_default;
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_Parser_instInhabitedModuleParserState_default;
lean_object* lean_io_as_task(lean_object*, lean_object*);
lean_object* l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Language_SnapshotTree_transform___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Language_SnapshotTask_cancelRec___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Parser_parseCommand(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_profileit(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_eqWithInfo(lean_object*, lean_object*);
lean_object* l_Lean_Language_SnapshotTask_get_x3f___redArg(lean_object*);
lean_object* l_Lean_Language_diagnosticsOfHeaderError(lean_object*, lean_object*);
extern lean_object* l_Lean_Language_instInhabitedSnapshotLeaf;
extern lean_object* l_Lean_Language_Lean_instToSnapshotTreeHeaderProcessedSnapshot;
lean_object* l_Lean_Language_SnapshotTask_bindIO___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Parser_parseHeader(lean_object*, lean_object*);
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_Elab_HeaderSyntax_startPos(lean_object*);
struct lean_results_1 l_Lean_Elab_processHeaderCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_getOptionDecls();
lean_object* l_Lean_Name_getRoot(lean_object*);
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_string_slice_to_nat(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_mkState(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler_output;
extern lean_object* l_Lean_trace_profiler_serve;
extern lean_object* l_Lean_instInhabitedTraceState_default;
lean_object* l_Lean_Language_SnapshotTask_ofIO___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Language_Lean_HeaderParsedSnapshot_processedResult(lean_object*);
lean_object* l_String_firstDiffPos(lean_object*, lean_object*);
lean_object* l_Lean_Language_SnapshotTask_get___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___closed__0 = (const lean_object*)&l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO = (const lean_object*)&l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___closed__0 = (const lean_object*)&l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg();
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_LeanProcessingM_run___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_LeanProcessingM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_LeanProcessingM_run(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_LeanProcessingM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Language_Lean_isBeforeEditPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_isBeforeEditPos___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__1_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__3 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Language"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__3_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(175, 210, 78, 119, 167, 98, 198, 170)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__5 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__5_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__5_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(66, 112, 34, 50, 214, 162, 204, 53)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(35, 57, 84, 103, 218, 237, 164, 234)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__7 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__7_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(110, 242, 18, 140, 130, 32, 167, 175)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__8 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__8_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(19, 205, 238, 85, 202, 45, 193, 251)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__9 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__9_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__9_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(126, 74, 26, 188, 17, 43, 130, 1)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__10 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__10_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "withHeaderExceptions"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__11 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__11_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__10_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(96, 234, 52, 36, 242, 101, 86, 247)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__12 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__12_value;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__2(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Language_Lean_setOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Language_Lean_setOption___closed__0 = (const lean_object*)&l_Lean_Language_Lean_setOption___closed__0_value;
static const lean_string_object l_Lean_Language_Lean_setOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Language_Lean_setOption___closed__1 = (const lean_object*)&l_Lean_Language_Lean_setOption___closed__1_value;
static const lean_string_object l_Lean_Language_Lean_setOption___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "invalid -D parameter, invalid configuration option '"};
static const lean_object* l_Lean_Language_Lean_setOption___closed__2 = (const lean_object*)&l_Lean_Language_Lean_setOption___closed__2_value;
static const lean_string_object l_Lean_Language_Lean_setOption___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "' value, it must be true/false"};
static const lean_object* l_Lean_Language_Lean_setOption___closed__3 = (const lean_object*)&l_Lean_Language_Lean_setOption___closed__3_value;
static const lean_string_object l_Lean_Language_Lean_setOption___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "' value, it must be a natural number"};
static const lean_object* l_Lean_Language_Lean_setOption___closed__4 = (const lean_object*)&l_Lean_Language_Lean_setOption___closed__4_value;
static const lean_string_object l_Lean_Language_Lean_setOption___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "invalid -D parameter, configuration option '"};
static const lean_object* l_Lean_Language_Lean_setOption___closed__5 = (const lean_object*)&l_Lean_Language_Lean_setOption___closed__5_value;
static const lean_string_object l_Lean_Language_Lean_setOption___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "' cannot be set in the command line, use set_option command"};
static const lean_object* l_Lean_Language_Lean_setOption___closed__6 = (const lean_object*)&l_Lean_Language_Lean_setOption___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Language_Lean_setOption(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_setOption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_reparseOptions_spec__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "weak"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(63, 5, 49, 232, 223, 147, 119, 138)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "invalid -D parameter, unknown configuration option '"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__2_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "'\n\nIf the option is defined in a library, use '-D"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__3_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "' to set it conditionally"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Language_Lean_reparseOptions(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_reparseOptions___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__0 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declModifiers"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__2 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 165, 146, 53, 36, 89, 7, 202)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__0_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "experimental"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__0_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__0_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__1_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__1_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__1_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__2_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__0_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(201, 138, 38, 81, 136, 39, 83, 32)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__2_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__2_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__1_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(93, 242, 21, 84, 145, 94, 84, 207)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__2_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__2_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__3_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "no-op, deprecated"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__3_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__3_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__4_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__3_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__4_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__4_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(91, 167, 200, 3, 29, 231, 56, 85)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(102, 222, 85, 59, 197, 113, 89, 237)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__0_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(24, 94, 31, 95, 17, 215, 109, 107)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__1_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(216, 160, 244, 111, 154, 6, 107, 146)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_experimental_module;
static const lean_string_object l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "import"};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__0_value;
static const lean_ctor_object l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(237, 201, 190, 222, 246, 15, 232, 234)}};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__1_value;
static const lean_array_object l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__2 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__2_value;
static lean_once_cell_t l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_import"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__3 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__3_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__3_value),LEAN_SCALAR_PTR_LITERAL(225, 157, 171, 65, 170, 18, 92, 252)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__4 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__4_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__5 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__5_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "header"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__6 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__6_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__6_value),LEAN_SCALAR_PTR_LITERAL(12, 104, 192, 143, 94, 68, 237, 67)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__7 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0 = (const lean_object*)&l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception: "};
static const lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0;
static const lean_string_object l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Init.Data.String.Basic"};
static const lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__1 = (const lean_object*)&l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__1_value;
static const lean_string_object l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "String.fromUTF8!"};
static const lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__2 = (const lean_object*)&l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__2_value;
static const lean_string_object l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid UTF-8 string"};
static const lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__3 = (const lean_object*)&l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__3_value;
static lean_once_cell_t l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4;
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "process"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__10_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 7, 72, 70, 238, 145, 97, 14)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__1_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doElab"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__2 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__2_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__1_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__2_value),LEAN_SCALAR_PTR_LITERAL(184, 73, 34, 28, 214, 248, 188, 54)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__3 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__3_value;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__5(lean_object*);
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__0 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__0_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "info"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__1_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(237, 108, 214, 181, 226, 69, 54, 12)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2_value;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__1_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3_value;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_SnapshotTree_transform___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__0 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__0_value;
static const lean_closure_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__1_value;
static const lean_closure_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__2 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__2_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "snapshotTree"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__0_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 136, 72, 78, 187, 126, 217, 153)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__1_value;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "parseCmd"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3;
static const lean_array_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4_value;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8___boxed(lean_object**);
static const lean_closure_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__6 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__6_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "parsing"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__7 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "processHeader"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Import"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(36, 108, 229, 135, 237, 231, 134, 26)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "importing"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__3_value)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4_value)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "parseHeader"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__1_value),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(152, 110, 119, 15, 255, 246, 245, 53)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_waitForFinalCmdState_x3f_goCmd(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_waitForFinalCmdState_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Language_Lean_truncateToHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "truncateToHeader"};
static const lean_object* l_Lean_Language_Lean_truncateToHeader___closed__0 = (const lean_object*)&l_Lean_Language_Lean_truncateToHeader___closed__0_value;
static const lean_ctor_object l_Lean_Language_Lean_truncateToHeader___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Language_Lean_truncateToHeader___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Language_Lean_truncateToHeader___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(91, 167, 200, 3, 29, 231, 56, 85)}};
static const lean_ctor_object l_Lean_Language_Lean_truncateToHeader___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Language_Lean_truncateToHeader___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(102, 222, 85, 59, 197, 113, 89, 237)}};
static const lean_ctor_object l_Lean_Language_Lean_truncateToHeader___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Language_Lean_truncateToHeader___closed__1_value_aux_2),((lean_object*)&l_Lean_Language_Lean_truncateToHeader___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 193, 8, 11, 35, 111, 210, 68)}};
static const lean_object* l_Lean_Language_Lean_truncateToHeader___closed__1 = (const lean_object*)&l_Lean_Language_Lean_truncateToHeader___closed__1_value;
static lean_once_cell_t l_Lean_Language_Lean_truncateToHeader___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Language_Lean_truncateToHeader___closed__2;
static lean_once_cell_t l_Lean_Language_Lean_truncateToHeader___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Language_Lean_truncateToHeader___closed__3;
static lean_once_cell_t l_Lean_Language_Lean_truncateToHeader___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Language_Lean_truncateToHeader___closed__4;
LEAN_EXPORT lean_object* l_Lean_Language_Lean_truncateToHeader(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0(lean_object* v_00_u03b1_1_, lean_object* v_act_2_, lean_object* v_ctx_3_){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_apply_2(v_act_2_, v_ctx_3_, lean_box(0));
v_tag_6_ = 0;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0___boxed(lean_object* v_00_u03b1_7_, lean_object* v_act_8_, lean_object* v_ctx_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0(v_00_u03b1_7_, v_act_8_, v_ctx_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___lam__0(lean_object* v_00_u03b1_14_, lean_object* v_act_15_, lean_object* v_ctx_16_){
_start:
{
lean_object* v_toProcessingContext_17_; lean_object* v___x_18_; 
v_toProcessingContext_17_ = lean_ctor_get(v_ctx_16_, 0);
lean_inc_ref(v_toProcessingContext_17_);
lean_dec_ref(v_ctx_16_);
v___x_18_ = lean_apply_1(v_act_15_, v_toProcessingContext_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg(){
_start:
{
lean_object* v___f_21_; 
v___f_21_ = ((lean_object*)(l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___closed__0));
return v___f_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___boxed(lean_object* v___dummy_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg();
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT(lean_object* v_m_24_){
_start:
{
lean_object* v___f_25_; 
v___f_25_ = ((lean_object*)(l_Lean_Language_Lean_instMonadLiftProcessingTLeanProcessingT___redArg___closed__0));
return v___f_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_LeanProcessingM_run___redArg(lean_object* v_act_26_, lean_object* v_oldInputCtx_x3f_27_, lean_object* v_a_28_){
_start:
{
lean_object* v___y_31_; 
if (!lean_is_scalar(v_oldInputCtx_x3f_27_))
{
lean_object* v_val_35_; lean_object* v___x_37_; uint8_t v_isShared_38_; uint8_t v_isSharedCheck_45_; 
v_val_35_ = lean_ctor_get(v_oldInputCtx_x3f_27_, 0);
v_isSharedCheck_45_ = !lean_is_exclusive(v_oldInputCtx_x3f_27_);
if (v_isSharedCheck_45_ == 0)
{
v___x_37_ = v_oldInputCtx_x3f_27_;
v_isShared_38_ = v_isSharedCheck_45_;
goto v_resetjp_36_;
}
else
{
lean_inc(v_val_35_);
lean_dec(v_oldInputCtx_x3f_27_);
v___x_37_ = lean_box(0);
v_isShared_38_ = v_isSharedCheck_45_;
goto v_resetjp_36_;
}
v_resetjp_36_:
{
lean_object* v_inputString_39_; lean_object* v_inputString_40_; lean_object* v___x_41_; lean_object* v___x_43_; 
v_inputString_39_ = lean_ctor_get(v_val_35_, 0);
lean_inc_ref(v_inputString_39_);
lean_dec(v_val_35_);
v_inputString_40_ = lean_ctor_get(v_a_28_, 0);
v___x_41_ = l_String_firstDiffPos(v_inputString_39_, v_inputString_40_);
lean_dec_ref(v_inputString_39_);
if (v_isShared_38_ == 0)
{
lean_ctor_set(v___x_37_, 0, v___x_41_);
v___x_43_ = v___x_37_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v___x_41_);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
v___y_31_ = v___x_43_;
goto v___jp_30_;
}
}
}
else
{
lean_object* v___x_34_; 
v___x_34_ = lean_box(0);
v___y_31_ = v___x_34_;
goto v___jp_30_;
}
v___jp_30_:
{
lean_object* v___x_32_; lean_object* v___x_33_; 
lean_inc_ref(v_a_28_);
v___x_32_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_32_, 0, v_a_28_);
lean_ctor_set(v___x_32_, 1, v___y_31_);
v___x_33_ = lean_apply_2(v_act_26_, v___x_32_, lean_box(0));
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_LeanProcessingM_run___redArg___boxed(lean_object* v_act_46_, lean_object* v_oldInputCtx_x3f_47_, lean_object* v_a_48_, lean_object* v_a_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v_act_46_, v_oldInputCtx_x3f_47_, v_a_48_);
lean_dec_ref(v_a_48_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_LeanProcessingM_run(lean_object* v_00_u03b1_51_, lean_object* v_act_52_, lean_object* v_oldInputCtx_x3f_53_, lean_object* v_a_54_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v_act_52_, v_oldInputCtx_x3f_53_, v_a_54_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_LeanProcessingM_run___boxed(lean_object* v_00_u03b1_57_, lean_object* v_act_58_, lean_object* v_oldInputCtx_x3f_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_Language_Lean_LeanProcessingM_run(v_00_u03b1_57_, v_act_58_, v_oldInputCtx_x3f_59_, v_a_60_);
lean_dec_ref(v_a_60_);
return v_res_62_;
}
}
LEAN_EXPORT uint8_t l_Lean_Language_Lean_isBeforeEditPos(lean_object* v_pos_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_firstDiffPos_x3f_66_; 
v_firstDiffPos_x3f_66_ = lean_ctor_get(v_a_64_, 1);
if (!lean_is_scalar(v_firstDiffPos_x3f_66_))
{
lean_object* v_val_68_; uint8_t v___x_69_; 
v_val_68_ = lean_ctor_get(v_firstDiffPos_x3f_66_, 0);
v___x_69_ = lean_nat_dec_lt(v_pos_63_, v_val_68_);
return v___x_69_;
}
else
{
uint8_t v___x_67_; 
v___x_67_ = 0;
return v___x_67_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_isBeforeEditPos___boxed(lean_object* v_pos_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
uint8_t v_res_73_; lean_object* v_r_74_; 
v_res_73_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_70_, v_a_71_);
lean_dec_ref(v_a_71_);
lean_dec(v_pos_70_);
v_r_74_ = lean_box(v_res_73_);
return v_r_74_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13(void){
_start:
{
uint8_t v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_106_ = 1;
v___x_107_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__12));
v___x_108_ = l_Lean_Name_toString(v___x_107_, v___x_106_);
return v___x_108_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_109_ = lean_unsigned_to_nat(32u);
v___x_110_ = lean_mk_empty_array_with_capacity(v___x_109_);
v___x_111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
return v___x_111_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15(void){
_start:
{
size_t v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_112_ = ((size_t)5ULL);
v___x_113_ = lean_unsigned_to_nat(0u);
v___x_114_ = lean_unsigned_to_nat(32u);
v___x_115_ = lean_mk_empty_array_with_capacity(v___x_114_);
v___x_116_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_117_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_117_, 0, v___x_116_);
lean_ctor_set(v___x_117_, 1, v___x_115_);
lean_ctor_set(v___x_117_, 2, v___x_113_);
lean_ctor_set(v___x_117_, 3, v___x_113_);
lean_ctor_set_usize(v___x_117_, 4, v___x_112_);
return v___x_117_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16(void){
_start:
{
lean_object* v___x_118_; uint64_t v___x_119_; lean_object* v___x_120_; 
v___x_118_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15);
v___x_119_ = 0ULL;
v___x_120_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_120_, 0, v___x_118_);
lean_ctor_set_uint64(v___x_120_, sizeof(void*)*1, v___x_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(lean_object* v_ex_121_, lean_object* v_act_122_, lean_object* v_a_123_){
_start:
{
lean_object* v___x_125_; 
lean_inc_ref(v_a_123_);
v___x_125_ = lean_apply_2(v_act_122_, v_a_123_, lean_box(0));
if (lean_ptr_tag(v___x_125_) == 0)
{
lean_object* v_a_126_; 
lean_dec(v_ex_121_);
v_a_126_ = lean_ctor_get(v___x_125_, 0);
lean_inc(v_a_126_);
lean_dec_ref_known(v___x_125_, 1);
return v_a_126_;
}
else
{
lean_object* v_a_127_; lean_object* v_toProcessingContext_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v_a_127_ = lean_ctor_get(v___x_125_, 0);
lean_inc(v_a_127_);
lean_dec_ref_known(v___x_125_, 1);
v_toProcessingContext_128_ = lean_ctor_get(v_a_123_, 0);
v___x_129_ = lean_io_error_to_string(v_a_127_);
v___x_130_ = l_Lean_Language_diagnosticsOfHeaderError(v___x_129_, v_toProcessingContext_128_);
v___x_131_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13);
v___x_132_ = lean_box(0);
v___x_133_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_134_ = 0;
v___x_135_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_135_, 0, v___x_131_);
lean_ctor_set(v___x_135_, 1, v___x_130_);
lean_ctor_set(v___x_135_, 2, v___x_132_);
lean_ctor_set(v___x_135_, 3, v___x_133_);
lean_ctor_set_uint8(v___x_135_, sizeof(void*)*4, v___x_134_);
v___x_136_ = lean_apply_1(v_ex_121_, v___x_135_);
return v___x_136_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___boxed(lean_object* v_ex_137_, lean_object* v_act_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(v_ex_137_, v_act_138_, v_a_139_);
lean_dec_ref(v_a_139_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions(lean_object* v_00_u03b1_142_, lean_object* v_ex_143_, lean_object* v_act_144_, lean_object* v_a_145_){
_start:
{
lean_object* v___x_147_; 
v___x_147_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(v_ex_143_, v_act_144_, v_a_145_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___boxed(lean_object* v_00_u03b1_148_, lean_object* v_ex_149_, lean_object* v_act_150_, lean_object* v_a_151_, lean_object* v_a_152_){
_start:
{
lean_object* v_res_153_; 
v_res_153_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions(v_00_u03b1_148_, v_ex_149_, v_act_150_, v_a_151_);
lean_dec_ref(v_a_151_);
return v_res_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(lean_object* v_o_157_, lean_object* v_k_158_, uint8_t v_v_159_){
_start:
{
lean_object* v_map_160_; uint8_t v_hasTrace_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_175_; 
v_map_160_ = lean_ctor_get(v_o_157_, 0);
v_hasTrace_161_ = lean_ctor_get_uint8(v_o_157_, sizeof(void*)*1);
v_isSharedCheck_175_ = !lean_is_exclusive(v_o_157_);
if (v_isSharedCheck_175_ == 0)
{
v___x_163_ = v_o_157_;
v_isShared_164_ = v_isSharedCheck_175_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_map_160_);
lean_dec(v_o_157_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_175_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_165_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_165_, 0, v_v_159_);
lean_inc(v_k_158_);
v___x_166_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_158_, v___x_165_, v_map_160_);
if (v_hasTrace_161_ == 0)
{
lean_object* v___x_167_; uint8_t v___x_168_; lean_object* v___x_170_; 
v___x_167_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_168_ = l_Lean_Name_isPrefixOf(v___x_167_, v_k_158_);
lean_dec(v_k_158_);
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 0, v___x_166_);
v___x_170_ = v___x_163_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v___x_166_);
v___x_170_ = v_reuseFailAlloc_171_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_ctor_set_uint8(v___x_170_, sizeof(void*)*1, v___x_168_);
return v___x_170_;
}
}
else
{
lean_object* v___x_173_; 
lean_dec(v_k_158_);
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 0, v___x_166_);
v___x_173_ = v___x_163_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_166_);
lean_ctor_set_uint8(v_reuseFailAlloc_174_, sizeof(void*)*1, v_hasTrace_161_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___boxed(lean_object* v_o_176_, lean_object* v_k_177_, lean_object* v_v_178_){
_start:
{
uint8_t v_v_boxed_179_; lean_object* v_res_180_; 
v_v_boxed_179_ = lean_unbox(v_v_178_);
v_res_180_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(v_o_176_, v_k_177_, v_v_boxed_179_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__1(lean_object* v_o_181_, lean_object* v_k_182_, lean_object* v_v_183_){
_start:
{
lean_object* v_map_184_; uint8_t v_hasTrace_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_199_; 
v_map_184_ = lean_ctor_get(v_o_181_, 0);
v_hasTrace_185_ = lean_ctor_get_uint8(v_o_181_, sizeof(void*)*1);
v_isSharedCheck_199_ = !lean_is_exclusive(v_o_181_);
if (v_isSharedCheck_199_ == 0)
{
v___x_187_ = v_o_181_;
v_isShared_188_ = v_isSharedCheck_199_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_map_184_);
lean_dec(v_o_181_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_199_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_189_, 0, v_v_183_);
lean_inc(v_k_182_);
v___x_190_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_182_, v___x_189_, v_map_184_);
if (v_hasTrace_185_ == 0)
{
lean_object* v___x_191_; uint8_t v___x_192_; lean_object* v___x_194_; 
v___x_191_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_192_ = l_Lean_Name_isPrefixOf(v___x_191_, v_k_182_);
lean_dec(v_k_182_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 0, v___x_190_);
v___x_194_ = v___x_187_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v___x_190_);
v___x_194_ = v_reuseFailAlloc_195_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
lean_ctor_set_uint8(v___x_194_, sizeof(void*)*1, v___x_192_);
return v___x_194_;
}
}
else
{
lean_object* v___x_197_; 
lean_dec(v_k_182_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 0, v___x_190_);
v___x_197_ = v___x_187_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v___x_190_);
lean_ctor_set_uint8(v_reuseFailAlloc_198_, sizeof(void*)*1, v_hasTrace_185_);
v___x_197_ = v_reuseFailAlloc_198_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
return v___x_197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__2(lean_object* v_o_200_, lean_object* v_k_201_, lean_object* v_v_202_){
_start:
{
lean_object* v_map_203_; uint8_t v_hasTrace_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_218_; 
v_map_203_ = lean_ctor_get(v_o_200_, 0);
v_hasTrace_204_ = lean_ctor_get_uint8(v_o_200_, sizeof(void*)*1);
v_isSharedCheck_218_ = !lean_is_exclusive(v_o_200_);
if (v_isSharedCheck_218_ == 0)
{
v___x_206_ = v_o_200_;
v_isShared_207_ = v_isSharedCheck_218_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_map_203_);
lean_dec(v_o_200_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_218_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_208_, 0, v_v_202_);
lean_inc(v_k_201_);
v___x_209_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_201_, v___x_208_, v_map_203_);
if (v_hasTrace_204_ == 0)
{
lean_object* v___x_210_; uint8_t v___x_211_; lean_object* v___x_213_; 
v___x_210_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_211_ = l_Lean_Name_isPrefixOf(v___x_210_, v_k_201_);
lean_dec(v_k_201_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 0, v___x_209_);
v___x_213_ = v___x_206_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_209_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_ctor_set_uint8(v___x_213_, sizeof(void*)*1, v___x_211_);
return v___x_213_;
}
}
else
{
lean_object* v___x_216_; 
lean_dec(v_k_201_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 0, v___x_209_);
v___x_216_ = v___x_206_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_209_);
lean_ctor_set_uint8(v_reuseFailAlloc_217_, sizeof(void*)*1, v_hasTrace_204_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Language_Lean_setOption(lean_object* v_opts_226_, lean_object* v_decl_227_, lean_object* v_name_228_, lean_object* v_val_229_){
_start:
{
lean_object* v_defValue_231_; 
v_defValue_231_ = lean_ctor_get(v_decl_227_, 2);
lean_inc_ref(v_defValue_231_);
lean_dec_ref(v_decl_227_);
switch(lean_ptr_tag(v_defValue_231_))
{
case 1:
{
lean_object* v___x_232_; uint8_t v___x_233_; 
lean_dec_ref_known(v_defValue_231_, 0);
v___x_232_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__0));
v___x_233_ = lean_string_dec_eq(v_val_229_, v___x_232_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; uint8_t v___x_235_; 
v___x_234_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__1));
v___x_235_ = lean_string_dec_eq(v_val_229_, v___x_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v_tag_241_; 
lean_dec(v_name_228_);
lean_dec_ref(v_opts_226_);
v___x_236_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__2));
v___x_237_ = lean_string_append(v___x_236_, v_val_229_);
lean_dec_ref(v_val_229_);
v___x_238_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__3));
v___x_239_ = lean_string_append(v___x_237_, v___x_238_);
v___x_240_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_240_, 0, v___x_239_);
v_tag_241_ = 1;
struct lean_results_1 _res = {v___x_240_, v_tag_241_};
return _res;
}
else
{
lean_object* v___x_242_; uint8_t v_tag_243_; 
lean_dec_ref(v_val_229_);
v___x_242_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(v_opts_226_, v_name_228_, v___x_233_);
v_tag_243_ = 0;
struct lean_results_1 _res = {v___x_242_, v_tag_243_};
return _res;
}
}
else
{
lean_object* v___x_244_; uint8_t v_tag_245_; 
lean_dec_ref(v_val_229_);
v___x_244_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(v_opts_226_, v_name_228_, v___x_233_);
v_tag_245_ = 0;
struct lean_results_1 _res = {v___x_244_, v_tag_245_};
return _res;
}
}
case 3:
{
lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_264_; 
v_isSharedCheck_264_ = !lean_is_exclusive(v_defValue_231_);
if (v_isSharedCheck_264_ == 0)
{
lean_object* v_unused_265_; 
v_unused_265_ = lean_ctor_get(v_defValue_231_, 0);
lean_dec(v_unused_265_);
v___x_247_ = v_defValue_231_;
v_isShared_248_ = v_isSharedCheck_264_;
goto v_resetjp_246_;
}
else
{
lean_dec(v_defValue_231_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_264_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_249_ = lean_unsigned_to_nat(0u);
v___x_250_ = lean_string_utf8_byte_size(v_val_229_);
lean_inc_ref(v_val_229_);
v___x_251_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_251_, 0, v_val_229_);
lean_ctor_set(v___x_251_, 1, v___x_249_);
lean_ctor_set(v___x_251_, 2, v___x_250_);
v___x_252_ = lean_string_slice_to_nat(v___x_251_);
if (lean_obj_tag(v___x_252_) == 1)
{
lean_object* v_val_253_; lean_object* v___x_254_; uint8_t v_tag_255_; 
lean_del_object(v___x_247_);
lean_dec_ref(v_val_229_);
v_val_253_ = lean_ctor_get(v___x_252_, 0);
lean_inc(v_val_253_);
lean_dec_ref_known(v___x_252_, 1);
v___x_254_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__1(v_opts_226_, v_name_228_, v_val_253_);
v_tag_255_ = 0;
struct lean_results_1 _res = {v___x_254_, v_tag_255_};
return _res;
}
else
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_261_; 
lean_dec(v___x_252_);
lean_dec(v_name_228_);
lean_dec_ref(v_opts_226_);
v___x_256_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__2));
v___x_257_ = lean_string_append(v___x_256_, v_val_229_);
lean_dec_ref(v_val_229_);
v___x_258_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__4));
v___x_259_ = lean_string_append(v___x_257_, v___x_258_);
if (v_isShared_248_ == 0)
{
lean_ctor_set_tag(v___x_247_, 18);
lean_ctor_set(v___x_247_, 0, v___x_259_);
v___x_261_ = v___x_247_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_259_);
v___x_261_ = v_reuseFailAlloc_263_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
uint8_t v_tag_262_; 
v_tag_262_ = 1;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
}
}
}
}
case 0:
{
lean_object* v___x_266_; uint8_t v_tag_267_; 
lean_dec_ref_known(v_defValue_231_, 1);
v___x_266_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__2(v_opts_226_, v_name_228_, v_val_229_);
v_tag_267_ = 0;
struct lean_results_1 _res = {v___x_266_, v_tag_267_};
return _res;
}
default: 
{
lean_object* v___x_268_; uint8_t v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v_tag_275_; 
lean_dec_ref(v_defValue_231_);
lean_dec_ref(v_val_229_);
lean_dec_ref(v_opts_226_);
v___x_268_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__5));
v___x_269_ = 1;
v___x_270_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_228_, v___x_269_);
v___x_271_ = lean_string_append(v___x_268_, v___x_270_);
lean_dec_ref(v___x_270_);
v___x_272_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__6));
v___x_273_ = lean_string_append(v___x_271_, v___x_272_);
v___x_274_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
v_tag_275_ = 1;
struct lean_results_1 _res = {v___x_274_, v_tag_275_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_setOption___boxed(lean_object* v_opts_276_, lean_object* v_decl_277_, lean_object* v_name_278_, lean_object* v_val_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_res_281_; 
{
struct lean_results_1 _res = l_Lean_Language_Lean_setOption(v_opts_276_, v_decl_277_, v_name_278_, v_val_279_);
v_res_281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_281_, 0, _res.v0);
}
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_reparseOptions_spec__0(lean_object* v_o_282_, lean_object* v_k_283_, lean_object* v_v_284_){
_start:
{
lean_object* v_map_285_; uint8_t v_hasTrace_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_299_; 
v_map_285_ = lean_ctor_get(v_o_282_, 0);
v_hasTrace_286_ = lean_ctor_get_uint8(v_o_282_, sizeof(void*)*1);
v_isSharedCheck_299_ = !lean_is_exclusive(v_o_282_);
if (v_isSharedCheck_299_ == 0)
{
v___x_288_ = v_o_282_;
v_isShared_289_ = v_isSharedCheck_299_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_map_285_);
lean_dec(v_o_282_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_299_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_290_; 
lean_inc(v_k_283_);
v___x_290_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_283_, v_v_284_, v_map_285_);
if (v_hasTrace_286_ == 0)
{
lean_object* v___x_291_; uint8_t v___x_292_; lean_object* v___x_294_; 
v___x_291_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_292_ = l_Lean_Name_isPrefixOf(v___x_291_, v_k_283_);
lean_dec(v_k_283_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 0, v___x_290_);
v___x_294_ = v___x_288_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v___x_290_);
v___x_294_ = v_reuseFailAlloc_295_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
lean_ctor_set_uint8(v___x_294_, sizeof(void*)*1, v___x_292_);
return v___x_294_;
}
}
else
{
lean_object* v___x_297_; 
lean_dec(v_k_283_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 0, v___x_290_);
v___x_297_ = v___x_288_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_290_);
lean_ctor_set_uint8(v_reuseFailAlloc_298_, sizeof(void*)*1, v_hasTrace_286_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
return v___x_297_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(lean_object* v_a_306_, lean_object* v_init_307_, lean_object* v_x_308_){
_start:
{
if (!lean_is_scalar(v_x_308_))
{
lean_object* v_k_310_; lean_object* v_v_311_; lean_object* v_l_312_; lean_object* v_r_313_; lean_object* v___y_314_; uint8_t v___y_315_; 
v_k_310_ = lean_ctor_get(v_x_308_, 1);
lean_inc(v_k_310_);
v_v_311_ = lean_ctor_get(v_x_308_, 2);
lean_inc(v_v_311_);
v_l_312_ = lean_ctor_get(v_x_308_, 3);
lean_inc(v_l_312_);
v_r_313_ = lean_ctor_get(v_x_308_, 4);
lean_inc(v_r_313_);
lean_dec_ref_known(v_x_308_, 5);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(v_a_306_, v_init_307_, v_l_312_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
if (v___y_315_ == 0)
{
lean_object* v_a_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_353_; 
v_a_316_ = lean_ctor_get(v___y_314_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v___y_314_);
if (v_isSharedCheck_353_ == 0)
{
v___x_318_ = v___y_314_;
v_isShared_319_ = v_isSharedCheck_353_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_a_316_);
lean_dec(v___y_314_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_353_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_320_ = l_Lean_Name_getRoot(v_k_310_);
v___x_321_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__1));
v___x_322_ = lean_box(0);
v___x_323_ = l_Lean_Name_replacePrefix(v_k_310_, v___x_321_, v___x_322_);
v___x_324_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_306_, v___x_323_);
if (lean_obj_tag(v___x_324_) == 1)
{
lean_dec(v___x_320_);
lean_del_object(v___x_318_);
if (lean_obj_tag(v_v_311_) == 0)
{
lean_object* v_val_325_; lean_object* v_v_326_; lean_object* v___y_327_; uint8_t v___y_328_; 
v_val_325_ = lean_ctor_get(v___x_324_, 0);
lean_inc(v_val_325_);
lean_dec_ref_known(v___x_324_, 1);
v_v_326_ = lean_ctor_get(v_v_311_, 0);
lean_inc_ref(v_v_326_);
lean_dec_ref_known(v_v_311_, 1);
{
struct lean_results_1 _res = l_Lean_Language_Lean_setOption(v_a_316_, v_val_325_, v___x_323_, v_v_326_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
if (v___y_328_ == 0)
{
v_init_307_ = v___y_327_;
v_x_308_ = v_r_313_;
goto _start;
}
else
{
uint8_t v_tag_331_; 
lean_dec(v_r_313_);
v_tag_331_ = 1;
struct lean_results_1 _res = {v___y_327_, v_tag_331_};
return _res;
}
}
else
{
lean_object* v___x_332_; 
lean_dec_ref_known(v___x_324_, 1);
v___x_332_ = l_Lean_Options_set___at___00Lean_Language_Lean_reparseOptions_spec__0(v_a_316_, v___x_323_, v_v_311_);
v_init_307_ = v___x_332_;
v_x_308_ = v_r_313_;
goto _start;
}
}
else
{
uint8_t v___x_335_; 
lean_dec(v___x_324_);
lean_dec(v_v_311_);
v___x_335_ = lean_name_eq(v___x_320_, v___x_321_);
lean_dec(v___x_320_);
if (v___x_335_ == 0)
{
lean_object* v___x_336_; uint8_t v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_348_; 
lean_dec(v_a_316_);
lean_dec(v_r_313_);
v___x_336_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__2));
v___x_337_ = 1;
lean_inc(v___x_323_);
v___x_338_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_323_, v___x_337_);
v___x_339_ = lean_string_append(v___x_336_, v___x_338_);
lean_dec_ref(v___x_338_);
v___x_340_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__3));
v___x_341_ = lean_string_append(v___x_339_, v___x_340_);
v___x_342_ = l_Lean_Name_append(v___x_321_, v___x_323_);
v___x_343_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_342_, v___x_337_);
v___x_344_ = lean_string_append(v___x_341_, v___x_343_);
lean_dec_ref(v___x_343_);
v___x_345_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__4));
v___x_346_ = lean_string_append(v___x_344_, v___x_345_);
if (v_isShared_319_ == 0)
{
lean_ctor_set_tag(v___x_318_, 18);
lean_ctor_set(v___x_318_, 0, v___x_346_);
v___x_348_ = v___x_318_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_346_);
v___x_348_ = v_reuseFailAlloc_350_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
uint8_t v_tag_349_; 
v_tag_349_ = 1;
struct lean_results_1 _res = {v___x_348_, v_tag_349_};
return _res;
}
}
else
{
lean_dec(v___x_323_);
lean_del_object(v___x_318_);
v_init_307_ = v_a_316_;
v_x_308_ = v_r_313_;
goto _start;
}
}
}
}
else
{
lean_dec(v_r_313_);
lean_dec(v_v_311_);
lean_dec(v_k_310_);
struct lean_results_1 _res = {v___y_314_, v___y_315_};
return _res;
}
}
else
{
lean_object* v___x_354_; uint8_t v_tag_355_; 
v___x_354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_354_, 0, v_init_307_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v___x_354_, v_tag_355_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___boxed(lean_object* v_a_356_, lean_object* v_init_357_, lean_object* v_x_358_, lean_object* v___y_359_){
_start:
{
lean_object* v_res_360_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(v_a_356_, v_init_357_, v_x_358_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec(v_a_356_);
return v_res_360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Language_Lean_reparseOptions(lean_object* v_opts_361_){
_start:
{
lean_object* v_opts_x27_363_; lean_object* v___y_364_; uint8_t v___y_365_; 
v_opts_x27_363_ = l_Lean_Options_empty;
{
struct lean_results_1 _res = l_Lean_getOptionDecls();
v___y_364_ = _res.v0;
v___y_365_ = _res.v1;
}
if (v___y_365_ == 0)
{
lean_object* v_map_366_; lean_object* v___y_367_; uint8_t v___y_368_; 
v_map_366_ = lean_ctor_get(v_opts_361_, 0);
lean_inc(v_map_366_);
lean_dec_ref(v_opts_361_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(v___y_364_, v_opts_x27_363_, v_map_366_);
v___y_367_ = _res.v0;
v___y_368_ = _res.v1;
}
lean_dec(v___y_364_);
if (v___y_368_ == 0)
{
lean_object* v_a_369_; uint8_t v_tag_370_; 
v_a_369_ = lean_ctor_get(v___y_367_, 0);
lean_inc(v_a_369_);
lean_dec(v___y_367_);
v_tag_370_ = 0;
struct lean_results_1 _res = {v_a_369_, v_tag_370_};
return _res;
}
else
{
uint8_t v_tag_371_; 
v_tag_371_ = 1;
struct lean_results_1 _res = {v___y_367_, v_tag_371_};
return _res;
}
}
else
{
uint8_t v_tag_372_; 
lean_dec_ref(v_opts_361_);
v_tag_372_ = 1;
struct lean_results_1 _res = {v___y_364_, v_tag_372_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_reparseOptions___boxed(lean_object* v_opts_373_, lean_object* v_a_374_){
_start:
{
lean_object* v_res_375_; 
{
struct lean_results_1 _res = l_Lean_Language_Lean_reparseOptions(v_opts_373_);
v_res_375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_375_, 0, _res.v0);
}
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(lean_object* v_stx_384_){
_start:
{
lean_object* v_stx_386_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; uint8_t v___x_392_; 
v___x_389_ = lean_unsigned_to_nat(0u);
v___x_390_ = l_Lean_Syntax_getArg(v_stx_384_, v___x_389_);
v___x_391_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3));
v___x_392_ = l_Lean_Syntax_isOfKind(v___x_390_, v___x_391_);
if (v___x_392_ == 0)
{
v_stx_386_ = v_stx_384_;
goto v___jp_385_;
}
else
{
lean_object* v___x_393_; lean_object* v_stx_394_; 
v___x_393_ = lean_unsigned_to_nat(1u);
v_stx_394_ = l_Lean_Syntax_getArg(v_stx_384_, v___x_393_);
lean_dec(v_stx_384_);
v_stx_386_ = v_stx_394_;
goto v___jp_385_;
}
v___jp_385_:
{
uint8_t v___x_387_; lean_object* v___x_388_; 
v___x_387_ = 0;
v___x_388_ = l_Lean_Syntax_getPos_x3f(v_stx_386_, v___x_387_);
lean_dec(v_stx_386_);
return v___x_388_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(lean_object* v_name_395_, lean_object* v_decl_396_, lean_object* v_ref_397_){
_start:
{
lean_object* v_defValue_399_; lean_object* v_descr_400_; lean_object* v_deprecation_x3f_401_; lean_object* v___x_402_; uint8_t v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v_defValue_399_ = lean_ctor_get(v_decl_396_, 0);
v_descr_400_ = lean_ctor_get(v_decl_396_, 1);
v_deprecation_x3f_401_ = lean_ctor_get(v_decl_396_, 2);
v___x_402_ = lean_alloc_ctor(1, 0, 1);
v___x_403_ = lean_unbox(v_defValue_399_);
lean_ctor_set_uint8(v___x_402_, 0, v___x_403_);
lean_inc(v_deprecation_x3f_401_);
lean_inc_ref(v_descr_400_);
lean_inc_n(v_name_395_, 2);
v___x_404_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_404_, 0, v_name_395_);
lean_ctor_set(v___x_404_, 1, v_ref_397_);
lean_ctor_set(v___x_404_, 2, v___x_402_);
lean_ctor_set(v___x_404_, 3, v_descr_400_);
lean_ctor_set(v___x_404_, 4, v_deprecation_x3f_401_);
v___x_405_ = lean_register_option(v_name_395_, v___x_404_);
if (lean_ptr_tag(v___x_405_) == 0)
{
lean_object* v___x_406_; uint8_t v_tag_407_; 
lean_dec_ref_known(v___x_405_, 1);
lean_inc(v_defValue_399_);
v___x_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_406_, 0, v_name_395_);
lean_ctor_set(v___x_406_, 1, v_defValue_399_);
v_tag_407_ = 0;
struct lean_results_1 _res = {v___x_406_, v_tag_407_};
return _res;
}
else
{
lean_object* v_a_408_; uint8_t v_tag_409_; 
lean_dec(v_name_395_);
v_a_408_ = lean_ctor_get(v___x_405_, 0);
lean_inc(v_a_408_);
lean_dec_ref_known(v___x_405_, 1);
v_tag_409_ = 1;
struct lean_results_1 _res = {v_a_408_, v_tag_409_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_410_, lean_object* v_decl_411_, lean_object* v_ref_412_, lean_object* v_a_413_){
_start:
{
lean_object* v_res_414_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(v_name_410_, v_decl_411_, v_ref_412_);
v_res_414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_414_, 0, _res.v0);
}
lean_dec_ref(v_decl_411_);
return v_res_414_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_432_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__2_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_));
v___x_433_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__4_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_));
v___x_434_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(v___x_432_, v___x_433_, v___x_434_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4____boxed(lean_object* v_a_437_){
_start:
{
lean_object* v_res_438_; 
{
struct lean_results_1 _res = l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_();
v_res_438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_438_, 0, _res.v0);
}
return v_res_438_;
}
}
static lean_object* _init_l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3(void){
_start:
{
lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_444_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__2));
v___x_445_ = l_Lean_Array_toPArray_x27___redArg(v___x_444_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0(lean_object* v_a_446_, lean_object* v_a_447_){
_start:
{
if (!lean_is_scalar(v_a_446_))
{
lean_object* v_head_449_; lean_object* v_tail_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_463_; 
v_head_449_ = lean_ctor_get(v_a_446_, 0);
v_tail_450_ = lean_ctor_get(v_a_446_, 1);
v_isSharedCheck_463_ = !lean_is_exclusive(v_a_446_);
if (v_isSharedCheck_463_ == 0)
{
v___x_452_ = v_a_446_;
v_isShared_453_ = v_isSharedCheck_463_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_tail_450_);
lean_inc(v_head_449_);
lean_dec(v_a_446_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_463_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_460_; 
v___x_454_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__1));
v___x_455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_455_, 0, v___x_454_);
lean_ctor_set(v___x_455_, 1, v_head_449_);
v___x_456_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_456_, 0, v___x_455_);
v___x_457_ = lean_obj_once(&l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3, &l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3_once, _init_l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3);
v___x_458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_458_, 0, v___x_456_);
lean_ctor_set(v___x_458_, 1, v___x_457_);
if (v_isShared_453_ == 0)
{
lean_ctor_set(v___x_452_, 1, v_a_447_);
lean_ctor_set(v___x_452_, 0, v___x_458_);
v___x_460_ = v___x_452_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v___x_458_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v_a_447_);
v___x_460_ = v_reuseFailAlloc_462_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
v_a_446_ = v_tail_450_;
v_a_447_ = v___x_460_;
goto _start;
}
}
}
else
{
lean_object* v___x_448_; 
v___x_448_ = l_List_reverse___redArg(v_a_447_);
return v___x_448_;
}
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0(void){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_464_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1(void){
_start:
{
lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_465_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
return v___x_466_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2(void){
_start:
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_467_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1);
v___x_468_ = lean_unsigned_to_nat(0u);
v___x_469_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_469_, 0, v___x_468_);
lean_ctor_set(v___x_469_, 1, v___x_468_);
lean_ctor_set(v___x_469_, 2, v___x_468_);
lean_ctor_set(v___x_469_, 3, v___x_468_);
lean_ctor_set(v___x_469_, 4, v___x_467_);
lean_ctor_set(v___x_469_, 5, v___x_467_);
lean_ctor_set(v___x_469_, 6, v___x_467_);
lean_ctor_set(v___x_469_, 7, v___x_467_);
lean_ctor_set(v___x_469_, 8, v___x_467_);
lean_ctor_set(v___x_469_, 9, v___x_467_);
lean_ctor_set(v___x_469_, 10, v___x_467_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(lean_object* v_env_479_, lean_object* v_fileMap_480_, lean_object* v_stx_481_){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_482_ = lean_box(0);
v___x_483_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2);
v___x_484_ = l_Lean_Options_empty;
v___x_485_ = lean_box(0);
v___x_486_ = lean_box(0);
v___x_487_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__5));
v___x_488_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_488_, 0, v_env_479_);
lean_ctor_set(v___x_488_, 1, v___x_482_);
lean_ctor_set(v___x_488_, 2, v_fileMap_480_);
lean_ctor_set(v___x_488_, 3, v___x_483_);
lean_ctor_set(v___x_488_, 4, v___x_484_);
lean_ctor_set(v___x_488_, 5, v___x_485_);
lean_ctor_set(v___x_488_, 6, v___x_486_);
lean_ctor_set(v___x_488_, 7, v___x_487_);
v___x_489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_489_, 0, v___x_488_);
v___x_490_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__7));
lean_inc(v_stx_481_);
v___x_491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_491_, 0, v___x_490_);
lean_ctor_set(v___x_491_, 1, v_stx_481_);
v___x_492_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_492_, 0, v___x_491_);
v___x_493_ = lean_unsigned_to_nat(2u);
v___x_494_ = l_Lean_Syntax_getArg(v_stx_481_, v___x_493_);
lean_dec(v_stx_481_);
v___x_495_ = l_Lean_Syntax_getArgs(v___x_494_);
lean_dec(v___x_494_);
v___x_496_ = lean_array_to_list(v___x_495_);
v___x_497_ = l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0(v___x_496_, v___x_486_);
v___x_498_ = l_Lean_List_toPArray_x27___redArg(v___x_497_);
v___x_499_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_499_, 0, v___x_492_);
lean_ctor_set(v___x_499_, 1, v___x_498_);
v___x_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_500_, 0, v___x_489_);
lean_ctor_set(v___x_500_, 1, v___x_499_);
return v___x_500_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_501_ = lean_unsigned_to_nat(32u);
v___x_502_ = lean_mk_empty_array_with_capacity(v___x_501_);
v___x_503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
return v___x_503_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_504_ = ((size_t)5ULL);
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = lean_unsigned_to_nat(32u);
v___x_507_ = lean_mk_empty_array_with_capacity(v___x_506_);
v___x_508_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0);
v___x_509_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_509_, 0, v___x_508_);
lean_ctor_set(v___x_509_, 1, v___x_507_);
lean_ctor_set(v___x_509_, 2, v___x_505_);
lean_ctor_set(v___x_509_, 3, v___x_505_);
lean_ctor_set_usize(v___x_509_, 4, v___x_504_);
return v___x_509_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(lean_object* v___y_510_){
_start:
{
lean_object* v___x_512_; lean_object* v_infoState_513_; lean_object* v_trees_514_; lean_object* v___x_515_; lean_object* v_infoState_516_; lean_object* v_env_517_; lean_object* v_messages_518_; lean_object* v_scopes_519_; lean_object* v_usedQuotCtxts_520_; lean_object* v_nextMacroScope_521_; lean_object* v_maxRecDepth_522_; lean_object* v_ngen_523_; lean_object* v_auxDeclNGen_524_; lean_object* v_traceState_525_; lean_object* v_snapshotTasks_526_; lean_object* v_prevLinterStates_527_; lean_object* v_codeQualityEntryTasks_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_549_; 
v___x_512_ = lean_st_ref_get(v___y_510_);
v_infoState_513_ = lean_ctor_get(v___x_512_, 8);
lean_inc_ref(v_infoState_513_);
lean_dec(v___x_512_);
v_trees_514_ = lean_ctor_get(v_infoState_513_, 2);
lean_inc_ref(v_trees_514_);
lean_dec_ref(v_infoState_513_);
v___x_515_ = lean_st_ref_take(v___y_510_);
v_infoState_516_ = lean_ctor_get(v___x_515_, 8);
v_env_517_ = lean_ctor_get(v___x_515_, 0);
v_messages_518_ = lean_ctor_get(v___x_515_, 1);
v_scopes_519_ = lean_ctor_get(v___x_515_, 2);
v_usedQuotCtxts_520_ = lean_ctor_get(v___x_515_, 3);
v_nextMacroScope_521_ = lean_ctor_get(v___x_515_, 4);
v_maxRecDepth_522_ = lean_ctor_get(v___x_515_, 5);
v_ngen_523_ = lean_ctor_get(v___x_515_, 6);
v_auxDeclNGen_524_ = lean_ctor_get(v___x_515_, 7);
v_traceState_525_ = lean_ctor_get(v___x_515_, 9);
v_snapshotTasks_526_ = lean_ctor_get(v___x_515_, 10);
v_prevLinterStates_527_ = lean_ctor_get(v___x_515_, 11);
v_codeQualityEntryTasks_528_ = lean_ctor_get(v___x_515_, 12);
v_isSharedCheck_549_ = !lean_is_exclusive(v___x_515_);
if (v_isSharedCheck_549_ == 0)
{
v___x_530_ = v___x_515_;
v_isShared_531_ = v_isSharedCheck_549_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_codeQualityEntryTasks_528_);
lean_inc(v_prevLinterStates_527_);
lean_inc(v_snapshotTasks_526_);
lean_inc(v_traceState_525_);
lean_inc(v_infoState_516_);
lean_inc(v_auxDeclNGen_524_);
lean_inc(v_ngen_523_);
lean_inc(v_maxRecDepth_522_);
lean_inc(v_nextMacroScope_521_);
lean_inc(v_usedQuotCtxts_520_);
lean_inc(v_scopes_519_);
lean_inc(v_messages_518_);
lean_inc(v_env_517_);
lean_dec(v___x_515_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_549_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
uint8_t v_enabled_532_; lean_object* v_assignment_533_; lean_object* v_lazyAssignment_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_547_; 
v_enabled_532_ = lean_ctor_get_uint8(v_infoState_516_, sizeof(void*)*3);
v_assignment_533_ = lean_ctor_get(v_infoState_516_, 0);
v_lazyAssignment_534_ = lean_ctor_get(v_infoState_516_, 1);
v_isSharedCheck_547_ = !lean_is_exclusive(v_infoState_516_);
if (v_isSharedCheck_547_ == 0)
{
lean_object* v_unused_548_; 
v_unused_548_ = lean_ctor_get(v_infoState_516_, 2);
lean_dec(v_unused_548_);
v___x_536_ = v_infoState_516_;
v_isShared_537_ = v_isSharedCheck_547_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_lazyAssignment_534_);
lean_inc(v_assignment_533_);
lean_dec(v_infoState_516_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_547_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v___x_538_; lean_object* v___x_540_; 
v___x_538_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1);
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 2, v___x_538_);
v___x_540_ = v___x_536_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_assignment_533_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v_lazyAssignment_534_);
lean_ctor_set(v_reuseFailAlloc_546_, 2, v___x_538_);
lean_ctor_set_uint8(v_reuseFailAlloc_546_, sizeof(void*)*3, v_enabled_532_);
v___x_540_ = v_reuseFailAlloc_546_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
lean_object* v___x_542_; 
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 8, v___x_540_);
v___x_542_ = v___x_530_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v_env_517_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v_messages_518_);
lean_ctor_set(v_reuseFailAlloc_545_, 2, v_scopes_519_);
lean_ctor_set(v_reuseFailAlloc_545_, 3, v_usedQuotCtxts_520_);
lean_ctor_set(v_reuseFailAlloc_545_, 4, v_nextMacroScope_521_);
lean_ctor_set(v_reuseFailAlloc_545_, 5, v_maxRecDepth_522_);
lean_ctor_set(v_reuseFailAlloc_545_, 6, v_ngen_523_);
lean_ctor_set(v_reuseFailAlloc_545_, 7, v_auxDeclNGen_524_);
lean_ctor_set(v_reuseFailAlloc_545_, 8, v___x_540_);
lean_ctor_set(v_reuseFailAlloc_545_, 9, v_traceState_525_);
lean_ctor_set(v_reuseFailAlloc_545_, 10, v_snapshotTasks_526_);
lean_ctor_set(v_reuseFailAlloc_545_, 11, v_prevLinterStates_527_);
lean_ctor_set(v_reuseFailAlloc_545_, 12, v_codeQualityEntryTasks_528_);
v___x_542_ = v_reuseFailAlloc_545_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
lean_object* v___x_543_; uint8_t v_tag_544_; 
v___x_543_ = lean_st_ref_put(v___y_510_, v___x_542_);
v_tag_544_ = 0;
struct lean_results_1 _res = {v_trees_514_, v_tag_544_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___boxed(lean_object* v___y_550_, lean_object* v___y_551_){
_start:
{
lean_object* v_res_552_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(v___y_550_);
v_res_552_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_552_, 0, _res.v0);
}
lean_dec(v___y_550_);
return v_res_552_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0(lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(v___y_554_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___boxed(lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0(v___y_558_, v___y_559_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
return v_res_561_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(lean_object* v_opts_562_, lean_object* v_opt_563_){
_start:
{
lean_object* v_name_564_; lean_object* v_defValue_565_; lean_object* v_map_566_; lean_object* v___x_567_; 
v_name_564_ = lean_ctor_get(v_opt_563_, 0);
v_defValue_565_ = lean_ctor_get(v_opt_563_, 1);
v_map_566_ = lean_ctor_get(v_opts_562_, 0);
v___x_567_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_566_, v_name_564_);
if (!lean_is_scalar(v___x_567_))
{
lean_object* v_val_569_; 
v_val_569_ = lean_ctor_get(v___x_567_, 0);
lean_inc(v_val_569_);
lean_dec_ref_known(v___x_567_, 1);
if (lean_obj_tag(v_val_569_) == 1)
{
uint8_t v_v_570_; 
v_v_570_ = lean_ctor_get_uint8(v_val_569_, 0);
lean_dec_ref_known(v_val_569_, 0);
return v_v_570_;
}
else
{
uint8_t v___x_571_; 
lean_dec(v_val_569_);
v___x_571_ = lean_unbox(v_defValue_565_);
return v___x_571_;
}
}
else
{
uint8_t v___x_568_; 
v___x_568_ = lean_unbox(v_defValue_565_);
return v___x_568_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1___boxed(lean_object* v_opts_572_, lean_object* v_opt_573_){
_start:
{
uint8_t v_res_574_; lean_object* v_r_575_; 
v_res_574_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_572_, v_opt_573_);
lean_dec_ref(v_opt_573_);
lean_dec_ref(v_opts_572_);
v_r_575_ = lean_box(v_res_574_);
return v_r_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0(lean_object* v_val_578_, lean_object* v___y_579_){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_580_ = l_Lean_Language_Snapshot_transform(v_val_578_, v___y_579_);
v___x_581_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
v___x_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_582_, 0, v___x_580_);
lean_ctor_set(v___x_582_, 1, v___x_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___boxed(lean_object* v_val_583_, lean_object* v___y_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0(v_val_583_, v___y_584_);
lean_dec_ref(v___y_584_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4(lean_object* v_inst_586_, lean_object* v_val_587_){
_start:
{
lean_object* v___f_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
lean_inc_ref(v_val_587_);
v___f_588_ = lean_alloc_closure((void*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___boxed), 2, 1);
lean_closure_set(v___f_588_, 0, v_val_587_);
v___x_589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_589_, 0, v_inst_586_);
lean_ctor_set(v___x_589_, 1, v_val_587_);
v___x_590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_589_);
lean_ctor_set(v___x_590_, 1, v___f_588_);
return v___x_590_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0(lean_object* v_stx_591_, lean_object* v_revCmds_592_, lean_object* v___y_593_, lean_object* v___y_594_){
_start:
{
lean_object* v___y_596_; uint8_t v___y_597_; lean_object* v___y_598_; uint8_t v___y_599_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(v___y_594_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
lean_dec(v___y_596_);
lean_inc(v_stx_591_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabCommandTopLevel(v_stx_591_, v___y_593_, v___y_594_);
v___y_598_ = _res.v0;
v___y_599_ = _res.v1;
}
if (v___y_599_ == 0)
{
uint8_t v___x_600_; 
lean_dec(v___y_598_);
v___x_600_ = l_Lean_Parser_isTerminalCommand(v_stx_591_);
if (v___x_600_ == 0)
{
lean_object* v___x_601_; uint8_t v_tag_602_; 
lean_dec(v_revCmds_592_);
v___x_601_ = lean_box(0);
v_tag_602_ = 0;
struct lean_results_1 _res = {v___x_601_, v_tag_602_};
return _res;
}
else
{
lean_object* v___x_603_; lean_object* v___x_604_; 
v___x_603_ = l_List_reverse___redArg(v_revCmds_592_);
v___x_604_ = lean_array_mk(v___x_603_);
return l_Lean_Elab_Command_runModuleLintersAsync(v___x_604_, v___y_593_, v___y_594_);
}
}
else
{
lean_dec(v_revCmds_592_);
lean_dec(v_stx_591_);
struct lean_results_1 _res = {v___y_598_, v___y_599_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0___boxed(lean_object* v_stx_607_, lean_object* v_revCmds_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_){
_start:
{
lean_object* v_res_612_; 
{
struct lean_results_1 _res = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0(v_stx_607_, v_revCmds_608_, v___y_609_, v___y_610_);
v_res_612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_612_, 0, _res.v0);
}
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
return v_res_612_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_613_ = lean_unsigned_to_nat(32u);
v___x_614_ = lean_mk_empty_array_with_capacity(v___x_613_);
v___x_615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_615_, 0, v___x_614_);
return v___x_615_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1(void){
_start:
{
size_t v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_616_ = ((size_t)5ULL);
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = lean_unsigned_to_nat(32u);
v___x_619_ = lean_mk_empty_array_with_capacity(v___x_618_);
v___x_620_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0);
v___x_621_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_621_, 0, v___x_620_);
lean_ctor_set(v___x_621_, 1, v___x_619_);
lean_ctor_set(v___x_621_, 2, v___x_617_);
lean_ctor_set(v___x_621_, 3, v___x_617_);
lean_ctor_set_usize(v___x_621_, 4, v___x_616_);
return v___x_621_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_622_ = lean_box(1);
v___x_623_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1);
v___x_624_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1);
v___x_625_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_625_, 0, v___x_624_);
lean_ctor_set(v___x_625_, 1, v___x_623_);
lean_ctor_set(v___x_625_, 2, v___x_622_);
return v___x_625_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(lean_object* v_msgData_626_, lean_object* v___y_627_){
_start:
{
lean_object* v___x_629_; lean_object* v_env_630_; uint8_t v___x_631_; lean_object* v_env_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v_scopes_635_; lean_object* v___x_636_; lean_object* v_opts_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; uint8_t v_tag_642_; 
v___x_629_ = lean_st_ref_get(v___y_627_);
v_env_630_ = lean_ctor_get(v___x_629_, 0);
lean_inc_ref(v_env_630_);
lean_dec(v___x_629_);
v___x_631_ = 0;
v_env_632_ = l_Lean_Environment_setRecordingDeps(v_env_630_, v___x_631_);
v___x_633_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_634_ = lean_st_ref_get(v___y_627_);
v_scopes_635_ = lean_ctor_get(v___x_634_, 2);
lean_inc(v_scopes_635_);
lean_dec(v___x_634_);
v___x_636_ = l_List_head_x21___redArg(v___x_633_, v_scopes_635_);
lean_dec(v_scopes_635_);
v_opts_637_ = lean_ctor_get(v___x_636_, 1);
lean_inc_ref(v_opts_637_);
lean_dec(v___x_636_);
v___x_638_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2);
v___x_639_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2);
v___x_640_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_640_, 0, v_env_632_);
lean_ctor_set(v___x_640_, 1, v___x_638_);
lean_ctor_set(v___x_640_, 2, v___x_639_);
lean_ctor_set(v___x_640_, 3, v_opts_637_);
v___x_641_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_641_, 0, v___x_640_);
lean_ctor_set(v___x_641_, 1, v_msgData_626_);
v_tag_642_ = 0;
struct lean_results_1 _res = {v___x_641_, v_tag_642_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___boxed(lean_object* v_msgData_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_res_646_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(v_msgData_643_, v___y_644_);
v_res_646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_646_, 0, _res.v0);
}
lean_dec(v___y_644_);
return v_res_646_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0(uint8_t v_suppressElabErrors_647_, lean_object* v_x_648_){
_start:
{
if (lean_obj_tag(v_x_648_) == 1)
{
lean_object* v_pre_649_; 
v_pre_649_ = lean_ctor_get(v_x_648_, 0);
if (lean_obj_tag(v_pre_649_) == 0)
{
lean_object* v_str_650_; lean_object* v___x_651_; uint8_t v___x_652_; 
v_str_650_ = lean_ctor_get(v_x_648_, 1);
v___x_651_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__0));
v___x_652_ = lean_string_dec_eq(v_str_650_, v___x_651_);
if (v___x_652_ == 0)
{
return v___x_652_;
}
else
{
return v_suppressElabErrors_647_;
}
}
else
{
uint8_t v___x_653_; 
v___x_653_ = 0;
return v___x_653_;
}
}
else
{
uint8_t v___x_654_; 
v___x_654_ = 0;
return v___x_654_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0___boxed(lean_object* v_suppressElabErrors_655_, lean_object* v_x_656_){
_start:
{
uint8_t v_suppressElabErrors_boxed_657_; uint8_t v_res_658_; lean_object* v_r_659_; 
v_suppressElabErrors_boxed_657_ = lean_unbox(v_suppressElabErrors_655_);
v_res_658_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0(v_suppressElabErrors_boxed_657_, v_x_656_);
lean_dec(v_x_656_);
v_r_659_ = lean_box(v_res_658_);
return v_r_659_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(lean_object* v_ref_661_, lean_object* v_msgData_662_, uint8_t v_severity_663_, uint8_t v_isSilent_664_, lean_object* v___y_665_, lean_object* v___y_666_){
_start:
{
uint8_t v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; lean_object* v___y_674_; uint8_t v___y_675_; lean_object* v___y_676_; lean_object* v___y_714_; uint8_t v___y_715_; uint8_t v___y_716_; lean_object* v___y_717_; uint8_t v___y_734_; lean_object* v___y_735_; uint8_t v___y_736_; lean_object* v___y_737_; uint8_t v___y_741_; uint8_t v___y_742_; uint8_t v___x_750_; uint8_t v___y_752_; uint8_t v___x_762_; 
v___x_750_ = 2;
v___x_762_ = l_Lean_instBEqMessageSeverity_beq(v_severity_663_, v___x_750_);
if (v___x_762_ == 0)
{
v___y_752_ = v___x_762_;
goto v___jp_751_;
}
else
{
uint8_t v___x_763_; 
lean_inc_ref(v_msgData_662_);
v___x_763_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_662_);
if (v___x_763_ == 0)
{
v___y_752_ = v___x_763_;
goto v___jp_751_;
}
else
{
lean_object* v___x_764_; uint8_t v_tag_765_; 
lean_dec_ref(v_msgData_662_);
v___x_764_ = lean_box(0);
v_tag_765_ = 0;
struct lean_results_1 _res = {v___x_764_, v_tag_765_};
return _res;
}
}
v___jp_668_:
{
lean_object* v___y_677_; uint8_t v___y_678_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_676_);
v___y_677_ = _res.v0;
v___y_678_ = _res.v1;
}
if (v___y_678_ == 0)
{
lean_object* v_currNamespace_679_; lean_object* v___y_680_; uint8_t v___y_681_; 
v_currNamespace_679_ = lean_ctor_get(v___y_677_, 2);
lean_inc(v_currNamespace_679_);
lean_dec(v___y_677_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_676_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
lean_object* v_openDecls_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v_env_687_; lean_object* v_messages_688_; lean_object* v_scopes_689_; lean_object* v_usedQuotCtxts_690_; lean_object* v_nextMacroScope_691_; lean_object* v_maxRecDepth_692_; lean_object* v_ngen_693_; lean_object* v_auxDeclNGen_694_; lean_object* v_infoState_695_; lean_object* v_traceState_696_; lean_object* v_snapshotTasks_697_; lean_object* v_prevLinterStates_698_; lean_object* v_codeQualityEntryTasks_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_710_; 
v_openDecls_682_ = lean_ctor_get(v___y_680_, 3);
lean_inc(v_openDecls_682_);
lean_dec(v___y_680_);
v___x_683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_683_, 0, v_currNamespace_679_);
lean_ctor_set(v___x_683_, 1, v_openDecls_682_);
v___x_684_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_684_, 0, v___x_683_);
lean_ctor_set(v___x_684_, 1, v___y_670_);
lean_inc_ref(v___y_672_);
lean_inc_ref(v___y_674_);
v___x_685_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_685_, 0, v___y_674_);
lean_ctor_set(v___x_685_, 1, v___y_671_);
lean_ctor_set(v___x_685_, 2, v___y_673_);
lean_ctor_set(v___x_685_, 3, v___y_672_);
lean_ctor_set(v___x_685_, 4, v___x_684_);
lean_ctor_set_uint8(v___x_685_, sizeof(void*)*5, v___y_669_);
lean_ctor_set_uint8(v___x_685_, sizeof(void*)*5 + 1, v___y_675_);
lean_ctor_set_uint8(v___x_685_, sizeof(void*)*5 + 2, v_isSilent_664_);
v___x_686_ = lean_st_ref_take(v___y_676_);
v_env_687_ = lean_ctor_get(v___x_686_, 0);
v_messages_688_ = lean_ctor_get(v___x_686_, 1);
v_scopes_689_ = lean_ctor_get(v___x_686_, 2);
v_usedQuotCtxts_690_ = lean_ctor_get(v___x_686_, 3);
v_nextMacroScope_691_ = lean_ctor_get(v___x_686_, 4);
v_maxRecDepth_692_ = lean_ctor_get(v___x_686_, 5);
v_ngen_693_ = lean_ctor_get(v___x_686_, 6);
v_auxDeclNGen_694_ = lean_ctor_get(v___x_686_, 7);
v_infoState_695_ = lean_ctor_get(v___x_686_, 8);
v_traceState_696_ = lean_ctor_get(v___x_686_, 9);
v_snapshotTasks_697_ = lean_ctor_get(v___x_686_, 10);
v_prevLinterStates_698_ = lean_ctor_get(v___x_686_, 11);
v_codeQualityEntryTasks_699_ = lean_ctor_get(v___x_686_, 12);
v_isSharedCheck_710_ = !lean_is_exclusive(v___x_686_);
if (v_isSharedCheck_710_ == 0)
{
v___x_701_ = v___x_686_;
v_isShared_702_ = v_isSharedCheck_710_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_codeQualityEntryTasks_699_);
lean_inc(v_prevLinterStates_698_);
lean_inc(v_snapshotTasks_697_);
lean_inc(v_traceState_696_);
lean_inc(v_infoState_695_);
lean_inc(v_auxDeclNGen_694_);
lean_inc(v_ngen_693_);
lean_inc(v_maxRecDepth_692_);
lean_inc(v_nextMacroScope_691_);
lean_inc(v_usedQuotCtxts_690_);
lean_inc(v_scopes_689_);
lean_inc(v_messages_688_);
lean_inc(v_env_687_);
lean_dec(v___x_686_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_710_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_706_; 
v___x_703_ = lean_box(0);
v___x_704_ = l_Lean_MessageLog_add(v___x_685_, v_messages_688_);
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 1, v___x_704_);
v___x_706_ = v___x_701_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_env_687_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v___x_704_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v_scopes_689_);
lean_ctor_set(v_reuseFailAlloc_709_, 3, v_usedQuotCtxts_690_);
lean_ctor_set(v_reuseFailAlloc_709_, 4, v_nextMacroScope_691_);
lean_ctor_set(v_reuseFailAlloc_709_, 5, v_maxRecDepth_692_);
lean_ctor_set(v_reuseFailAlloc_709_, 6, v_ngen_693_);
lean_ctor_set(v_reuseFailAlloc_709_, 7, v_auxDeclNGen_694_);
lean_ctor_set(v_reuseFailAlloc_709_, 8, v_infoState_695_);
lean_ctor_set(v_reuseFailAlloc_709_, 9, v_traceState_696_);
lean_ctor_set(v_reuseFailAlloc_709_, 10, v_snapshotTasks_697_);
lean_ctor_set(v_reuseFailAlloc_709_, 11, v_prevLinterStates_698_);
lean_ctor_set(v_reuseFailAlloc_709_, 12, v_codeQualityEntryTasks_699_);
v___x_706_ = v_reuseFailAlloc_709_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
lean_object* v___x_707_; uint8_t v_tag_708_; 
v___x_707_ = lean_st_ref_put(v___y_676_, v___x_706_);
v_tag_708_ = 0;
struct lean_results_1 _res = {v___x_703_, v_tag_708_};
return _res;
}
}
}
else
{
uint8_t v_tag_711_; 
lean_dec(v_currNamespace_679_);
lean_dec(v___y_673_);
lean_dec_ref(v___y_671_);
lean_dec_ref(v___y_670_);
v_tag_711_ = 1;
struct lean_results_1 _res = {v___y_680_, v_tag_711_};
return _res;
}
}
else
{
uint8_t v_tag_712_; 
lean_dec(v___y_673_);
lean_dec_ref(v___y_671_);
lean_dec_ref(v___y_670_);
v_tag_712_ = 1;
struct lean_results_1 _res = {v___y_677_, v_tag_712_};
return _res;
}
}
v___jp_713_:
{
lean_object* v_fileName_718_; lean_object* v_fileMap_719_; uint8_t v_suppressElabErrors_720_; lean_object* v___x_721_; lean_object* v___f_722_; lean_object* v___x_723_; lean_object* v___y_724_; uint8_t v___y_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; 
v_fileName_718_ = lean_ctor_get(v___y_665_, 0);
v_fileMap_719_ = lean_ctor_get(v___y_665_, 1);
v_suppressElabErrors_720_ = lean_ctor_get_uint8(v___y_665_, sizeof(void*)*10);
v___x_721_ = lean_box(v_suppressElabErrors_720_);
v___f_722_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0___boxed), 2, 1);
lean_closure_set(v___f_722_, 0, v___x_721_);
v___x_723_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_662_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(v___x_723_, v___y_666_);
v___y_724_ = _res.v0;
v___y_725_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_719_, 2);
v___x_726_ = l_Lean_FileMap_toPosition(v_fileMap_719_, v___y_714_);
lean_dec(v___y_714_);
v___x_727_ = l_Lean_FileMap_toPosition(v_fileMap_719_, v___y_717_);
lean_dec(v___y_717_);
v___x_728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_728_, 0, v___x_727_);
v___x_729_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
if (v_suppressElabErrors_720_ == 0)
{
lean_dec_ref(v___f_722_);
v___y_669_ = v___y_715_;
v___y_670_ = v___y_724_;
v___y_671_ = v___x_726_;
v___y_672_ = v___x_729_;
v___y_673_ = v___x_728_;
v___y_674_ = v_fileName_718_;
v___y_675_ = v___y_716_;
v___y_676_ = v___y_666_;
goto v___jp_668_;
}
else
{
uint8_t v___x_730_; 
lean_inc(v___y_724_);
v___x_730_ = l_Lean_MessageData_hasTag(v___f_722_, v___y_724_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; uint8_t v_tag_732_; 
lean_dec_ref_known(v___x_728_, 1);
lean_dec_ref(v___x_726_);
lean_dec(v___y_724_);
v___x_731_ = lean_box(0);
v_tag_732_ = 0;
struct lean_results_1 _res = {v___x_731_, v_tag_732_};
return _res;
}
else
{
v___y_669_ = v___y_715_;
v___y_670_ = v___y_724_;
v___y_671_ = v___x_726_;
v___y_672_ = v___x_729_;
v___y_673_ = v___x_728_;
v___y_674_ = v_fileName_718_;
v___y_675_ = v___y_716_;
v___y_676_ = v___y_666_;
goto v___jp_668_;
}
}
}
v___jp_733_:
{
lean_object* v___x_738_; 
v___x_738_ = l_Lean_Syntax_getTailPos_x3f(v___y_735_, v___y_734_);
lean_dec(v___y_735_);
if (!lean_is_scalar(v___x_738_))
{
lean_object* v_val_739_; 
v_val_739_ = lean_ctor_get(v___x_738_, 0);
lean_inc(v_val_739_);
lean_dec_ref_known(v___x_738_, 1);
v___y_714_ = v___y_737_;
v___y_715_ = v___y_734_;
v___y_716_ = v___y_736_;
v___y_717_ = v_val_739_;
goto v___jp_713_;
}
else
{
lean_inc(v___y_737_);
v___y_714_ = v___y_737_;
v___y_715_ = v___y_734_;
v___y_716_ = v___y_736_;
v___y_717_ = v___y_737_;
goto v___jp_713_;
}
}
v___jp_740_:
{
lean_object* v___y_743_; uint8_t v___y_744_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_665_);
v___y_743_ = _res.v0;
v___y_744_ = _res.v1;
}
if (v___y_744_ == 0)
{
lean_object* v_ref_745_; lean_object* v___x_746_; 
v_ref_745_ = l_Lean_replaceRef(v_ref_661_, v___y_743_);
lean_dec(v___y_743_);
v___x_746_ = l_Lean_Syntax_getPos_x3f(v_ref_745_, v___y_741_);
if (!lean_is_scalar(v___x_746_))
{
lean_object* v_val_748_; 
v_val_748_ = lean_ctor_get(v___x_746_, 0);
lean_inc(v_val_748_);
lean_dec_ref_known(v___x_746_, 1);
v___y_734_ = v___y_741_;
v___y_735_ = v_ref_745_;
v___y_736_ = v___y_742_;
v___y_737_ = v_val_748_;
goto v___jp_733_;
}
else
{
lean_object* v___x_747_; 
v___x_747_ = lean_unsigned_to_nat(0u);
v___y_734_ = v___y_741_;
v___y_735_ = v_ref_745_;
v___y_736_ = v___y_742_;
v___y_737_ = v___x_747_;
goto v___jp_733_;
}
}
else
{
uint8_t v_tag_749_; 
lean_dec_ref(v_msgData_662_);
v_tag_749_ = 1;
struct lean_results_1 _res = {v___y_743_, v_tag_749_};
return _res;
}
}
v___jp_751_:
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v_scopes_755_; lean_object* v___x_756_; lean_object* v_opts_757_; uint8_t v___x_758_; uint8_t v___x_759_; 
v___x_753_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_754_ = lean_st_ref_get(v___y_666_);
v_scopes_755_ = lean_ctor_get(v___x_754_, 2);
lean_inc(v_scopes_755_);
lean_dec(v___x_754_);
v___x_756_ = l_List_head_x21___redArg(v___x_753_, v_scopes_755_);
lean_dec(v_scopes_755_);
v_opts_757_ = lean_ctor_get(v___x_756_, 1);
lean_inc_ref(v_opts_757_);
lean_dec(v___x_756_);
v___x_758_ = 1;
v___x_759_ = l_Lean_instBEqMessageSeverity_beq(v_severity_663_, v___x_758_);
if (v___x_759_ == 0)
{
lean_dec_ref(v_opts_757_);
v___y_741_ = v___y_752_;
v___y_742_ = v_severity_663_;
goto v___jp_740_;
}
else
{
lean_object* v___x_760_; uint8_t v___x_761_; 
v___x_760_ = l_Lean_warningAsError;
v___x_761_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_757_, v___x_760_);
lean_dec_ref(v_opts_757_);
if (v___x_761_ == 0)
{
v___y_741_ = v___y_752_;
v___y_742_ = v_severity_663_;
goto v___jp_740_;
}
else
{
v___y_741_ = v___y_752_;
v___y_742_ = v___x_750_;
goto v___jp_740_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___boxed(lean_object* v_ref_766_, lean_object* v_msgData_767_, lean_object* v_severity_768_, lean_object* v_isSilent_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
uint8_t v_severity_boxed_773_; uint8_t v_isSilent_boxed_774_; lean_object* v_res_775_; 
v_severity_boxed_773_ = lean_unbox(v_severity_768_);
v_isSilent_boxed_774_ = lean_unbox(v_isSilent_769_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(v_ref_766_, v_msgData_767_, v_severity_boxed_773_, v_isSilent_boxed_774_, v___y_770_, v___y_771_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v_ref_766_);
return v_res_775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(lean_object* v_msgData_776_, uint8_t v_severity_777_, uint8_t v_isSilent_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
lean_object* v___y_782_; uint8_t v___y_783_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_779_);
v___y_782_ = _res.v0;
v___y_783_ = _res.v1;
}
if (v___y_783_ == 0)
{
lean_object* v___y_784_; uint8_t v___y_785_; 
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(v___y_782_, v_msgData_776_, v_severity_777_, v_isSilent_778_, v___y_779_, v___y_780_);
v___y_784_ = _res.v0;
v___y_785_ = _res.v1;
}
lean_dec(v___y_782_);
struct lean_results_1 _res = {v___y_784_, v___y_785_};
return _res;
}
else
{
uint8_t v_tag_786_; 
lean_dec_ref(v_msgData_776_);
v_tag_786_ = 1;
struct lean_results_1 _res = {v___y_782_, v_tag_786_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12___boxed(lean_object* v_msgData_787_, lean_object* v_severity_788_, lean_object* v_isSilent_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
uint8_t v_severity_boxed_793_; uint8_t v_isSilent_boxed_794_; lean_object* v_res_795_; 
v_severity_boxed_793_ = lean_unbox(v_severity_788_);
v_isSilent_boxed_794_ = lean_unbox(v_isSilent_789_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(v_msgData_787_, v_severity_boxed_793_, v_isSilent_boxed_794_, v___y_790_, v___y_791_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
return v_res_795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(lean_object* v_msgData_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
uint8_t v___x_800_; uint8_t v___x_801_; 
v___x_800_ = 2;
v___x_801_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(v_msgData_796_, v___x_800_, v___x_801_, v___y_797_, v___y_798_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5___boxed(lean_object* v_msgData_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
lean_object* v_res_808_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(v_msgData_804_, v___y_805_, v___y_806_);
v_res_808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_808_, 0, _res.v0);
}
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
return v_res_808_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(lean_object* v_ref_809_, lean_object* v_msgData_810_, lean_object* v___y_811_, lean_object* v___y_812_){
_start:
{
uint8_t v___x_814_; uint8_t v___x_815_; 
v___x_814_ = 2;
v___x_815_ = 0;
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(v_ref_809_, v_msgData_810_, v___x_814_, v___x_815_, v___y_811_, v___y_812_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4___boxed(lean_object* v_ref_818_, lean_object* v_msgData_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_){
_start:
{
lean_object* v_res_823_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(v_ref_818_, v_msgData_819_, v___y_820_, v___y_821_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v_ref_818_);
return v_res_823_;
}
}
static lean_object* _init_l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1(void){
_start:
{
lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_825_ = ((lean_object*)(l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__0));
v___x_826_ = l_Lean_stringToMessageData(v___x_825_);
return v___x_826_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(lean_object* v_ex_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
if (lean_ptr_tag(v_ex_827_) == 0)
{
lean_object* v_ref_834_; lean_object* v_msg_835_; lean_object* v___y_836_; uint8_t v___y_837_; 
v_ref_834_ = lean_ctor_get(v_ex_827_, 0);
lean_inc(v_ref_834_);
v_msg_835_ = lean_ctor_get(v_ex_827_, 1);
lean_inc_ref(v_msg_835_);
lean_dec_ref_known(v_ex_827_, 2);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(v_ref_834_, v_msg_835_, v___y_828_, v___y_829_);
v___y_836_ = _res.v0;
v___y_837_ = _res.v1;
}
lean_dec(v_ref_834_);
struct lean_results_1 _res = {v___y_836_, v___y_837_};
return _res;
}
else
{
lean_object* v_id_838_; uint8_t v___x_839_; 
v_id_838_ = lean_ctor_get(v_ex_827_, 0);
lean_inc(v_id_838_);
v___x_839_ = l_Lean_Elab_isAbortExceptionId(v_id_838_);
if (v___x_839_ == 0)
{
uint8_t v___x_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_859_; 
v___x_840_ = l_Lean_Exception_isInterrupt(v_ex_827_);
v_isSharedCheck_859_ = !lean_is_exclusive(v_ex_827_);
if (v_isSharedCheck_859_ == 0)
{
lean_object* v_unused_860_; lean_object* v_unused_861_; 
v_unused_860_ = lean_ctor_get(v_ex_827_, 1);
lean_dec(v_unused_860_);
v_unused_861_ = lean_ctor_get(v_ex_827_, 0);
lean_dec(v_unused_861_);
v___x_842_ = v_ex_827_;
v_isShared_843_ = v_isSharedCheck_859_;
goto v_resetjp_841_;
}
else
{
lean_dec(v_ex_827_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_859_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
if (v___x_840_ == 0)
{
lean_object* v___y_844_; uint8_t v___y_845_; 
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_838_);
v___y_844_ = _res.v0;
v___y_845_ = _res.v1;
}
lean_dec(v_id_838_);
if (v___y_845_ == 0)
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
lean_del_object(v___x_842_);
v___x_846_ = lean_obj_once(&l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1, &l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1_once, _init_l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1);
v___x_847_ = l_Lean_MessageData_ofName(v___y_844_);
v___x_848_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_846_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
return l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(v___x_848_, v___y_828_, v___y_829_);
}
else
{
lean_object* v_ref_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_856_; 
v_ref_851_ = lean_ctor_get(v___y_828_, 7);
v___x_852_ = lean_io_error_to_string(v___y_844_);
v___x_853_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
v___x_854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_854_, 0, v___x_853_);
lean_inc(v_ref_851_);
if (v_isShared_843_ == 0)
{
lean_ctor_set_tag(v___x_842_, 0);
lean_ctor_set(v___x_842_, 1, v___x_854_);
lean_ctor_set(v___x_842_, 0, v_ref_851_);
v___x_856_ = v___x_842_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v_ref_851_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v___x_854_);
v___x_856_ = v_reuseFailAlloc_858_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
uint8_t v_tag_857_; 
v_tag_857_ = 1;
struct lean_results_1 _res = {v___x_856_, v_tag_857_};
return _res;
}
}
}
else
{
lean_del_object(v___x_842_);
lean_dec(v_id_838_);
goto v___jp_831_;
}
}
}
else
{
lean_dec(v_id_838_);
lean_dec_ref_known(v_ex_827_, 2);
goto v___jp_831_;
}
}
v___jp_831_:
{
lean_object* v___x_832_; uint8_t v_tag_833_; 
v___x_832_ = lean_box(0);
v_tag_833_ = 0;
struct lean_results_1 _res = {v___x_832_, v_tag_833_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___boxed(lean_object* v_ex_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
lean_object* v_res_866_; 
{
struct lean_results_1 _res = l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(v_ex_862_, v___y_863_, v___y_864_);
v_res_866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_866_, 0, _res.v0);
}
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
return v_res_866_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(lean_object* v_x_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v___x_871_; 
lean_inc(v___y_869_);
lean_inc_ref(v___y_868_);
v___x_871_ = lean_apply_3(v_x_867_, v___y_868_, v___y_869_, lean_box(0));
if (lean_ptr_tag(v___x_871_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_871_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_871_);
lean_dec_ref(v___x_871_);
return _res;
}
else
{
lean_object* v_a_872_; uint8_t v___x_873_; 
v_a_872_ = lean_ctor_get(v___x_871_, 0);
lean_inc(v_a_872_);
v___x_873_ = l_Lean_Exception_isInterrupt(v_a_872_);
if (v___x_873_ == 0)
{
lean_dec_ref_known(v___x_871_, 1);
return l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(v_a_872_, v___y_868_, v___y_869_);
}
else
{
lean_dec(v_a_872_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_871_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_871_);
lean_dec_ref(v___x_871_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2___boxed(lean_object* v_x_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_){
_start:
{
lean_object* v_res_880_; 
{
struct lean_results_1 _res = l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(v_x_876_, v___y_877_, v___y_878_);
v_res_880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_880_, 0, _res.v0);
}
lean_dec(v___y_878_);
lean_dec_ref(v___y_877_);
return v_res_880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1(lean_object* v___f_881_, lean_object* v___x_882_, lean_object* v_val_883_, lean_object* v___y_884_){
_start:
{
lean_object* v_a_887_; lean_object* v___y_889_; uint8_t v___y_890_; 
{
struct lean_results_1 _res = l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(v___f_881_, v___x_882_, v_val_883_);
v___y_889_ = _res.v0;
v___y_890_ = _res.v1;
}
if (v___y_890_ == 0)
{
v_a_887_ = v___y_889_;
goto v___jp_886_;
}
else
{
lean_object* v___x_891_; 
lean_dec(v___y_889_);
v___x_891_ = lean_box(0);
v_a_887_ = v___x_891_;
goto v___jp_886_;
}
v___jp_886_:
{
lean_object* v___x_888_; 
v___x_888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_888_, 0, v_a_887_);
return v___x_888_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1___boxed(lean_object* v___f_892_, lean_object* v___x_893_, lean_object* v_val_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1(v___f_892_, v___x_893_, v_val_894_, v___y_895_);
lean_dec_ref(v___y_895_);
lean_dec(v_val_894_);
lean_dec_ref(v___x_893_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(lean_object* v_h_898_, lean_object* v_x_899_, lean_object* v___y_900_){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
v___x_902_ = lean_get_set_stderr(v_h_898_);
lean_inc_ref(v___y_900_);
v___x_903_ = lean_apply_2(v_x_899_, v___y_900_, lean_box(0));
v___x_904_ = lean_get_set_stderr(v___x_902_);
lean_dec_ref(v___x_904_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg___boxed(lean_object* v_h_905_, lean_object* v_x_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(v_h_905_, v_x_906_, v___y_907_);
lean_dec_ref(v___y_907_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7(lean_object* v_00_u03b1_910_, lean_object* v_h_911_, lean_object* v_x_912_, lean_object* v___y_913_){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(v_h_911_, v_x_912_, v___y_913_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___boxed(lean_object* v_00_u03b1_916_, lean_object* v_h_917_, lean_object* v_x_918_, lean_object* v___y_919_, lean_object* v___y_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7(v_00_u03b1_916_, v_h_917_, v_x_918_, v___y_919_);
lean_dec_ref(v___y_919_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(lean_object* v_h_922_, lean_object* v_x_923_, lean_object* v___y_924_){
_start:
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_926_ = lean_get_set_stdin(v_h_922_);
lean_inc_ref(v___y_924_);
v___x_927_ = lean_apply_2(v_x_923_, v___y_924_, lean_box(0));
v___x_928_ = lean_get_set_stdin(v___x_926_);
lean_dec_ref(v___x_928_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg___boxed(lean_object* v_h_929_, lean_object* v_x_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
lean_object* v_res_933_; 
v_res_933_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(v_h_929_, v_x_930_, v___y_931_);
lean_dec_ref(v___y_931_);
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__6(lean_object* v_msg_934_){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_935_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_936_ = lean_panic_fn_borrowed(v___x_935_, v_msg_934_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(lean_object* v_h_937_, lean_object* v_x_938_, lean_object* v___y_939_){
_start:
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_941_ = lean_get_set_stdout(v_h_937_);
lean_inc_ref(v___y_939_);
v___x_942_ = lean_apply_2(v_x_938_, v___y_939_, lean_box(0));
v___x_943_ = lean_get_set_stdout(v___x_941_);
lean_dec_ref(v___x_943_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg___boxed(lean_object* v_h_944_, lean_object* v_x_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
lean_object* v_res_948_; 
v_res_948_ = l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(v_h_944_, v_x_945_, v___y_946_);
lean_dec_ref(v___y_946_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4(lean_object* v_00_u03b1_949_, lean_object* v_h_950_, lean_object* v_x_951_, lean_object* v___y_952_){
_start:
{
lean_object* v___x_954_; 
v___x_954_ = l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(v_h_950_, v_x_951_, v___y_952_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___boxed(lean_object* v_00_u03b1_955_, lean_object* v_h_956_, lean_object* v_x_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4(v_00_u03b1_955_, v_h_956_, v_x_957_, v___y_958_);
lean_dec_ref(v___y_958_);
return v_res_960_;
}
}
static lean_object* _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_961_ = lean_unsigned_to_nat(0u);
v___x_962_ = l_ByteArray_empty;
v___x_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
lean_ctor_set(v___x_963_, 1, v___x_961_);
return v___x_963_;
}
}
static lean_object* _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; 
v___x_967_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__3));
v___x_968_ = lean_unsigned_to_nat(46u);
v___x_969_ = lean_unsigned_to_nat(193u);
v___x_970_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__2));
v___x_971_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__1));
v___x_972_ = l_mkPanicMessageWithDecl(v___x_971_, v___x_970_, v___x_969_, v___x_968_, v___x_967_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(lean_object* v_x_973_, uint8_t v_isolateStderr_974_, lean_object* v___y_975_){
_start:
{
lean_object* v___y_978_; lean_object* v___y_979_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___y_987_; 
v___x_981_ = lean_obj_once(&l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0, &l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0_once, _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0);
v___x_982_ = lean_st_mk_ref(v___x_981_);
v___x_983_ = lean_st_mk_ref(v___x_981_);
v___x_984_ = l_IO_FS_Stream_ofBuffer(v___x_982_);
lean_inc(v___x_983_);
v___x_985_ = l_IO_FS_Stream_ofBuffer(v___x_983_);
if (v_isolateStderr_974_ == 0)
{
v___y_987_ = v_x_973_;
goto v___jp_986_;
}
else
{
lean_object* v___x_996_; 
lean_inc_ref(v___x_985_);
v___x_996_ = lean_alloc_closure((void*)(l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___boxed), 5, 3);
lean_closure_set(v___x_996_, 0, lean_box(0));
lean_closure_set(v___x_996_, 1, v___x_985_);
lean_closure_set(v___x_996_, 2, v_x_973_);
v___y_987_ = v___x_996_;
goto v___jp_986_;
}
v___jp_977_:
{
lean_object* v___x_980_; 
v___x_980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_980_, 0, v___y_979_);
lean_ctor_set(v___x_980_, 1, v___y_978_);
return v___x_980_;
}
v___jp_986_:
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v_data_991_; uint8_t v___x_992_; 
v___x_988_ = lean_alloc_closure((void*)(l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___boxed), 5, 3);
lean_closure_set(v___x_988_, 0, lean_box(0));
lean_closure_set(v___x_988_, 1, v___x_985_);
lean_closure_set(v___x_988_, 2, v___y_987_);
v___x_989_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(v___x_984_, v___x_988_, v___y_975_);
v___x_990_ = lean_st_ref_get(v___x_983_);
lean_dec(v___x_983_);
v_data_991_ = lean_ctor_get(v___x_990_, 0);
lean_inc_ref(v_data_991_);
lean_dec(v___x_990_);
v___x_992_ = lean_string_validate_utf8(v_data_991_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; lean_object* v___x_994_; 
lean_dec_ref(v_data_991_);
v___x_993_ = lean_obj_once(&l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4, &l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4_once, _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4);
v___x_994_ = l_panic___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__6(v___x_993_);
v___y_978_ = v___x_989_;
v___y_979_ = v___x_994_;
goto v___jp_977_;
}
else
{
lean_object* v___x_995_; 
v___x_995_ = lean_string_from_utf8_unchecked(v_data_991_);
v___y_978_ = v___x_989_;
v___y_979_ = v___x_995_;
goto v___jp_977_;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___boxed(lean_object* v_x_997_, lean_object* v_isolateStderr_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
uint8_t v_isolateStderr_boxed_1001_; lean_object* v_res_1002_; 
v_isolateStderr_boxed_1001_ = lean_unbox(v_isolateStderr_998_);
v_res_1002_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(v_x_997_, v_isolateStderr_boxed_1001_, v___y_999_);
lean_dec_ref(v___y_999_);
return v_res_1002_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4(void){
_start:
{
uint8_t v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1011_ = 1;
v___x_1012_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__3));
v___x_1013_ = l_Lean_Name_toString(v___x_1012_, v___x_1011_);
return v___x_1013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(lean_object* v_stx_1014_, lean_object* v_revCmds_1015_, lean_object* v_cmdState_1016_, lean_object* v_beginPos_1017_, lean_object* v_snap_1018_, lean_object* v_cancelTk_1019_, lean_object* v_a_1020_){
_start:
{
lean_object* v_env_1022_; lean_object* v_scopes_1023_; lean_object* v_usedQuotCtxts_1024_; lean_object* v_nextMacroScope_1025_; lean_object* v_maxRecDepth_1026_; lean_object* v_ngen_1027_; lean_object* v_auxDeclNGen_1028_; lean_object* v_infoState_1029_; lean_object* v_prevLinterStates_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1113_; 
v_env_1022_ = lean_ctor_get(v_cmdState_1016_, 0);
v_scopes_1023_ = lean_ctor_get(v_cmdState_1016_, 2);
v_usedQuotCtxts_1024_ = lean_ctor_get(v_cmdState_1016_, 3);
v_nextMacroScope_1025_ = lean_ctor_get(v_cmdState_1016_, 4);
v_maxRecDepth_1026_ = lean_ctor_get(v_cmdState_1016_, 5);
v_ngen_1027_ = lean_ctor_get(v_cmdState_1016_, 6);
v_auxDeclNGen_1028_ = lean_ctor_get(v_cmdState_1016_, 7);
v_infoState_1029_ = lean_ctor_get(v_cmdState_1016_, 8);
v_prevLinterStates_1030_ = lean_ctor_get(v_cmdState_1016_, 11);
v_isSharedCheck_1113_ = !lean_is_exclusive(v_cmdState_1016_);
if (v_isSharedCheck_1113_ == 0)
{
lean_object* v_unused_1114_; lean_object* v_unused_1115_; lean_object* v_unused_1116_; lean_object* v_unused_1117_; 
v_unused_1114_ = lean_ctor_get(v_cmdState_1016_, 12);
lean_dec(v_unused_1114_);
v_unused_1115_ = lean_ctor_get(v_cmdState_1016_, 10);
lean_dec(v_unused_1115_);
v_unused_1116_ = lean_ctor_get(v_cmdState_1016_, 9);
lean_dec(v_unused_1116_);
v_unused_1117_ = lean_ctor_get(v_cmdState_1016_, 1);
lean_dec(v_unused_1117_);
v___x_1032_ = v_cmdState_1016_;
v_isShared_1033_ = v_isSharedCheck_1113_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_prevLinterStates_1030_);
lean_inc(v_infoState_1029_);
lean_inc(v_auxDeclNGen_1028_);
lean_inc(v_ngen_1027_);
lean_inc(v_maxRecDepth_1026_);
lean_inc(v_nextMacroScope_1025_);
lean_inc(v_usedQuotCtxts_1024_);
lean_inc(v_scopes_1023_);
lean_inc(v_env_1022_);
lean_dec(v_cmdState_1016_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1113_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v___f_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1043_; 
v___f_1034_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1034_, 0, v_stx_1014_);
lean_closure_set(v___f_1034_, 1, v_revCmds_1015_);
v___x_1035_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1036_ = l_Lean_Language_instImpl_00___x40_Lean_Language_Basic_3093936625____hygCtx___hyg_8_;
v___x_1037_ = l_List_head_x21___redArg(v___x_1035_, v_scopes_1023_);
v___x_1038_ = l_Lean_MessageLog_empty;
v___x_1039_ = lean_unsigned_to_nat(0u);
v___x_1040_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_1041_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 12, v___x_1041_);
lean_ctor_set(v___x_1032_, 10, v___x_1041_);
lean_ctor_set(v___x_1032_, 9, v___x_1040_);
lean_ctor_set(v___x_1032_, 1, v___x_1038_);
v___x_1043_ = v___x_1032_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1112_; 
v_reuseFailAlloc_1112_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1112_, 0, v_env_1022_);
lean_ctor_set(v_reuseFailAlloc_1112_, 1, v___x_1038_);
lean_ctor_set(v_reuseFailAlloc_1112_, 2, v_scopes_1023_);
lean_ctor_set(v_reuseFailAlloc_1112_, 3, v_usedQuotCtxts_1024_);
lean_ctor_set(v_reuseFailAlloc_1112_, 4, v_nextMacroScope_1025_);
lean_ctor_set(v_reuseFailAlloc_1112_, 5, v_maxRecDepth_1026_);
lean_ctor_set(v_reuseFailAlloc_1112_, 6, v_ngen_1027_);
lean_ctor_set(v_reuseFailAlloc_1112_, 7, v_auxDeclNGen_1028_);
lean_ctor_set(v_reuseFailAlloc_1112_, 8, v_infoState_1029_);
lean_ctor_set(v_reuseFailAlloc_1112_, 9, v___x_1040_);
lean_ctor_set(v_reuseFailAlloc_1112_, 10, v___x_1041_);
lean_ctor_set(v_reuseFailAlloc_1112_, 11, v_prevLinterStates_1030_);
lean_ctor_set(v_reuseFailAlloc_1112_, 12, v___x_1041_);
v___x_1043_ = v_reuseFailAlloc_1112_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
lean_object* v___x_1044_; lean_object* v_toProcessingContext_1045_; lean_object* v_fileName_1046_; lean_object* v_fileMap_1047_; lean_object* v_opts_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; uint8_t v___x_1054_; uint8_t v___y_1056_; lean_object* v_env_1057_; lean_object* v_scopes_1058_; lean_object* v_usedQuotCtxts_1059_; lean_object* v_nextMacroScope_1060_; lean_object* v_maxRecDepth_1061_; lean_object* v_ngen_1062_; lean_object* v_auxDeclNGen_1063_; lean_object* v_infoState_1064_; lean_object* v_traceState_1065_; lean_object* v_snapshotTasks_1066_; lean_object* v_prevLinterStates_1067_; lean_object* v_codeQualityEntryTasks_1068_; lean_object* v_messages_1069_; lean_object* v___y_1078_; 
v___x_1044_ = lean_st_mk_ref(v___x_1043_);
v_toProcessingContext_1045_ = lean_ctor_get(v_a_1020_, 0);
v_fileName_1046_ = lean_ctor_get(v_toProcessingContext_1045_, 1);
v_fileMap_1047_ = lean_ctor_get(v_toProcessingContext_1045_, 2);
v_opts_1048_ = lean_ctor_get(v___x_1037_, 1);
lean_inc_ref(v_opts_1048_);
lean_dec(v___x_1037_);
v___x_1049_ = lean_box(0);
v___x_1050_ = lean_box(0);
v___x_1051_ = l_Lean_firstFrontendMacroScope;
v___x_1052_ = lean_box(0);
v___x_1053_ = l_Lean_internal_cmdlineSnapshots;
v___x_1054_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1048_, v___x_1053_);
if (v___x_1054_ == 0)
{
lean_object* v___x_1111_; 
lean_inc_ref(v_snap_1018_);
v___x_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1111_, 0, v_snap_1018_);
v___y_1078_ = v___x_1111_;
goto v___jp_1077_;
}
else
{
v___y_1078_ = v___x_1050_;
goto v___jp_1077_;
}
v___jp_1055_:
{
lean_object* v_new_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v_new_1070_ = lean_ctor_get(v_snap_1018_, 1);
lean_inc(v_new_1070_);
lean_dec_ref(v_snap_1018_);
v___x_1071_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_1071_, 0, v_env_1057_);
lean_ctor_set(v___x_1071_, 1, v_messages_1069_);
lean_ctor_set(v___x_1071_, 2, v_scopes_1058_);
lean_ctor_set(v___x_1071_, 3, v_usedQuotCtxts_1059_);
lean_ctor_set(v___x_1071_, 4, v_nextMacroScope_1060_);
lean_ctor_set(v___x_1071_, 5, v_maxRecDepth_1061_);
lean_ctor_set(v___x_1071_, 6, v_ngen_1062_);
lean_ctor_set(v___x_1071_, 7, v_auxDeclNGen_1063_);
lean_ctor_set(v___x_1071_, 8, v_infoState_1064_);
lean_ctor_set(v___x_1071_, 9, v_traceState_1065_);
lean_ctor_set(v___x_1071_, 10, v_snapshotTasks_1066_);
lean_ctor_set(v___x_1071_, 11, v_prevLinterStates_1067_);
lean_ctor_set(v___x_1071_, 12, v_codeQualityEntryTasks_1068_);
v___x_1072_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4);
v___x_1073_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_1074_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1074_, 0, v___x_1072_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
lean_ctor_set(v___x_1074_, 2, v___x_1050_);
lean_ctor_set(v___x_1074_, 3, v___x_1040_);
lean_ctor_set_uint8(v___x_1074_, sizeof(void*)*4, v___y_1056_);
v___x_1075_ = l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4(v___x_1036_, v___x_1074_);
v___x_1076_ = lean_io_promise_resolve(v___x_1075_, v_new_1070_);
lean_dec(v_new_1070_);
return v___x_1071_;
}
v___jp_1077_:
{
lean_object* v___x_1079_; uint8_t v___x_1080_; uint8_t v___x_1081_; lean_object* v___x_1082_; lean_object* v___f_1083_; lean_object* v___x_1084_; uint8_t v___x_1085_; lean_object* v___x_1086_; lean_object* v_fst_1087_; lean_object* v___x_1088_; lean_object* v_env_1089_; lean_object* v_messages_1090_; lean_object* v_scopes_1091_; lean_object* v_usedQuotCtxts_1092_; lean_object* v_nextMacroScope_1093_; lean_object* v_maxRecDepth_1094_; lean_object* v_ngen_1095_; lean_object* v_auxDeclNGen_1096_; lean_object* v_infoState_1097_; lean_object* v_traceState_1098_; lean_object* v_snapshotTasks_1099_; lean_object* v_prevLinterStates_1100_; lean_object* v_codeQualityEntryTasks_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1079_, 0, v_cancelTk_1019_);
v___x_1080_ = 0;
v___x_1081_ = 0;
lean_inc(v_beginPos_1017_);
lean_inc_ref(v_fileMap_1047_);
lean_inc_ref(v_fileName_1046_);
v___x_1082_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1082_, 0, v_fileName_1046_);
lean_ctor_set(v___x_1082_, 1, v_fileMap_1047_);
lean_ctor_set(v___x_1082_, 2, v___x_1039_);
lean_ctor_set(v___x_1082_, 3, v_beginPos_1017_);
lean_ctor_set(v___x_1082_, 4, v___x_1049_);
lean_ctor_set(v___x_1082_, 5, v___x_1050_);
lean_ctor_set(v___x_1082_, 6, v___x_1051_);
lean_ctor_set(v___x_1082_, 7, v___x_1052_);
lean_ctor_set(v___x_1082_, 8, v___y_1078_);
lean_ctor_set(v___x_1082_, 9, v___x_1079_);
lean_ctor_set_uint8(v___x_1082_, sizeof(void*)*10, v___x_1080_);
lean_ctor_set_uint8(v___x_1082_, sizeof(void*)*10 + 1, v___x_1081_);
lean_inc(v___x_1044_);
v___f_1083_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1___boxed), 5, 3);
lean_closure_set(v___f_1083_, 0, v___f_1034_);
lean_closure_set(v___f_1083_, 1, v___x_1082_);
lean_closure_set(v___f_1083_, 2, v___x_1044_);
v___x_1084_ = l_Lean_Core_stderrAsMessages;
v___x_1085_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1048_, v___x_1084_);
lean_dec_ref(v_opts_1048_);
v___x_1086_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(v___f_1083_, v___x_1085_, v_a_1020_);
v_fst_1087_ = lean_ctor_get(v___x_1086_, 0);
lean_inc(v_fst_1087_);
lean_dec_ref(v___x_1086_);
v___x_1088_ = lean_st_ref_get(v___x_1044_);
lean_dec(v___x_1044_);
v_env_1089_ = lean_ctor_get(v___x_1088_, 0);
lean_inc_ref(v_env_1089_);
v_messages_1090_ = lean_ctor_get(v___x_1088_, 1);
lean_inc_ref(v_messages_1090_);
v_scopes_1091_ = lean_ctor_get(v___x_1088_, 2);
lean_inc(v_scopes_1091_);
v_usedQuotCtxts_1092_ = lean_ctor_get(v___x_1088_, 3);
lean_inc(v_usedQuotCtxts_1092_);
v_nextMacroScope_1093_ = lean_ctor_get(v___x_1088_, 4);
lean_inc(v_nextMacroScope_1093_);
v_maxRecDepth_1094_ = lean_ctor_get(v___x_1088_, 5);
lean_inc(v_maxRecDepth_1094_);
v_ngen_1095_ = lean_ctor_get(v___x_1088_, 6);
lean_inc_ref(v_ngen_1095_);
v_auxDeclNGen_1096_ = lean_ctor_get(v___x_1088_, 7);
lean_inc_ref(v_auxDeclNGen_1096_);
v_infoState_1097_ = lean_ctor_get(v___x_1088_, 8);
lean_inc_ref(v_infoState_1097_);
v_traceState_1098_ = lean_ctor_get(v___x_1088_, 9);
lean_inc_ref(v_traceState_1098_);
v_snapshotTasks_1099_ = lean_ctor_get(v___x_1088_, 10);
lean_inc_ref(v_snapshotTasks_1099_);
v_prevLinterStates_1100_ = lean_ctor_get(v___x_1088_, 11);
lean_inc(v_prevLinterStates_1100_);
v_codeQualityEntryTasks_1101_ = lean_ctor_get(v___x_1088_, 12);
lean_inc_ref(v_codeQualityEntryTasks_1101_);
lean_dec(v___x_1088_);
v___x_1102_ = lean_string_utf8_byte_size(v_fst_1087_);
v___x_1103_ = lean_nat_dec_eq(v___x_1102_, v___x_1039_);
if (v___x_1103_ == 0)
{
lean_object* v___x_1104_; uint8_t v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; 
lean_inc_ref(v_fileMap_1047_);
v___x_1104_ = l_Lean_FileMap_toPosition(v_fileMap_1047_, v_beginPos_1017_);
lean_dec(v_beginPos_1017_);
v___x_1105_ = 0;
v___x_1106_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1107_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1107_, 0, v_fst_1087_);
v___x_1108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
lean_inc_ref(v_fileName_1046_);
v___x_1109_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1109_, 0, v_fileName_1046_);
lean_ctor_set(v___x_1109_, 1, v___x_1104_);
lean_ctor_set(v___x_1109_, 2, v___x_1050_);
lean_ctor_set(v___x_1109_, 3, v___x_1106_);
lean_ctor_set(v___x_1109_, 4, v___x_1108_);
lean_ctor_set_uint8(v___x_1109_, sizeof(void*)*5, v___x_1080_);
lean_ctor_set_uint8(v___x_1109_, sizeof(void*)*5 + 1, v___x_1105_);
lean_ctor_set_uint8(v___x_1109_, sizeof(void*)*5 + 2, v___x_1080_);
v___x_1110_ = l_Lean_MessageLog_add(v___x_1109_, v_messages_1090_);
v___y_1056_ = v___x_1080_;
v_env_1057_ = v_env_1089_;
v_scopes_1058_ = v_scopes_1091_;
v_usedQuotCtxts_1059_ = v_usedQuotCtxts_1092_;
v_nextMacroScope_1060_ = v_nextMacroScope_1093_;
v_maxRecDepth_1061_ = v_maxRecDepth_1094_;
v_ngen_1062_ = v_ngen_1095_;
v_auxDeclNGen_1063_ = v_auxDeclNGen_1096_;
v_infoState_1064_ = v_infoState_1097_;
v_traceState_1065_ = v_traceState_1098_;
v_snapshotTasks_1066_ = v_snapshotTasks_1099_;
v_prevLinterStates_1067_ = v_prevLinterStates_1100_;
v_codeQualityEntryTasks_1068_ = v_codeQualityEntryTasks_1101_;
v_messages_1069_ = v___x_1110_;
goto v___jp_1055_;
}
else
{
lean_dec(v_fst_1087_);
lean_dec(v_beginPos_1017_);
v___y_1056_ = v___x_1080_;
v_env_1057_ = v_env_1089_;
v_scopes_1058_ = v_scopes_1091_;
v_usedQuotCtxts_1059_ = v_usedQuotCtxts_1092_;
v_nextMacroScope_1060_ = v_nextMacroScope_1093_;
v_maxRecDepth_1061_ = v_maxRecDepth_1094_;
v_ngen_1062_ = v_ngen_1095_;
v_auxDeclNGen_1063_ = v_auxDeclNGen_1096_;
v_infoState_1064_ = v_infoState_1097_;
v_traceState_1065_ = v_traceState_1098_;
v_snapshotTasks_1066_ = v_snapshotTasks_1099_;
v_prevLinterStates_1067_ = v_prevLinterStates_1100_;
v_codeQualityEntryTasks_1068_ = v_codeQualityEntryTasks_1101_;
v_messages_1069_ = v_messages_1090_;
goto v___jp_1055_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___boxed(lean_object* v_stx_1118_, lean_object* v_revCmds_1119_, lean_object* v_cmdState_1120_, lean_object* v_beginPos_1121_, lean_object* v_snap_1122_, lean_object* v_cancelTk_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_stx_1118_, v_revCmds_1119_, v_cmdState_1120_, v_beginPos_1121_, v_snap_1122_, v_cancelTk_1123_, v_a_1124_);
lean_dec_ref(v_a_1124_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5(lean_object* v_00_u03b1_1127_, lean_object* v_h_1128_, lean_object* v_x_1129_, lean_object* v___y_1130_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(v_h_1128_, v_x_1129_, v___y_1130_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1133_, lean_object* v_h_1134_, lean_object* v_x_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
lean_object* v_res_1138_; 
v_res_1138_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5(v_00_u03b1_1133_, v_h_1134_, v_x_1135_, v___y_1136_);
lean_dec_ref(v___y_1136_);
return v_res_1138_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3(lean_object* v_00_u03b1_1139_, lean_object* v_x_1140_, uint8_t v_isolateStderr_1141_, lean_object* v___y_1142_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(v_x_1140_, v_isolateStderr_1141_, v___y_1142_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___boxed(lean_object* v_00_u03b1_1145_, lean_object* v_x_1146_, lean_object* v_isolateStderr_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_){
_start:
{
uint8_t v_isolateStderr_boxed_1150_; lean_object* v_res_1151_; 
v_isolateStderr_boxed_1150_ = lean_unbox(v_isolateStderr_1147_);
v_res_1151_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3(v_00_u03b1_1145_, v_x_1146_, v_isolateStderr_boxed_1150_, v___y_1148_);
lean_dec_ref(v___y_1148_);
return v_res_1151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11(lean_object* v_msgData_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(v_msgData_1152_, v___y_1154_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___boxed(lean_object* v_msgData_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
lean_object* v_res_1162_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11(v_msgData_1158_, v___y_1159_, v___y_1160_);
v_res_1162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1162_, 0, _res.v0);
}
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__0(lean_object* v_a_1163_){
_start:
{
lean_object* v_toSnapshotTreeM_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; 
v_toSnapshotTreeM_1164_ = lean_ctor_get(v_a_1163_, 1);
lean_inc_ref(v_toSnapshotTreeM_1164_);
lean_dec_ref(v_a_1163_);
v___x_1165_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1166_ = lean_apply_1(v_toSnapshotTreeM_1164_, v___x_1165_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__1(lean_object* v_a_1167_){
_start:
{
lean_object* v_toSnapshot_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v_toSnapshot_1168_ = lean_ctor_get(v_a_1167_, 0);
lean_inc_ref(v_toSnapshot_1168_);
lean_dec_ref(v_a_1167_);
v___x_1169_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1170_ = l_Lean_Language_Snapshot_transform(v_toSnapshot_1168_, v___x_1169_);
v___x_1171_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
v___x_1172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1170_);
lean_ctor_set(v___x_1172_, 1, v___x_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__2(lean_object* v_a_1173_){
_start:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1174_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1175_ = l_Lean_Language_Snapshot_transform(v_a_1173_, v___x_1174_);
v___x_1176_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
v___x_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1175_);
lean_ctor_set(v___x_1177_, 1, v___x_1176_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(lean_object* v_opts_1178_, lean_object* v_opt_1179_){
_start:
{
lean_object* v_name_1180_; lean_object* v_defValue_1181_; lean_object* v_map_1182_; lean_object* v___x_1183_; 
v_name_1180_ = lean_ctor_get(v_opt_1179_, 0);
v_defValue_1181_ = lean_ctor_get(v_opt_1179_, 1);
v_map_1182_ = lean_ctor_get(v_opts_1178_, 0);
v___x_1183_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1182_, v_name_1180_);
if (!lean_is_scalar(v___x_1183_))
{
lean_object* v_val_1184_; 
v_val_1184_ = lean_ctor_get(v___x_1183_, 0);
lean_inc(v_val_1184_);
lean_dec_ref_known(v___x_1183_, 1);
if (lean_obj_tag(v_val_1184_) == 3)
{
lean_object* v_v_1185_; 
v_v_1185_ = lean_ctor_get(v_val_1184_, 0);
lean_inc(v_v_1185_);
lean_dec_ref_known(v_val_1184_, 1);
return v_v_1185_;
}
else
{
lean_dec(v_val_1184_);
lean_inc(v_defValue_1181_);
return v_defValue_1181_;
}
}
else
{
lean_inc(v_defValue_1181_);
return v_defValue_1181_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3___boxed(lean_object* v_opts_1186_, lean_object* v_opt_1187_){
_start:
{
lean_object* v_res_1188_; 
v_res_1188_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(v_opts_1186_, v_opt_1187_);
lean_dec_ref(v_opt_1187_);
lean_dec_ref(v_opts_1186_);
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__5(lean_object* v_a_1189_){
_start:
{
lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1190_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1191_ = l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go(v_a_1189_, v___x_1190_);
return v___x_1191_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3(void){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1197_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2));
v___x_1198_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1199_ = l_Lean_Name_append(v___x_1198_, v___x_1197_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4(lean_object* v___x_1200_, lean_object* v___x_1201_, uint8_t v_val_1202_, lean_object* v_val_1203_, lean_object* v_val_1204_, lean_object* v___x_1205_, uint8_t v___x_1206_, lean_object* v_a_1207_, lean_object* v_pos_1208_, lean_object* v___x_1209_, lean_object* v___x_1210_, lean_object* v_infoSt_1211_){
_start:
{
lean_object* v___y_1214_; lean_object* v_msgLog_1215_; lean_object* v___y_1221_; lean_object* v_trees_1253_; lean_object* v_size_1254_; uint8_t v___x_1255_; 
v_trees_1253_ = lean_ctor_get(v_infoSt_1211_, 2);
v_size_1254_ = lean_ctor_get(v_trees_1253_, 2);
v___x_1255_ = lean_nat_dec_lt(v___x_1209_, v_size_1254_);
if (v___x_1255_ == 0)
{
lean_object* v___x_1256_; 
v___x_1256_ = l_outOfBounds___redArg(v___x_1210_);
v___y_1221_ = v___x_1256_;
goto v___jp_1220_;
}
else
{
lean_object* v___x_1257_; 
v___x_1257_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1210_, v_trees_1253_, v___x_1209_);
v___y_1221_ = v___x_1257_;
goto v___jp_1220_;
}
v___jp_1213_:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1216_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_msgLog_1215_);
v___x_1217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1217_, 0, v___y_1214_);
v___x_1218_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1218_, 0, v___x_1200_);
lean_ctor_set(v___x_1218_, 1, v___x_1216_);
lean_ctor_set(v___x_1218_, 2, v___x_1217_);
lean_ctor_set(v___x_1218_, 3, v___x_1201_);
lean_ctor_set_uint8(v___x_1218_, sizeof(void*)*4, v_val_1202_);
v___x_1219_ = lean_io_promise_resolve(v___x_1218_, v_val_1203_);
return v___x_1219_;
}
v___jp_1220_:
{
lean_object* v_scopes_1222_; lean_object* v___x_1223_; lean_object* v_opts_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; uint8_t v_hasTrace_1228_; 
v_scopes_1222_ = lean_ctor_get(v_val_1204_, 2);
v___x_1223_ = l_List_head_x21___redArg(v___x_1205_, v_scopes_1222_);
v_opts_1224_ = lean_ctor_get(v___x_1223_, 1);
lean_inc_ref(v_opts_1224_);
lean_dec(v___x_1223_);
v___x_1225_ = l_Lean_MessageLog_empty;
v___x_1226_ = l_Lean_inheritedTraceOptions;
v___x_1227_ = lean_st_ref_get(v___x_1226_);
v_hasTrace_1228_ = lean_ctor_get_uint8(v_opts_1224_, sizeof(void*)*1);
if (v_hasTrace_1228_ == 0)
{
lean_dec(v___x_1227_);
lean_dec_ref(v_opts_1224_);
v___y_1214_ = v___y_1221_;
v_msgLog_1215_ = v___x_1225_;
goto v___jp_1213_;
}
else
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; uint8_t v___x_1232_; 
v___x_1229_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2));
v___x_1230_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1231_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3);
v___x_1232_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1227_, v_opts_1224_, v___x_1231_);
lean_dec_ref(v_opts_1224_);
lean_dec(v___x_1227_);
if (v___x_1232_ == 0)
{
v___y_1214_ = v___y_1221_;
v_msgLog_1215_ = v___x_1225_;
goto v___jp_1213_;
}
else
{
lean_object* v___x_1233_; lean_object* v___y_1234_; uint8_t v___y_1235_; 
v___x_1233_ = lean_box(0);
lean_inc_ref(v___y_1221_);
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v___y_1221_, v___x_1233_);
v___y_1234_ = _res.v0;
v___y_1235_ = _res.v1;
}
if (v___y_1235_ == 0)
{
double v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v_toProcessingContext_1239_; lean_object* v_fileName_1240_; lean_object* v_fileMap_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1236_ = lean_float_of_bits(0ULL);
v___x_1237_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1238_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1238_, 0, v___x_1229_);
lean_ctor_set(v___x_1238_, 1, v___x_1233_);
lean_ctor_set(v___x_1238_, 2, v___x_1237_);
lean_ctor_set_float(v___x_1238_, sizeof(void*)*3, v___x_1236_);
lean_ctor_set_float(v___x_1238_, sizeof(void*)*3 + 8, v___x_1236_);
lean_ctor_set_uint8(v___x_1238_, sizeof(void*)*3 + 16, v___x_1206_);
v_toProcessingContext_1239_ = lean_ctor_get(v_a_1207_, 0);
v_fileName_1240_ = lean_ctor_get(v_toProcessingContext_1239_, 1);
v_fileMap_1241_ = lean_ctor_get(v_toProcessingContext_1239_, 2);
v___x_1242_ = l_Lean_MessageData_nil;
v___x_1243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1243_, 0, v___y_1234_);
v___x_1244_ = lean_unsigned_to_nat(1u);
v___x_1245_ = lean_mk_empty_array_with_capacity(v___x_1244_);
v___x_1246_ = lean_array_push(v___x_1245_, v___x_1243_);
v___x_1247_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1238_);
lean_ctor_set(v___x_1247_, 1, v___x_1242_);
lean_ctor_set(v___x_1247_, 2, v___x_1246_);
v___x_1248_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1248_, 0, v___x_1230_);
lean_ctor_set(v___x_1248_, 1, v___x_1247_);
lean_inc_ref(v_fileMap_1241_);
v___x_1249_ = l_Lean_FileMap_toPosition(v_fileMap_1241_, v_pos_1208_);
v___x_1250_ = 0;
lean_inc_ref(v_fileName_1240_);
v___x_1251_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1251_, 0, v_fileName_1240_);
lean_ctor_set(v___x_1251_, 1, v___x_1249_);
lean_ctor_set(v___x_1251_, 2, v___x_1233_);
lean_ctor_set(v___x_1251_, 3, v___x_1237_);
lean_ctor_set(v___x_1251_, 4, v___x_1248_);
lean_ctor_set_uint8(v___x_1251_, sizeof(void*)*5, v_val_1202_);
lean_ctor_set_uint8(v___x_1251_, sizeof(void*)*5 + 1, v___x_1250_);
lean_ctor_set_uint8(v___x_1251_, sizeof(void*)*5 + 2, v_val_1202_);
v___x_1252_ = l_Lean_MessageLog_add(v___x_1251_, v___x_1225_);
v___y_1214_ = v___y_1221_;
v_msgLog_1215_ = v___x_1252_;
goto v___jp_1213_;
}
else
{
lean_dec(v___y_1234_);
v___y_1214_ = v___y_1221_;
v_msgLog_1215_ = v___x_1225_;
goto v___jp_1213_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed(lean_object* v___x_1258_, lean_object* v___x_1259_, lean_object* v_val_1260_, lean_object* v_val_1261_, lean_object* v_val_1262_, lean_object* v___x_1263_, lean_object* v___x_1264_, lean_object* v_a_1265_, lean_object* v_pos_1266_, lean_object* v___x_1267_, lean_object* v___x_1268_, lean_object* v_infoSt_1269_, lean_object* v___y_1270_){
_start:
{
uint8_t v_val_35816__boxed_1271_; uint8_t v___x_35820__boxed_1272_; lean_object* v_res_1273_; 
v_val_35816__boxed_1271_ = lean_unbox(v_val_1260_);
v___x_35820__boxed_1272_ = lean_unbox(v___x_1264_);
v_res_1273_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4(v___x_1258_, v___x_1259_, v_val_35816__boxed_1271_, v_val_1261_, v_val_1262_, v___x_1263_, v___x_35820__boxed_1272_, v_a_1265_, v_pos_1266_, v___x_1267_, v___x_1268_, v_infoSt_1269_);
lean_dec_ref(v_infoSt_1269_);
lean_dec_ref(v___x_1268_);
lean_dec(v___x_1267_);
lean_dec(v_pos_1266_);
lean_dec_ref(v_a_1265_);
lean_dec_ref(v___x_1263_);
lean_dec_ref(v_val_1262_);
lean_dec(v_val_1261_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(lean_object* v___x_1274_, lean_object* v___x_1275_, lean_object* v___x_1276_, uint8_t v_val_1277_, lean_object* v_as_1278_, size_t v_sz_1279_, size_t v_i_1280_, lean_object* v_b_1281_){
_start:
{
uint8_t v___x_1283_; 
v___x_1283_ = lean_usize_dec_lt(v_i_1280_, v_sz_1279_);
if (v___x_1283_ == 0)
{
lean_dec_ref(v___x_1276_);
lean_dec_ref(v___x_1274_);
return v_b_1281_;
}
else
{
lean_object* v_snd_1284_; lean_object* v___x_1286_; uint8_t v_isShared_1287_; uint8_t v_isSharedCheck_1302_; 
v_snd_1284_ = lean_ctor_get(v_b_1281_, 1);
v_isSharedCheck_1302_ = !lean_is_exclusive(v_b_1281_);
if (v_isSharedCheck_1302_ == 0)
{
lean_object* v_unused_1303_; 
v_unused_1303_ = lean_ctor_get(v_b_1281_, 0);
lean_dec(v_unused_1303_);
v___x_1286_ = v_b_1281_;
v_isShared_1287_ = v_isSharedCheck_1302_;
goto v_resetjp_1285_;
}
else
{
lean_inc(v_snd_1284_);
lean_dec(v_b_1281_);
v___x_1286_ = lean_box(0);
v_isShared_1287_ = v_isSharedCheck_1302_;
goto v_resetjp_1285_;
}
v_resetjp_1285_:
{
lean_object* v_a_1288_; lean_object* v_msg_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; uint8_t v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1297_; 
v_a_1288_ = lean_array_uget_borrowed(v_as_1278_, v_i_1280_);
v_msg_1289_ = lean_ctor_get(v_a_1288_, 1);
v___x_1290_ = lean_box(0);
lean_inc_ref(v___x_1274_);
v___x_1291_ = l_Lean_FileMap_toPosition(v___x_1274_, v___x_1275_);
v___x_1292_ = 0;
v___x_1293_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1289_);
lean_inc_ref(v___x_1276_);
v___x_1294_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1294_, 0, v___x_1276_);
lean_ctor_set(v___x_1294_, 1, v___x_1291_);
lean_ctor_set(v___x_1294_, 2, v___x_1290_);
lean_ctor_set(v___x_1294_, 3, v___x_1293_);
lean_ctor_set(v___x_1294_, 4, v_msg_1289_);
lean_ctor_set_uint8(v___x_1294_, sizeof(void*)*5, v_val_1277_);
lean_ctor_set_uint8(v___x_1294_, sizeof(void*)*5 + 1, v___x_1292_);
lean_ctor_set_uint8(v___x_1294_, sizeof(void*)*5 + 2, v_val_1277_);
v___x_1295_ = l_Lean_MessageLog_add(v___x_1294_, v_snd_1284_);
if (v_isShared_1287_ == 0)
{
lean_ctor_set(v___x_1286_, 1, v___x_1295_);
lean_ctor_set(v___x_1286_, 0, v___x_1290_);
v___x_1297_ = v___x_1286_;
goto v_reusejp_1296_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v___x_1290_);
lean_ctor_set(v_reuseFailAlloc_1301_, 1, v___x_1295_);
v___x_1297_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1296_;
}
v_reusejp_1296_:
{
size_t v___x_1298_; size_t v___x_1299_; 
v___x_1298_ = ((size_t)1ULL);
v___x_1299_ = lean_usize_add(v_i_1280_, v___x_1298_);
v_i_1280_ = v___x_1299_;
v_b_1281_ = v___x_1297_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9___boxed(lean_object* v___x_1304_, lean_object* v___x_1305_, lean_object* v___x_1306_, lean_object* v_val_1307_, lean_object* v_as_1308_, lean_object* v_sz_1309_, lean_object* v_i_1310_, lean_object* v_b_1311_, lean_object* v___y_1312_){
_start:
{
uint8_t v_val_35928__boxed_1313_; size_t v_sz_boxed_1314_; size_t v_i_boxed_1315_; lean_object* v_res_1316_; 
v_val_35928__boxed_1313_ = lean_unbox(v_val_1307_);
v_sz_boxed_1314_ = lean_unbox_usize(v_sz_1309_);
lean_dec(v_sz_1309_);
v_i_boxed_1315_ = lean_unbox_usize(v_i_1310_);
lean_dec(v_i_1310_);
v_res_1316_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(v___x_1304_, v___x_1305_, v___x_1306_, v_val_35928__boxed_1313_, v_as_1308_, v_sz_boxed_1314_, v_i_boxed_1315_, v_b_1311_);
lean_dec_ref(v_as_1308_);
lean_dec(v___x_1305_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(lean_object* v___x_1317_, lean_object* v___x_1318_, lean_object* v___x_1319_, uint8_t v_val_1320_, lean_object* v_as_1321_, size_t v_sz_1322_, size_t v_i_1323_, lean_object* v_b_1324_){
_start:
{
uint8_t v___x_1326_; 
v___x_1326_ = lean_usize_dec_lt(v_i_1323_, v_sz_1322_);
if (v___x_1326_ == 0)
{
lean_dec_ref(v___x_1319_);
lean_dec_ref(v___x_1317_);
return v_b_1324_;
}
else
{
lean_object* v_snd_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1345_; 
v_snd_1327_ = lean_ctor_get(v_b_1324_, 1);
v_isSharedCheck_1345_ = !lean_is_exclusive(v_b_1324_);
if (v_isSharedCheck_1345_ == 0)
{
lean_object* v_unused_1346_; 
v_unused_1346_ = lean_ctor_get(v_b_1324_, 0);
lean_dec(v_unused_1346_);
v___x_1329_ = v_b_1324_;
v_isShared_1330_ = v_isSharedCheck_1345_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_snd_1327_);
lean_dec(v_b_1324_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1345_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v_a_1331_; lean_object* v_msg_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1340_; 
v_a_1331_ = lean_array_uget_borrowed(v_as_1321_, v_i_1323_);
v_msg_1332_ = lean_ctor_get(v_a_1331_, 1);
v___x_1333_ = lean_box(0);
lean_inc_ref(v___x_1317_);
v___x_1334_ = l_Lean_FileMap_toPosition(v___x_1317_, v___x_1318_);
v___x_1335_ = 0;
v___x_1336_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1332_);
lean_inc_ref(v___x_1319_);
v___x_1337_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1337_, 0, v___x_1319_);
lean_ctor_set(v___x_1337_, 1, v___x_1334_);
lean_ctor_set(v___x_1337_, 2, v___x_1333_);
lean_ctor_set(v___x_1337_, 3, v___x_1336_);
lean_ctor_set(v___x_1337_, 4, v_msg_1332_);
lean_ctor_set_uint8(v___x_1337_, sizeof(void*)*5, v_val_1320_);
lean_ctor_set_uint8(v___x_1337_, sizeof(void*)*5 + 1, v___x_1335_);
lean_ctor_set_uint8(v___x_1337_, sizeof(void*)*5 + 2, v_val_1320_);
v___x_1338_ = l_Lean_MessageLog_add(v___x_1337_, v_snd_1327_);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 1, v___x_1338_);
lean_ctor_set(v___x_1329_, 0, v___x_1333_);
v___x_1340_ = v___x_1329_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v___x_1333_);
lean_ctor_set(v_reuseFailAlloc_1344_, 1, v___x_1338_);
v___x_1340_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
size_t v___x_1341_; size_t v___x_1342_; lean_object* v___x_1343_; 
v___x_1341_ = ((size_t)1ULL);
v___x_1342_ = lean_usize_add(v_i_1323_, v___x_1341_);
v___x_1343_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(v___x_1317_, v___x_1318_, v___x_1319_, v_val_1320_, v_as_1321_, v_sz_1322_, v___x_1342_, v___x_1340_);
return v___x_1343_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7___boxed(lean_object* v___x_1347_, lean_object* v___x_1348_, lean_object* v___x_1349_, lean_object* v_val_1350_, lean_object* v_as_1351_, lean_object* v_sz_1352_, lean_object* v_i_1353_, lean_object* v_b_1354_, lean_object* v___y_1355_){
_start:
{
uint8_t v_val_35980__boxed_1356_; size_t v_sz_boxed_1357_; size_t v_i_boxed_1358_; lean_object* v_res_1359_; 
v_val_35980__boxed_1356_ = lean_unbox(v_val_1350_);
v_sz_boxed_1357_ = lean_unbox_usize(v_sz_1352_);
lean_dec(v_sz_1352_);
v_i_boxed_1358_ = lean_unbox_usize(v_i_1353_);
lean_dec(v_i_1353_);
v_res_1359_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(v___x_1347_, v___x_1348_, v___x_1349_, v_val_35980__boxed_1356_, v_as_1351_, v_sz_boxed_1357_, v_i_boxed_1358_, v_b_1354_);
lean_dec_ref(v_as_1351_);
lean_dec(v___x_1348_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(lean_object* v_init_1360_, lean_object* v___x_1361_, lean_object* v___x_1362_, lean_object* v___x_1363_, uint8_t v_val_1364_, lean_object* v_n_1365_, lean_object* v_b_1366_){
_start:
{
if (lean_ptr_tag(v_n_1365_) == 0)
{
lean_object* v_cs_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; size_t v_sz_1371_; size_t v___x_1372_; lean_object* v___x_1373_; lean_object* v_fst_1374_; 
v_cs_1368_ = lean_ctor_get(v_n_1365_, 0);
v___x_1369_ = lean_box(0);
v___x_1370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
lean_ctor_set(v___x_1370_, 1, v_b_1366_);
v_sz_1371_ = lean_array_size(v_cs_1368_);
v___x_1372_ = ((size_t)0ULL);
v___x_1373_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(v_init_1360_, v___x_1361_, v___x_1362_, v___x_1363_, v_val_1364_, v_cs_1368_, v_sz_1371_, v___x_1372_, v___x_1370_);
v_fst_1374_ = lean_ctor_get(v___x_1373_, 0);
if (!lean_is_scalar(v_fst_1374_))
{
lean_object* v_val_1377_; 
lean_inc_ref(v_fst_1374_);
lean_dec_ref(v___x_1373_);
v_val_1377_ = lean_ctor_get(v_fst_1374_, 0);
lean_inc(v_val_1377_);
lean_dec_ref_known(v_fst_1374_, 1);
return v_val_1377_;
}
else
{
lean_object* v_snd_1375_; lean_object* v___x_1376_; 
v_snd_1375_ = lean_ctor_get(v___x_1373_, 1);
lean_inc(v_snd_1375_);
lean_dec_ref(v___x_1373_);
v___x_1376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1376_, 0, v_snd_1375_);
return v___x_1376_;
}
}
else
{
lean_object* v_vs_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; size_t v_sz_1381_; size_t v___x_1382_; lean_object* v___x_1383_; lean_object* v_fst_1384_; 
v_vs_1378_ = lean_ctor_get(v_n_1365_, 0);
v___x_1379_ = lean_box(0);
v___x_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1380_, 0, v___x_1379_);
lean_ctor_set(v___x_1380_, 1, v_b_1366_);
v_sz_1381_ = lean_array_size(v_vs_1378_);
v___x_1382_ = ((size_t)0ULL);
v___x_1383_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(v___x_1361_, v___x_1362_, v___x_1363_, v_val_1364_, v_vs_1378_, v_sz_1381_, v___x_1382_, v___x_1380_);
v_fst_1384_ = lean_ctor_get(v___x_1383_, 0);
if (!lean_is_scalar(v_fst_1384_))
{
lean_object* v_val_1387_; 
lean_inc_ref(v_fst_1384_);
lean_dec_ref(v___x_1383_);
v_val_1387_ = lean_ctor_get(v_fst_1384_, 0);
lean_inc(v_val_1387_);
lean_dec_ref_known(v_fst_1384_, 1);
return v_val_1387_;
}
else
{
lean_object* v_snd_1385_; lean_object* v___x_1386_; 
v_snd_1385_ = lean_ctor_get(v___x_1383_, 1);
lean_inc(v_snd_1385_);
lean_dec_ref(v___x_1383_);
v___x_1386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1386_, 0, v_snd_1385_);
return v___x_1386_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(lean_object* v_init_1388_, lean_object* v___x_1389_, lean_object* v___x_1390_, lean_object* v___x_1391_, uint8_t v_val_1392_, lean_object* v_as_1393_, size_t v_sz_1394_, size_t v_i_1395_, lean_object* v_b_1396_){
_start:
{
uint8_t v___x_1398_; 
v___x_1398_ = lean_usize_dec_lt(v_i_1395_, v_sz_1394_);
if (v___x_1398_ == 0)
{
lean_dec_ref(v___x_1391_);
lean_dec_ref(v___x_1389_);
return v_b_1396_;
}
else
{
lean_object* v_snd_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1417_; 
v_snd_1399_ = lean_ctor_get(v_b_1396_, 1);
v_isSharedCheck_1417_ = !lean_is_exclusive(v_b_1396_);
if (v_isSharedCheck_1417_ == 0)
{
lean_object* v_unused_1418_; 
v_unused_1418_ = lean_ctor_get(v_b_1396_, 0);
lean_dec(v_unused_1418_);
v___x_1401_ = v_b_1396_;
v_isShared_1402_ = v_isSharedCheck_1417_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_snd_1399_);
lean_dec(v_b_1396_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1417_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1403_; lean_object* v_a_1404_; lean_object* v___x_1405_; 
v___x_1403_ = lean_box(0);
v_a_1404_ = lean_array_uget_borrowed(v_as_1393_, v_i_1395_);
lean_inc(v_snd_1399_);
lean_inc_ref(v___x_1391_);
lean_inc_ref(v___x_1389_);
v___x_1405_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1388_, v___x_1389_, v___x_1390_, v___x_1391_, v_val_1392_, v_a_1404_, v_snd_1399_);
if (lean_ptr_tag(v___x_1405_) == 0)
{
lean_object* v___x_1406_; lean_object* v___x_1408_; 
lean_dec_ref(v___x_1391_);
lean_dec_ref(v___x_1389_);
v___x_1406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
if (v_isShared_1402_ == 0)
{
lean_ctor_set(v___x_1401_, 0, v___x_1406_);
v___x_1408_ = v___x_1401_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v___x_1406_);
lean_ctor_set(v_reuseFailAlloc_1409_, 1, v_snd_1399_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
else
{
lean_object* v_a_1410_; lean_object* v___x_1412_; 
lean_dec(v_snd_1399_);
v_a_1410_ = lean_ctor_get(v___x_1405_, 0);
lean_inc(v_a_1410_);
lean_dec_ref_known(v___x_1405_, 1);
if (v_isShared_1402_ == 0)
{
lean_ctor_set(v___x_1401_, 1, v_a_1410_);
lean_ctor_set(v___x_1401_, 0, v___x_1403_);
v___x_1412_ = v___x_1401_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v___x_1403_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v_a_1410_);
v___x_1412_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
size_t v___x_1413_; size_t v___x_1414_; 
v___x_1413_ = ((size_t)1ULL);
v___x_1414_ = lean_usize_add(v_i_1395_, v___x_1413_);
v_i_1395_ = v___x_1414_;
v_b_1396_ = v___x_1412_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6___boxed(lean_object* v_init_1419_, lean_object* v___x_1420_, lean_object* v___x_1421_, lean_object* v___x_1422_, lean_object* v_val_1423_, lean_object* v_as_1424_, lean_object* v_sz_1425_, lean_object* v_i_1426_, lean_object* v_b_1427_, lean_object* v___y_1428_){
_start:
{
uint8_t v_val_36031__boxed_1429_; size_t v_sz_boxed_1430_; size_t v_i_boxed_1431_; lean_object* v_res_1432_; 
v_val_36031__boxed_1429_ = lean_unbox(v_val_1423_);
v_sz_boxed_1430_ = lean_unbox_usize(v_sz_1425_);
lean_dec(v_sz_1425_);
v_i_boxed_1431_ = lean_unbox_usize(v_i_1426_);
lean_dec(v_i_1426_);
v_res_1432_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(v_init_1419_, v___x_1420_, v___x_1421_, v___x_1422_, v_val_36031__boxed_1429_, v_as_1424_, v_sz_boxed_1430_, v_i_boxed_1431_, v_b_1427_);
lean_dec_ref(v_as_1424_);
lean_dec(v___x_1421_);
lean_dec_ref(v_init_1419_);
return v_res_1432_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4___boxed(lean_object* v_init_1433_, lean_object* v___x_1434_, lean_object* v___x_1435_, lean_object* v___x_1436_, lean_object* v_val_1437_, lean_object* v_n_1438_, lean_object* v_b_1439_, lean_object* v___y_1440_){
_start:
{
uint8_t v_val_36047__boxed_1441_; lean_object* v_res_1442_; 
v_val_36047__boxed_1441_ = lean_unbox(v_val_1437_);
v_res_1442_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1433_, v___x_1434_, v___x_1435_, v___x_1436_, v_val_36047__boxed_1441_, v_n_1438_, v_b_1439_);
lean_dec_ref(v_n_1438_);
lean_dec(v___x_1435_);
lean_dec_ref(v_init_1433_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(lean_object* v___x_1443_, lean_object* v___x_1444_, lean_object* v___x_1445_, uint8_t v_val_1446_, lean_object* v_as_1447_, size_t v_sz_1448_, size_t v_i_1449_, lean_object* v_b_1450_){
_start:
{
uint8_t v___x_1452_; 
v___x_1452_ = lean_usize_dec_lt(v_i_1449_, v_sz_1448_);
if (v___x_1452_ == 0)
{
lean_dec_ref(v___x_1445_);
lean_dec_ref(v___x_1443_);
return v_b_1450_;
}
else
{
lean_object* v_snd_1453_; lean_object* v___x_1455_; uint8_t v_isShared_1456_; uint8_t v_isSharedCheck_1471_; 
v_snd_1453_ = lean_ctor_get(v_b_1450_, 1);
v_isSharedCheck_1471_ = !lean_is_exclusive(v_b_1450_);
if (v_isSharedCheck_1471_ == 0)
{
lean_object* v_unused_1472_; 
v_unused_1472_ = lean_ctor_get(v_b_1450_, 0);
lean_dec(v_unused_1472_);
v___x_1455_ = v_b_1450_;
v_isShared_1456_ = v_isSharedCheck_1471_;
goto v_resetjp_1454_;
}
else
{
lean_inc(v_snd_1453_);
lean_dec(v_b_1450_);
v___x_1455_ = lean_box(0);
v_isShared_1456_ = v_isSharedCheck_1471_;
goto v_resetjp_1454_;
}
v_resetjp_1454_:
{
lean_object* v_a_1457_; lean_object* v_msg_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; uint8_t v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1466_; 
v_a_1457_ = lean_array_uget_borrowed(v_as_1447_, v_i_1449_);
v_msg_1458_ = lean_ctor_get(v_a_1457_, 1);
v___x_1459_ = lean_box(0);
lean_inc_ref(v___x_1443_);
v___x_1460_ = l_Lean_FileMap_toPosition(v___x_1443_, v___x_1444_);
v___x_1461_ = 0;
v___x_1462_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1458_);
lean_inc_ref(v___x_1445_);
v___x_1463_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1463_, 0, v___x_1445_);
lean_ctor_set(v___x_1463_, 1, v___x_1460_);
lean_ctor_set(v___x_1463_, 2, v___x_1459_);
lean_ctor_set(v___x_1463_, 3, v___x_1462_);
lean_ctor_set(v___x_1463_, 4, v_msg_1458_);
lean_ctor_set_uint8(v___x_1463_, sizeof(void*)*5, v_val_1446_);
lean_ctor_set_uint8(v___x_1463_, sizeof(void*)*5 + 1, v___x_1461_);
lean_ctor_set_uint8(v___x_1463_, sizeof(void*)*5 + 2, v_val_1446_);
v___x_1464_ = l_Lean_MessageLog_add(v___x_1463_, v_snd_1453_);
if (v_isShared_1456_ == 0)
{
lean_ctor_set(v___x_1455_, 1, v___x_1464_);
lean_ctor_set(v___x_1455_, 0, v___x_1459_);
v___x_1466_ = v___x_1455_;
goto v_reusejp_1465_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v___x_1464_);
v___x_1466_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1465_;
}
v_reusejp_1465_:
{
size_t v___x_1467_; size_t v___x_1468_; 
v___x_1467_ = ((size_t)1ULL);
v___x_1468_ = lean_usize_add(v_i_1449_, v___x_1467_);
v_i_1449_ = v___x_1468_;
v_b_1450_ = v___x_1466_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9___boxed(lean_object* v___x_1473_, lean_object* v___x_1474_, lean_object* v___x_1475_, lean_object* v_val_1476_, lean_object* v_as_1477_, lean_object* v_sz_1478_, lean_object* v_i_1479_, lean_object* v_b_1480_, lean_object* v___y_1481_){
_start:
{
uint8_t v_val_36129__boxed_1482_; size_t v_sz_boxed_1483_; size_t v_i_boxed_1484_; lean_object* v_res_1485_; 
v_val_36129__boxed_1482_ = lean_unbox(v_val_1476_);
v_sz_boxed_1483_ = lean_unbox_usize(v_sz_1478_);
lean_dec(v_sz_1478_);
v_i_boxed_1484_ = lean_unbox_usize(v_i_1479_);
lean_dec(v_i_1479_);
v_res_1485_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(v___x_1473_, v___x_1474_, v___x_1475_, v_val_36129__boxed_1482_, v_as_1477_, v_sz_boxed_1483_, v_i_boxed_1484_, v_b_1480_);
lean_dec_ref(v_as_1477_);
lean_dec(v___x_1474_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(lean_object* v___x_1486_, lean_object* v___x_1487_, lean_object* v___x_1488_, uint8_t v_val_1489_, lean_object* v_as_1490_, size_t v_sz_1491_, size_t v_i_1492_, lean_object* v_b_1493_){
_start:
{
uint8_t v___x_1495_; 
v___x_1495_ = lean_usize_dec_lt(v_i_1492_, v_sz_1491_);
if (v___x_1495_ == 0)
{
lean_dec_ref(v___x_1488_);
lean_dec_ref(v___x_1486_);
return v_b_1493_;
}
else
{
lean_object* v_snd_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1514_; 
v_snd_1496_ = lean_ctor_get(v_b_1493_, 1);
v_isSharedCheck_1514_ = !lean_is_exclusive(v_b_1493_);
if (v_isSharedCheck_1514_ == 0)
{
lean_object* v_unused_1515_; 
v_unused_1515_ = lean_ctor_get(v_b_1493_, 0);
lean_dec(v_unused_1515_);
v___x_1498_ = v_b_1493_;
v_isShared_1499_ = v_isSharedCheck_1514_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_snd_1496_);
lean_dec(v_b_1493_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1514_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v_a_1500_; lean_object* v_msg_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; uint8_t v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1509_; 
v_a_1500_ = lean_array_uget_borrowed(v_as_1490_, v_i_1492_);
v_msg_1501_ = lean_ctor_get(v_a_1500_, 1);
v___x_1502_ = lean_box(0);
lean_inc_ref(v___x_1486_);
v___x_1503_ = l_Lean_FileMap_toPosition(v___x_1486_, v___x_1487_);
v___x_1504_ = 0;
v___x_1505_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1501_);
lean_inc_ref(v___x_1488_);
v___x_1506_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1506_, 0, v___x_1488_);
lean_ctor_set(v___x_1506_, 1, v___x_1503_);
lean_ctor_set(v___x_1506_, 2, v___x_1502_);
lean_ctor_set(v___x_1506_, 3, v___x_1505_);
lean_ctor_set(v___x_1506_, 4, v_msg_1501_);
lean_ctor_set_uint8(v___x_1506_, sizeof(void*)*5, v_val_1489_);
lean_ctor_set_uint8(v___x_1506_, sizeof(void*)*5 + 1, v___x_1504_);
lean_ctor_set_uint8(v___x_1506_, sizeof(void*)*5 + 2, v_val_1489_);
v___x_1507_ = l_Lean_MessageLog_add(v___x_1506_, v_snd_1496_);
if (v_isShared_1499_ == 0)
{
lean_ctor_set(v___x_1498_, 1, v___x_1507_);
lean_ctor_set(v___x_1498_, 0, v___x_1502_);
v___x_1509_ = v___x_1498_;
goto v_reusejp_1508_;
}
else
{
lean_object* v_reuseFailAlloc_1513_; 
v_reuseFailAlloc_1513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1513_, 0, v___x_1502_);
lean_ctor_set(v_reuseFailAlloc_1513_, 1, v___x_1507_);
v___x_1509_ = v_reuseFailAlloc_1513_;
goto v_reusejp_1508_;
}
v_reusejp_1508_:
{
size_t v___x_1510_; size_t v___x_1511_; lean_object* v___x_1512_; 
v___x_1510_ = ((size_t)1ULL);
v___x_1511_ = lean_usize_add(v_i_1492_, v___x_1510_);
v___x_1512_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(v___x_1486_, v___x_1487_, v___x_1488_, v_val_1489_, v_as_1490_, v_sz_1491_, v___x_1511_, v___x_1509_);
return v___x_1512_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5___boxed(lean_object* v___x_1516_, lean_object* v___x_1517_, lean_object* v___x_1518_, lean_object* v_val_1519_, lean_object* v_as_1520_, lean_object* v_sz_1521_, lean_object* v_i_1522_, lean_object* v_b_1523_, lean_object* v___y_1524_){
_start:
{
uint8_t v_val_36181__boxed_1525_; size_t v_sz_boxed_1526_; size_t v_i_boxed_1527_; lean_object* v_res_1528_; 
v_val_36181__boxed_1525_ = lean_unbox(v_val_1519_);
v_sz_boxed_1526_ = lean_unbox_usize(v_sz_1521_);
lean_dec(v_sz_1521_);
v_i_boxed_1527_ = lean_unbox_usize(v_i_1522_);
lean_dec(v_i_1522_);
v_res_1528_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(v___x_1516_, v___x_1517_, v___x_1518_, v_val_36181__boxed_1525_, v_as_1520_, v_sz_boxed_1526_, v_i_boxed_1527_, v_b_1523_);
lean_dec_ref(v_as_1520_);
lean_dec(v___x_1517_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(lean_object* v___x_1529_, lean_object* v___x_1530_, lean_object* v___x_1531_, uint8_t v_val_1532_, lean_object* v_t_1533_, lean_object* v_init_1534_){
_start:
{
lean_object* v_root_1536_; lean_object* v_tail_1537_; lean_object* v___x_1538_; 
v_root_1536_ = lean_ctor_get(v_t_1533_, 0);
v_tail_1537_ = lean_ctor_get(v_t_1533_, 1);
lean_inc_ref(v___x_1531_);
lean_inc_ref(v___x_1529_);
lean_inc_ref(v_init_1534_);
v___x_1538_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1534_, v___x_1529_, v___x_1530_, v___x_1531_, v_val_1532_, v_root_1536_, v_init_1534_);
lean_dec_ref(v_init_1534_);
if (lean_ptr_tag(v___x_1538_) == 0)
{
lean_object* v_a_1539_; 
lean_dec_ref(v___x_1531_);
lean_dec_ref(v___x_1529_);
v_a_1539_ = lean_ctor_get(v___x_1538_, 0);
lean_inc(v_a_1539_);
lean_dec_ref_known(v___x_1538_, 1);
return v_a_1539_;
}
else
{
lean_object* v_a_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; size_t v_sz_1543_; size_t v___x_1544_; lean_object* v___x_1545_; lean_object* v_fst_1546_; 
v_a_1540_ = lean_ctor_get(v___x_1538_, 0);
lean_inc(v_a_1540_);
lean_dec_ref_known(v___x_1538_, 1);
v___x_1541_ = lean_box(0);
v___x_1542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1542_, 0, v___x_1541_);
lean_ctor_set(v___x_1542_, 1, v_a_1540_);
v_sz_1543_ = lean_array_size(v_tail_1537_);
v___x_1544_ = ((size_t)0ULL);
v___x_1545_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(v___x_1529_, v___x_1530_, v___x_1531_, v_val_1532_, v_tail_1537_, v_sz_1543_, v___x_1544_, v___x_1542_);
v_fst_1546_ = lean_ctor_get(v___x_1545_, 0);
if (!lean_is_scalar(v_fst_1546_))
{
lean_object* v_val_1548_; 
lean_inc_ref(v_fst_1546_);
lean_dec_ref(v___x_1545_);
v_val_1548_ = lean_ctor_get(v_fst_1546_, 0);
lean_inc(v_val_1548_);
lean_dec_ref_known(v_fst_1546_, 1);
return v_val_1548_;
}
else
{
lean_object* v_snd_1547_; 
v_snd_1547_ = lean_ctor_get(v___x_1545_, 1);
lean_inc(v_snd_1547_);
lean_dec_ref(v___x_1545_);
return v_snd_1547_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4___boxed(lean_object* v___x_1549_, lean_object* v___x_1550_, lean_object* v___x_1551_, lean_object* v_val_1552_, lean_object* v_t_1553_, lean_object* v_init_1554_, lean_object* v___y_1555_){
_start:
{
uint8_t v_val_36232__boxed_1556_; lean_object* v_res_1557_; 
v_val_36232__boxed_1556_ = lean_unbox(v_val_1552_);
v_res_1557_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(v___x_1549_, v___x_1550_, v___x_1551_, v_val_36232__boxed_1556_, v_t_1553_, v_init_1554_);
lean_dec_ref(v_t_1553_);
lean_dec(v___x_1550_);
return v_res_1557_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0(void){
_start:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1558_ = lean_unsigned_to_nat(1u);
v___x_1559_ = l_Lean_firstFrontendMacroScope;
v___x_1560_ = lean_nat_add(v___x_1559_, v___x_1558_);
return v___x_1560_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4(void){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1567_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_1568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1568_, 0, v___x_1567_);
return v___x_1568_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5(void){
_start:
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
v___x_1569_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4);
v___x_1570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1569_);
lean_ctor_set(v___x_1570_, 1, v___x_1569_);
return v___x_1570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3(lean_object* v_a_1571_, lean_object* v_opts_1572_, lean_object* v___x_1573_, lean_object* v___x_1574_, lean_object* v___x_1575_, size_t v___x_1576_, uint8_t v___x_1577_, lean_object* v_env_1578_, lean_object* v___x_1579_, lean_object* v___x_1580_, lean_object* v_pos_1581_, uint8_t v_val_1582_, lean_object* v___x_1583_, lean_object* v___x_1584_, lean_object* v___x_1585_, lean_object* v___x_1586_, lean_object* v___x_1587_, uint8_t v___x_1588_, lean_object* v_x_1589_){
_start:
{
lean_object* v_toProcessingContext_1591_; lean_object* v_fileName_1592_; lean_object* v_fileMap_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; uint16_t v___x_1598_; uint8_t v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v_fileName_1618_; lean_object* v_fileMap_1619_; lean_object* v_currNamespace_1620_; lean_object* v_openDecls_1621_; lean_object* v_initHeartbeats_1622_; lean_object* v_maxHeartbeats_1623_; lean_object* v_quotContext_1624_; lean_object* v_currMacroScope_1625_; lean_object* v_cancelTk_x3f_1626_; lean_object* v_inheritedTraceOptions_1627_; lean_object* v_currRecDepth_1628_; lean_object* v_ref_1629_; uint8_t v_suppressElabErrors_1630_; uint8_t v_checkDeprecated_1631_; uint8_t v_isRecordingDeps_1632_; lean_object* v___x_1650_; lean_object* v___x_1651_; uint8_t v___y_1653_; lean_object* v_env_1674_; uint8_t v___x_1675_; uint16_t v___x_1676_; uint16_t v___x_1677_; uint16_t v___x_1678_; uint8_t v___x_1679_; 
v_toProcessingContext_1591_ = lean_ctor_get(v_a_1571_, 0);
v_fileName_1592_ = lean_ctor_get(v_toProcessingContext_1591_, 1);
v_fileMap_1593_ = lean_ctor_get(v_toProcessingContext_1591_, 2);
v___x_1594_ = lean_box(0);
v___x_1595_ = l_Lean_Core_getMaxHeartbeats(v_opts_1572_);
v___x_1596_ = l_Lean_firstFrontendMacroScope;
v___x_1597_ = lean_box(0);
v___x_1598_ = l_Lean_OptionFlags_ofOptions(v_opts_1572_);
v___x_1599_ = 0;
v___x_1600_ = lean_unsigned_to_nat(1u);
v___x_1601_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_1602_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
lean_inc(v___x_1573_);
v___x_1603_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1603_, 0, v___x_1573_);
lean_ctor_set(v___x_1603_, 1, v___x_1600_);
lean_ctor_set(v___x_1603_, 2, v___x_1594_);
v___x_1604_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4);
v___x_1605_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5);
v___x_1606_ = lean_mk_empty_array_with_capacity(v___x_1574_);
v___x_1607_ = l_Lean_Options_empty;
lean_inc_n(v___x_1574_, 5);
lean_inc_ref_n(v___x_1606_, 5);
v___x_1608_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1608_, 0, v___x_1606_);
lean_ctor_set(v___x_1608_, 1, v___x_1607_);
lean_ctor_set(v___x_1608_, 2, v___x_1606_);
lean_ctor_set(v___x_1608_, 3, v___x_1574_);
lean_ctor_set(v___x_1608_, 4, v___x_1574_);
lean_ctor_set(v___x_1608_, 5, v___x_1574_);
lean_ctor_set(v___x_1608_, 6, v___x_1606_);
lean_ctor_set(v___x_1608_, 7, v___x_1606_);
v___x_1609_ = lean_mk_empty_array_with_capacity(v___x_1575_);
lean_inc_ref(v___x_1609_);
v___x_1610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1610_, 0, v___x_1609_);
v___x_1611_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1611_, 0, v___x_1610_);
lean_ctor_set(v___x_1611_, 1, v___x_1609_);
lean_ctor_set(v___x_1611_, 2, v___x_1574_);
lean_ctor_set(v___x_1611_, 3, v___x_1574_);
lean_ctor_set_usize(v___x_1611_, 4, v___x_1576_);
v___x_1612_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_1611_, 2);
v___x_1613_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1613_, 0, v___x_1611_);
lean_ctor_set(v___x_1613_, 1, v___x_1611_);
lean_ctor_set(v___x_1613_, 2, v___x_1612_);
v___x_1614_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1614_, 0, v___x_1604_);
lean_ctor_set(v___x_1614_, 1, v___x_1604_);
lean_ctor_set(v___x_1614_, 2, v___x_1611_);
lean_ctor_set_uint8(v___x_1614_, sizeof(void*)*3, v___x_1577_);
lean_inc_ref(v___x_1579_);
v___x_1615_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1615_, 0, v_env_1578_);
lean_ctor_set(v___x_1615_, 1, v___x_1601_);
lean_ctor_set(v___x_1615_, 2, v___x_1602_);
lean_ctor_set(v___x_1615_, 3, v___x_1603_);
lean_ctor_set(v___x_1615_, 4, v___x_1579_);
lean_ctor_set(v___x_1615_, 5, v___x_1605_);
lean_ctor_set(v___x_1615_, 6, v___x_1608_);
lean_ctor_set(v___x_1615_, 7, v___x_1613_);
lean_ctor_set(v___x_1615_, 8, v___x_1614_);
lean_ctor_set(v___x_1615_, 9, v___x_1606_);
v___x_1616_ = lean_st_mk_ref(v___x_1615_);
v___x_1650_ = lean_st_ref_get(v___x_1586_);
v___x_1651_ = lean_st_ref_get(v___x_1616_);
v_env_1674_ = lean_ctor_get(v___x_1651_, 0);
lean_inc_ref(v_env_1674_);
lean_dec(v___x_1651_);
v___x_1675_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1674_);
lean_dec_ref(v_env_1674_);
v___x_1676_ = 512;
v___x_1677_ = lean_uint16_land(v___x_1598_, v___x_1676_);
v___x_1678_ = 0;
v___x_1679_ = lean_uint16_dec_eq(v___x_1677_, v___x_1678_);
if (v___x_1679_ == 0)
{
if (v___x_1675_ == 0)
{
v___y_1653_ = v___x_1588_;
goto v___jp_1652_;
}
else
{
lean_inc(v___x_1574_);
lean_inc(v___x_1573_);
lean_inc_ref(v_fileMap_1593_);
lean_inc_ref(v_fileName_1592_);
v_fileName_1618_ = v_fileName_1592_;
v_fileMap_1619_ = v_fileMap_1593_;
v_currNamespace_1620_ = v___x_1573_;
v_openDecls_1621_ = v___x_1594_;
v_initHeartbeats_1622_ = v___x_1574_;
v_maxHeartbeats_1623_ = v___x_1595_;
v_quotContext_1624_ = v___x_1573_;
v_currMacroScope_1625_ = v___x_1596_;
v_cancelTk_x3f_1626_ = v___x_1587_;
v_inheritedTraceOptions_1627_ = v___x_1650_;
v_currRecDepth_1628_ = v___x_1574_;
v_ref_1629_ = v___x_1597_;
v_suppressElabErrors_1630_ = v_val_1582_;
v_checkDeprecated_1631_ = v___x_1599_;
v_isRecordingDeps_1632_ = v_val_1582_;
goto v___jp_1617_;
}
}
else
{
if (v___x_1675_ == 0)
{
lean_inc(v___x_1574_);
lean_inc(v___x_1573_);
lean_inc_ref(v_fileMap_1593_);
lean_inc_ref(v_fileName_1592_);
v_fileName_1618_ = v_fileName_1592_;
v_fileMap_1619_ = v_fileMap_1593_;
v_currNamespace_1620_ = v___x_1573_;
v_openDecls_1621_ = v___x_1594_;
v_initHeartbeats_1622_ = v___x_1574_;
v_maxHeartbeats_1623_ = v___x_1595_;
v_quotContext_1624_ = v___x_1573_;
v_currMacroScope_1625_ = v___x_1596_;
v_cancelTk_x3f_1626_ = v___x_1587_;
v_inheritedTraceOptions_1627_ = v___x_1650_;
v_currRecDepth_1628_ = v___x_1574_;
v_ref_1629_ = v___x_1597_;
v_suppressElabErrors_1630_ = v_val_1582_;
v_checkDeprecated_1631_ = v___x_1599_;
v_isRecordingDeps_1632_ = v_val_1582_;
goto v___jp_1617_;
}
else
{
v___y_1653_ = v_val_1582_;
goto v___jp_1652_;
}
}
v___jp_1617_:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___y_1637_; uint8_t v___y_1638_; 
v___x_1633_ = l_Lean_maxRecDepth;
v___x_1634_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(v_opts_1572_, v___x_1633_);
lean_inc(v_currMacroScope_1625_);
lean_inc(v_openDecls_1621_);
v___x_1635_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1635_, 0, v_fileName_1618_);
lean_ctor_set(v___x_1635_, 1, v_fileMap_1619_);
lean_ctor_set(v___x_1635_, 2, v_opts_1572_);
lean_ctor_set(v___x_1635_, 3, v___x_1634_);
lean_ctor_set(v___x_1635_, 4, v_currNamespace_1620_);
lean_ctor_set(v___x_1635_, 5, v_openDecls_1621_);
lean_ctor_set(v___x_1635_, 6, v_initHeartbeats_1622_);
lean_ctor_set(v___x_1635_, 7, v_maxHeartbeats_1623_);
lean_ctor_set(v___x_1635_, 8, v_quotContext_1624_);
lean_ctor_set(v___x_1635_, 9, v_currMacroScope_1625_);
lean_ctor_set(v___x_1635_, 10, v_cancelTk_x3f_1626_);
lean_ctor_set(v___x_1635_, 11, v_inheritedTraceOptions_1627_);
lean_inc(v_ref_1629_);
v___x_1636_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1636_, 0, v___x_1635_);
lean_ctor_set(v___x_1636_, 1, v_currRecDepth_1628_);
lean_ctor_set(v___x_1636_, 2, v_ref_1629_);
lean_ctor_set_uint16(v___x_1636_, sizeof(void*)*3, v___x_1598_);
lean_ctor_set_uint8(v___x_1636_, sizeof(void*)*3 + 2, v_suppressElabErrors_1630_);
lean_ctor_set_uint8(v___x_1636_, sizeof(void*)*3 + 3, v_checkDeprecated_1631_);
lean_ctor_set_uint8(v___x_1636_, sizeof(void*)*3 + 4, v_isRecordingDeps_1632_);
{
struct lean_results_1 _res = l_Lean_Language_SnapshotTree_trace(v___x_1580_, v___x_1636_, v___x_1616_);
v___y_1637_ = _res.v0;
v___y_1638_ = _res.v1;
}
lean_dec_ref_known(v___x_1636_, 3);
lean_dec(v___y_1637_);
if (v___y_1638_ == 0)
{
lean_object* v___x_1639_; lean_object* v_traceState_1640_; lean_object* v_traces_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; 
lean_dec_ref(v___x_1585_);
v___x_1639_ = lean_st_ref_get(v___x_1616_);
lean_dec(v___x_1616_);
v_traceState_1640_ = lean_ctor_get(v___x_1639_, 4);
lean_inc_ref(v_traceState_1640_);
lean_dec(v___x_1639_);
v_traces_1641_ = lean_ctor_get(v_traceState_1640_, 0);
lean_inc_ref(v_traces_1641_);
lean_dec_ref(v_traceState_1640_);
v___x_1642_ = l_Lean_MessageLog_empty;
lean_inc_ref(v_fileName_1592_);
lean_inc_ref(v_fileMap_1593_);
v___x_1643_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(v_fileMap_1593_, v_pos_1581_, v_fileName_1592_, v_val_1582_, v_traces_1641_, v___x_1642_);
lean_dec_ref(v_traces_1641_);
v___x_1644_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v___x_1643_);
v___x_1645_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1645_, 0, v___x_1583_);
lean_ctor_set(v___x_1645_, 1, v___x_1644_);
lean_ctor_set(v___x_1645_, 2, v___x_1584_);
lean_ctor_set(v___x_1645_, 3, v___x_1579_);
lean_ctor_set_uint8(v___x_1645_, sizeof(void*)*4, v_val_1582_);
v___x_1646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1646_, 0, v___x_1645_);
lean_ctor_set(v___x_1646_, 1, v___x_1606_);
v___x_1647_ = lean_task_pure(v___x_1646_);
return v___x_1647_;
}
else
{
lean_object* v___x_1648_; lean_object* v___x_1649_; 
lean_dec(v___x_1616_);
lean_dec(v___x_1584_);
lean_dec_ref(v___x_1583_);
lean_dec_ref(v___x_1579_);
v___x_1648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1585_);
lean_ctor_set(v___x_1648_, 1, v___x_1606_);
v___x_1649_ = lean_task_pure(v___x_1648_);
return v___x_1649_;
}
}
v___jp_1652_:
{
lean_object* v___x_1654_; lean_object* v_env_1655_; lean_object* v_nextMacroScope_1656_; lean_object* v_ngen_1657_; lean_object* v_auxDeclNGen_1658_; lean_object* v_traceState_1659_; lean_object* v_recordedDeps_1660_; lean_object* v_messages_1661_; lean_object* v_infoState_1662_; lean_object* v_snapshotTasks_1663_; lean_object* v___x_1665_; uint8_t v_isShared_1666_; uint8_t v_isSharedCheck_1672_; 
v___x_1654_ = lean_st_ref_take(v___x_1616_);
v_env_1655_ = lean_ctor_get(v___x_1654_, 0);
v_nextMacroScope_1656_ = lean_ctor_get(v___x_1654_, 1);
v_ngen_1657_ = lean_ctor_get(v___x_1654_, 2);
v_auxDeclNGen_1658_ = lean_ctor_get(v___x_1654_, 3);
v_traceState_1659_ = lean_ctor_get(v___x_1654_, 4);
v_recordedDeps_1660_ = lean_ctor_get(v___x_1654_, 6);
v_messages_1661_ = lean_ctor_get(v___x_1654_, 7);
v_infoState_1662_ = lean_ctor_get(v___x_1654_, 8);
v_snapshotTasks_1663_ = lean_ctor_get(v___x_1654_, 9);
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1654_);
if (v_isSharedCheck_1672_ == 0)
{
lean_object* v_unused_1673_; 
v_unused_1673_ = lean_ctor_get(v___x_1654_, 5);
lean_dec(v_unused_1673_);
v___x_1665_ = v___x_1654_;
v_isShared_1666_ = v_isSharedCheck_1672_;
goto v_resetjp_1664_;
}
else
{
lean_inc(v_snapshotTasks_1663_);
lean_inc(v_infoState_1662_);
lean_inc(v_messages_1661_);
lean_inc(v_recordedDeps_1660_);
lean_inc(v_traceState_1659_);
lean_inc(v_auxDeclNGen_1658_);
lean_inc(v_ngen_1657_);
lean_inc(v_nextMacroScope_1656_);
lean_inc(v_env_1655_);
lean_dec(v___x_1654_);
v___x_1665_ = lean_box(0);
v_isShared_1666_ = v_isSharedCheck_1672_;
goto v_resetjp_1664_;
}
v_resetjp_1664_:
{
lean_object* v___x_1667_; lean_object* v___x_1669_; 
v___x_1667_ = l_Lean_Kernel_enableDiag(v_env_1655_, v___y_1653_);
if (v_isShared_1666_ == 0)
{
lean_ctor_set(v___x_1665_, 5, v___x_1605_);
lean_ctor_set(v___x_1665_, 0, v___x_1667_);
v___x_1669_ = v___x_1665_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1667_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_nextMacroScope_1656_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_ngen_1657_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v_auxDeclNGen_1658_);
lean_ctor_set(v_reuseFailAlloc_1671_, 4, v_traceState_1659_);
lean_ctor_set(v_reuseFailAlloc_1671_, 5, v___x_1605_);
lean_ctor_set(v_reuseFailAlloc_1671_, 6, v_recordedDeps_1660_);
lean_ctor_set(v_reuseFailAlloc_1671_, 7, v_messages_1661_);
lean_ctor_set(v_reuseFailAlloc_1671_, 8, v_infoState_1662_);
lean_ctor_set(v_reuseFailAlloc_1671_, 9, v_snapshotTasks_1663_);
v___x_1669_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
lean_object* v___x_1670_; 
v___x_1670_ = lean_st_ref_put(v___x_1616_, v___x_1669_);
lean_inc(v___x_1574_);
lean_inc(v___x_1573_);
lean_inc_ref(v_fileMap_1593_);
lean_inc_ref(v_fileName_1592_);
v_fileName_1618_ = v_fileName_1592_;
v_fileMap_1619_ = v_fileMap_1593_;
v_currNamespace_1620_ = v___x_1573_;
v_openDecls_1621_ = v___x_1594_;
v_initHeartbeats_1622_ = v___x_1574_;
v_maxHeartbeats_1623_ = v___x_1595_;
v_quotContext_1624_ = v___x_1573_;
v_currMacroScope_1625_ = v___x_1596_;
v_cancelTk_x3f_1626_ = v___x_1587_;
v_inheritedTraceOptions_1627_ = v___x_1650_;
v_currRecDepth_1628_ = v___x_1574_;
v_ref_1629_ = v___x_1597_;
v_suppressElabErrors_1630_ = v_val_1582_;
v_checkDeprecated_1631_ = v___x_1599_;
v_isRecordingDeps_1632_ = v_val_1582_;
goto v___jp_1617_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed(lean_object** _args){
lean_object* v_a_1680_ = _args[0];
lean_object* v_opts_1681_ = _args[1];
lean_object* v___x_1682_ = _args[2];
lean_object* v___x_1683_ = _args[3];
lean_object* v___x_1684_ = _args[4];
lean_object* v___x_1685_ = _args[5];
lean_object* v___x_1686_ = _args[6];
lean_object* v_env_1687_ = _args[7];
lean_object* v___x_1688_ = _args[8];
lean_object* v___x_1689_ = _args[9];
lean_object* v_pos_1690_ = _args[10];
lean_object* v_val_1691_ = _args[11];
lean_object* v___x_1692_ = _args[12];
lean_object* v___x_1693_ = _args[13];
lean_object* v___x_1694_ = _args[14];
lean_object* v___x_1695_ = _args[15];
lean_object* v___x_1696_ = _args[16];
lean_object* v___x_1697_ = _args[17];
lean_object* v_x_1698_ = _args[18];
lean_object* v___y_1699_ = _args[19];
_start:
{
size_t v___x_36294__boxed_1700_; uint8_t v___x_36295__boxed_1701_; uint8_t v_val_36298__boxed_1702_; uint8_t v___x_36304__boxed_1703_; lean_object* v_res_1704_; 
v___x_36294__boxed_1700_ = lean_unbox_usize(v___x_1685_);
lean_dec(v___x_1685_);
v___x_36295__boxed_1701_ = lean_unbox(v___x_1686_);
v_val_36298__boxed_1702_ = lean_unbox(v_val_1691_);
v___x_36304__boxed_1703_ = lean_unbox(v___x_1697_);
v_res_1704_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3(v_a_1680_, v_opts_1681_, v___x_1682_, v___x_1683_, v___x_1684_, v___x_36294__boxed_1700_, v___x_36295__boxed_1701_, v_env_1687_, v___x_1688_, v___x_1689_, v_pos_1690_, v_val_36298__boxed_1702_, v___x_1692_, v___x_1693_, v___x_1694_, v___x_1695_, v___x_1696_, v___x_36304__boxed_1703_, v_x_1698_);
lean_dec(v___x_1695_);
lean_dec(v_pos_1690_);
lean_dec(v___x_1684_);
lean_dec_ref(v_a_1680_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2(lean_object* v_a_1705_, lean_object* v___x_1706_, lean_object* v_parserState_1707_, lean_object* v_x_1708_){
_start:
{
lean_object* v_toProcessingContext_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; 
v_toProcessingContext_1709_ = lean_ctor_get(v_a_1705_, 0);
v___x_1710_ = l_Lean_MessageLog_empty;
lean_inc_ref(v_toProcessingContext_1709_);
v___x_1711_ = l_Lean_Parser_parseCommand(v_toProcessingContext_1709_, v___x_1706_, v_parserState_1707_, v___x_1710_);
return v___x_1711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2___boxed(lean_object* v_a_1712_, lean_object* v___x_1713_, lean_object* v_parserState_1714_, lean_object* v_x_1715_){
_start:
{
lean_object* v_res_1716_; 
v_res_1716_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2(v_a_1712_, v___x_1713_, v_parserState_1714_, v_x_1715_);
lean_dec_ref(v_a_1712_);
return v_res_1716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(lean_object* v_as_1718_, size_t v_i_1719_, size_t v_stop_1720_, lean_object* v_b_1721_){
_start:
{
uint8_t v___x_1723_; 
v___x_1723_ = lean_usize_dec_eq(v_i_1719_, v_stop_1720_);
if (v___x_1723_ == 0)
{
lean_object* v___f_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; size_t v___x_1727_; size_t v___x_1728_; 
v___f_1724_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___closed__0));
v___x_1725_ = lean_array_uget_borrowed(v_as_1718_, v_i_1719_);
lean_inc(v___x_1725_);
v___x_1726_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___f_1724_, v___x_1725_);
v___x_1727_ = ((size_t)1ULL);
v___x_1728_ = lean_usize_add(v_i_1719_, v___x_1727_);
v_i_1719_ = v___x_1728_;
v_b_1721_ = v___x_1726_;
goto _start;
}
else
{
return v_b_1721_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___boxed(lean_object* v_as_1730_, lean_object* v_i_1731_, lean_object* v_stop_1732_, lean_object* v_b_1733_, lean_object* v___y_1734_){
_start:
{
size_t v_i_boxed_1735_; size_t v_stop_boxed_1736_; lean_object* v_res_1737_; 
v_i_boxed_1735_ = lean_unbox_usize(v_i_1731_);
lean_dec(v_i_1731_);
v_stop_boxed_1736_ = lean_unbox_usize(v_stop_1732_);
lean_dec(v_stop_1732_);
v_res_1737_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_as_1730_, v_i_boxed_1735_, v_stop_boxed_1736_, v_b_1733_);
lean_dec_ref(v_as_1730_);
return v_res_1737_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0___boxed(lean_object* v_oldResult_1738_, lean_object* v_stx_1739_, lean_object* v_revCmds_1740_, lean_object* v_newParserState_1741_, lean_object* v_val_1742_, lean_object* v_sync_1743_, lean_object* v_val_1744_, lean_object* v_a_1745_, lean_object* v_oldNext_1746_, lean_object* v___y_1747_){
_start:
{
uint8_t v_sync_boxed_1748_; lean_object* v_res_1749_; 
v_sync_boxed_1748_ = lean_unbox(v_sync_1743_);
v_res_1749_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0(v_oldResult_1738_, v_stx_1739_, v_revCmds_1740_, v_newParserState_1741_, v_val_1742_, v_sync_boxed_1748_, v_val_1744_, v_a_1745_, v_oldNext_1746_);
lean_dec_ref(v_a_1745_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1(lean_object* v_val_1750_, lean_object* v_stx_1751_, lean_object* v_revCmds_1752_, lean_object* v_newParserState_1753_, lean_object* v_val_1754_, uint8_t v_sync_1755_, lean_object* v_val_1756_, lean_object* v_a_1757_, lean_object* v_oldResult_1758_){
_start:
{
lean_object* v_task_1760_; lean_object* v___x_1761_; lean_object* v___f_1762_; lean_object* v___x_1763_; uint8_t v___x_1764_; lean_object* v___x_1765_; 
v_task_1760_ = lean_ctor_get(v_val_1750_, 3);
lean_inc_ref(v_task_1760_);
lean_dec_ref(v_val_1750_);
v___x_1761_ = lean_box(v_sync_1755_);
lean_inc_ref(v_a_1757_);
v___f_1762_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0___boxed), 10, 8);
lean_closure_set(v___f_1762_, 0, v_oldResult_1758_);
lean_closure_set(v___f_1762_, 1, v_stx_1751_);
lean_closure_set(v___f_1762_, 2, v_revCmds_1752_);
lean_closure_set(v___f_1762_, 3, v_newParserState_1753_);
lean_closure_set(v___f_1762_, 4, v_val_1754_);
lean_closure_set(v___f_1762_, 5, v___x_1761_);
lean_closure_set(v___f_1762_, 6, v_val_1756_);
lean_closure_set(v___f_1762_, 7, v_a_1757_);
v___x_1763_ = lean_unsigned_to_nat(0u);
v___x_1764_ = 1;
v___x_1765_ = l_BaseIO_chainTask___redArg(v_task_1760_, v___f_1762_, v___x_1763_, v___x_1764_);
return v___x_1765_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1___boxed(lean_object* v_val_1766_, lean_object* v_stx_1767_, lean_object* v_revCmds_1768_, lean_object* v_newParserState_1769_, lean_object* v_val_1770_, lean_object* v_sync_1771_, lean_object* v_val_1772_, lean_object* v_a_1773_, lean_object* v_oldResult_1774_, lean_object* v___y_1775_){
_start:
{
uint8_t v_sync_boxed_1776_; lean_object* v_res_1777_; 
v_sync_boxed_1776_ = lean_unbox(v_sync_1771_);
v_res_1777_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1(v_val_1766_, v_stx_1767_, v_revCmds_1768_, v_newParserState_1769_, v_val_1770_, v_sync_boxed_1776_, v_val_1772_, v_a_1773_, v_oldResult_1774_);
lean_dec_ref(v_a_1773_);
return v_res_1777_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2(void){
_start:
{
lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1785_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__1));
v___x_1786_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1787_ = l_Lean_Name_append(v___x_1786_, v___x_1785_);
return v___x_1787_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3(void){
_start:
{
lean_object* v___x_1788_; lean_object* v___x_1789_; 
v___x_1788_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1789_, 0, v___x_1788_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(lean_object* v___x_1791_, lean_object* v_val_1792_, lean_object* v_fst_1793_, lean_object* v_revCmds_1794_, lean_object* v_fst_1795_, uint8_t v_val_1796_, lean_object* v_a_1797_, lean_object* v_snd_1798_, lean_object* v___x_1799_, uint8_t v___x_1800_, lean_object* v_fst_1801_, lean_object* v_val_1802_, lean_object* v_val_1803_, lean_object* v___x_1804_, lean_object* v___f_1805_, lean_object* v___f_1806_, lean_object* v___f_1807_, lean_object* v_pos_1808_, lean_object* v_cmdState_1809_, lean_object* v_val_1810_, lean_object* v___x_1811_, lean_object* v_opts_1812_, lean_object* v___x_1813_, lean_object* v_snd_1814_, lean_object* v_prom_1815_, lean_object* v_old_x3f_1816_, lean_object* v_parseCancelTk_1817_, lean_object* v_next_x3f_1818_){
_start:
{
lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___y_1825_; lean_object* v_snapshotTasks_1826_; lean_object* v_traceTask_1827_; lean_object* v___y_1838_; lean_object* v___y_1839_; lean_object* v___y_1840_; lean_object* v___y_1841_; lean_object* v___y_1842_; lean_object* v___y_1843_; size_t v___y_1849_; lean_object* v___y_1850_; lean_object* v___y_1851_; lean_object* v___y_1852_; lean_object* v___y_1853_; lean_object* v___y_1854_; lean_object* v___y_1855_; lean_object* v___y_1856_; lean_object* v___y_1857_; lean_object* v___y_1858_; lean_object* v___y_1859_; lean_object* v___y_1860_; lean_object* v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1863_; lean_object* v___y_1864_; lean_object* v___y_1865_; lean_object* v_env_1866_; lean_object* v_messages_1867_; lean_object* v_scopes_1868_; lean_object* v_infoState_1869_; lean_object* v_traceState_1870_; lean_object* v_snapshotTasks_1871_; lean_object* v_codeQualityEntryTasks_1872_; lean_object* v___y_1873_; lean_object* v___y_1874_; lean_object* v___y_1875_; lean_object* v___y_1876_; lean_object* v___y_1877_; lean_object* v_reportedCmdState_1878_; size_t v___y_1913_; lean_object* v___y_1914_; lean_object* v___y_1915_; lean_object* v___y_1916_; lean_object* v___y_1917_; lean_object* v___y_1918_; lean_object* v___y_1919_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v___y_1929_; lean_object* v___y_1930_; lean_object* v___y_1931_; lean_object* v___y_1932_; lean_object* v___y_1933_; lean_object* v___y_1934_; lean_object* v_reportedCmdState_1935_; size_t v___y_1944_; lean_object* v___y_1945_; lean_object* v___y_1946_; lean_object* v___y_1947_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v___y_1951_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1993_; 
if (!lean_is_scalar(v_next_x3f_1818_))
{
lean_object* v_toProcessingContext_2047_; lean_object* v_val_2048_; lean_object* v_pos_2049_; lean_object* v_endPos_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; 
v_toProcessingContext_2047_ = lean_ctor_get(v_a_1797_, 0);
v_val_2048_ = lean_ctor_get(v_next_x3f_1818_, 0);
v_pos_2049_ = lean_ctor_get(v_fst_1795_, 0);
v_endPos_2050_ = lean_ctor_get(v_toProcessingContext_2047_, 3);
v___x_2051_ = lean_box(0);
lean_inc(v_endPos_2050_);
lean_inc(v_pos_2049_);
v___x_2052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2052_, 0, v_pos_2049_);
lean_ctor_set(v___x_2052_, 1, v_endPos_2050_);
v___x_2053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2053_, 0, v___x_2052_);
v___x_2054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2054_, 0, v_parseCancelTk_1817_);
v___x_2055_ = l_IO_Promise_result_x21___redArg(v_val_2048_);
v___x_2056_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2056_, 0, v___x_2051_);
lean_ctor_set(v___x_2056_, 1, v___x_2053_);
lean_ctor_set(v___x_2056_, 2, v___x_2054_);
lean_ctor_set(v___x_2056_, 3, v___x_2055_);
v___x_2057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2057_, 0, v___x_2056_);
v___y_1993_ = v___x_2057_;
goto v___jp_1992_;
}
else
{
lean_object* v___x_2046_; 
lean_dec_ref(v_parseCancelTk_1817_);
v___x_2046_ = lean_box(0);
v___y_1993_ = v___x_2046_;
goto v___jp_1992_;
}
v___jp_1820_:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1828_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1828_, 0, v___y_1821_);
lean_ctor_set(v___x_1828_, 1, v___x_1791_);
lean_ctor_set(v___x_1828_, 2, v___y_1823_);
lean_ctor_set(v___x_1828_, 3, v_traceTask_1827_);
v___x_1829_ = lean_array_push(v_snapshotTasks_1826_, v___x_1828_);
v___x_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___y_1824_);
lean_ctor_set(v___x_1830_, 1, v___x_1829_);
v___x_1831_ = lean_io_promise_resolve(v___x_1830_, v_val_1792_);
if (lean_obj_tag(v_next_x3f_1818_) == 1)
{
lean_object* v_val_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
v_val_1832_ = lean_ctor_get(v_next_x3f_1818_, 0);
lean_inc(v_val_1832_);
lean_dec_ref_known(v_next_x3f_1818_, 1);
v___x_1833_ = lean_box(0);
v___x_1834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1834_, 0, v_fst_1793_);
lean_ctor_set(v___x_1834_, 1, v_revCmds_1794_);
v___x_1835_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_1833_, v_fst_1795_, v___y_1825_, v_val_1832_, v_val_1796_, v___y_1822_, v___x_1834_, v_a_1797_);
return v___x_1835_;
}
else
{
lean_object* v___x_1836_; 
lean_dec_ref(v___y_1825_);
lean_dec_ref(v___y_1822_);
lean_dec(v_next_x3f_1818_);
lean_dec_ref(v_fst_1795_);
lean_dec(v_revCmds_1794_);
lean_dec(v_fst_1793_);
v___x_1836_ = lean_box(0);
return v___x_1836_;
}
}
v___jp_1837_:
{
lean_object* v_snapshotTasks_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v_snapshotTasks_1844_ = lean_ctor_get(v___y_1843_, 10);
lean_inc_ref(v_snapshotTasks_1844_);
v___x_1845_ = lean_mk_empty_array_with_capacity(v___y_1839_);
lean_dec(v___y_1839_);
lean_inc_ref(v___y_1842_);
v___x_1846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1846_, 0, v___y_1842_);
lean_ctor_set(v___x_1846_, 1, v___x_1845_);
v___x_1847_ = lean_task_pure(v___x_1846_);
v___y_1821_ = v___y_1838_;
v___y_1822_ = v___y_1840_;
v___y_1823_ = v___y_1841_;
v___y_1824_ = v___y_1842_;
v___y_1825_ = v___y_1843_;
v_snapshotTasks_1826_ = v_snapshotTasks_1844_;
v_traceTask_1827_ = v___x_1847_;
goto v___jp_1820_;
}
v___jp_1848_:
{
lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v_opts_1888_; uint8_t v_hasTrace_1889_; 
v___x_1879_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_messages_1867_);
v___x_1880_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1880_, 0, v___y_1863_);
lean_ctor_set(v___x_1880_, 1, v___x_1879_);
lean_ctor_set(v___x_1880_, 2, v___y_1873_);
lean_ctor_set(v___x_1880_, 3, v_traceState_1870_);
lean_ctor_set_uint8(v___x_1880_, sizeof(void*)*4, v_val_1796_);
v___x_1881_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1880_);
lean_ctor_set(v___x_1881_, 1, v_reportedCmdState_1878_);
lean_ctor_set(v___x_1881_, 2, v_codeQualityEntryTasks_1872_);
v___x_1882_ = lean_io_promise_resolve(v___x_1881_, v_val_1803_);
v___x_1883_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_1869_);
lean_inc(v___y_1876_);
v___x_1884_ = l_BaseIO_chainTask___redArg(v___x_1883_, v___y_1859_, v___y_1876_, v___x_1800_);
v___x_1885_ = l_Lean_inheritedTraceOptions;
v___x_1886_ = lean_st_ref_get(v___x_1885_);
v___x_1887_ = l_List_head_x21___redArg(v___x_1804_, v_scopes_1868_);
lean_dec(v_scopes_1868_);
lean_dec_ref(v___x_1804_);
v_opts_1888_ = lean_ctor_get(v___x_1887_, 1);
lean_inc_ref(v_opts_1888_);
lean_dec(v___x_1887_);
v_hasTrace_1889_ = lean_ctor_get_uint8(v_opts_1888_, sizeof(void*)*1);
if (v_hasTrace_1889_ == 0)
{
lean_dec_ref(v_opts_1888_);
lean_dec(v___x_1886_);
lean_dec(v___y_1877_);
lean_dec_ref(v___y_1875_);
lean_dec_ref(v___y_1874_);
lean_dec_ref(v_snapshotTasks_1871_);
lean_dec_ref(v_env_1866_);
lean_dec_ref(v___y_1860_);
lean_dec(v___y_1858_);
lean_dec(v___y_1856_);
lean_dec(v___y_1855_);
lean_dec_ref(v___y_1854_);
lean_dec(v___y_1853_);
lean_dec_ref(v___y_1852_);
lean_dec(v___y_1850_);
lean_dec(v_pos_1808_);
lean_dec_ref(v___f_1807_);
lean_dec_ref(v___f_1806_);
lean_dec_ref(v___f_1805_);
lean_dec(v___x_1799_);
v___y_1838_ = v___y_1857_;
v___y_1839_ = v___y_1876_;
v___y_1840_ = v___y_1861_;
v___y_1841_ = v___y_1862_;
v___y_1842_ = v___y_1864_;
v___y_1843_ = v___y_1865_;
goto v___jp_1837_;
}
else
{
lean_object* v___x_1890_; uint8_t v___x_1891_; 
v___x_1890_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2);
v___x_1891_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1886_, v_opts_1888_, v___x_1890_);
lean_dec(v___x_1886_);
if (v___x_1891_ == 0)
{
lean_dec_ref(v_opts_1888_);
lean_dec(v___y_1877_);
lean_dec_ref(v___y_1875_);
lean_dec_ref(v___y_1874_);
lean_dec_ref(v_snapshotTasks_1871_);
lean_dec_ref(v_env_1866_);
lean_dec_ref(v___y_1860_);
lean_dec(v___y_1858_);
lean_dec(v___y_1856_);
lean_dec(v___y_1855_);
lean_dec_ref(v___y_1854_);
lean_dec(v___y_1853_);
lean_dec_ref(v___y_1852_);
lean_dec(v___y_1850_);
lean_dec(v_pos_1808_);
lean_dec_ref(v___f_1807_);
lean_dec_ref(v___f_1806_);
lean_dec_ref(v___f_1805_);
lean_dec(v___x_1799_);
v___y_1838_ = v___y_1857_;
v___y_1839_ = v___y_1876_;
v___y_1840_ = v___y_1861_;
v___y_1841_ = v___y_1862_;
v___y_1842_ = v___y_1864_;
v___y_1843_ = v___y_1865_;
goto v___jp_1837_;
}
else
{
lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___f_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
lean_inc_n(v___y_1876_, 3);
v___x_1892_ = lean_task_map(v___f_1805_, v___y_1874_, v___y_1876_, v___x_1800_);
lean_inc_n(v___y_1862_, 3);
lean_inc_n(v___y_1858_, 2);
lean_inc_n(v___y_1877_, 2);
v___x_1893_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1893_, 0, v___y_1877_);
lean_ctor_set(v___x_1893_, 1, v___y_1858_);
lean_ctor_set(v___x_1893_, 2, v___y_1862_);
lean_ctor_set(v___x_1893_, 3, v___x_1892_);
v___x_1894_ = lean_task_map(v___f_1806_, v___y_1860_, v___y_1876_, v___x_1800_);
v___x_1895_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1895_, 0, v___y_1877_);
lean_ctor_set(v___x_1895_, 1, v___y_1858_);
lean_ctor_set(v___x_1895_, 2, v___y_1862_);
lean_ctor_set(v___x_1895_, 3, v___x_1894_);
v___x_1896_ = lean_task_map(v___f_1807_, v___y_1875_, v___y_1876_, v___x_1800_);
v___x_1897_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1897_, 0, v___y_1877_);
lean_ctor_set(v___x_1897_, 1, v___y_1858_);
lean_ctor_set(v___x_1897_, 2, v___y_1862_);
lean_ctor_set(v___x_1897_, 3, v___x_1896_);
v___x_1898_ = lean_unsigned_to_nat(3u);
v___x_1899_ = lean_mk_empty_array_with_capacity(v___x_1898_);
v___x_1900_ = lean_array_push(v___x_1899_, v___x_1893_);
v___x_1901_ = lean_array_push(v___x_1900_, v___x_1895_);
v___x_1902_ = lean_array_push(v___x_1901_, v___x_1897_);
v___x_1903_ = l_Array_append___redArg(v___x_1902_, v_snapshotTasks_1871_);
lean_inc_ref(v___y_1864_);
v___x_1904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1904_, 0, v___y_1864_);
lean_ctor_set(v___x_1904_, 1, v___x_1903_);
v___x_1905_ = lean_box_usize(v___y_1849_);
v___x_1906_ = lean_box(v___x_1800_);
v___x_1907_ = lean_box(v_val_1796_);
v___x_1908_ = lean_box(v___x_1891_);
lean_inc_ref(v___x_1904_);
lean_inc_ref(v___y_1851_);
lean_inc_ref(v_a_1797_);
v___f_1909_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed), 20, 18);
lean_closure_set(v___f_1909_, 0, v_a_1797_);
lean_closure_set(v___f_1909_, 1, v_opts_1888_);
lean_closure_set(v___f_1909_, 2, v___x_1799_);
lean_closure_set(v___f_1909_, 3, v___y_1850_);
lean_closure_set(v___f_1909_, 4, v___y_1856_);
lean_closure_set(v___f_1909_, 5, v___x_1905_);
lean_closure_set(v___f_1909_, 6, v___x_1906_);
lean_closure_set(v___f_1909_, 7, v_env_1866_);
lean_closure_set(v___f_1909_, 8, v___y_1851_);
lean_closure_set(v___f_1909_, 9, v___x_1904_);
lean_closure_set(v___f_1909_, 10, v_pos_1808_);
lean_closure_set(v___f_1909_, 11, v___x_1907_);
lean_closure_set(v___f_1909_, 12, v___y_1852_);
lean_closure_set(v___f_1909_, 13, v___y_1855_);
lean_closure_set(v___f_1909_, 14, v___y_1854_);
lean_closure_set(v___f_1909_, 15, v___x_1885_);
lean_closure_set(v___f_1909_, 16, v___y_1853_);
lean_closure_set(v___f_1909_, 17, v___x_1908_);
v___x_1910_ = l_Lean_Language_SnapshotTree_waitAll(v___x_1904_);
v___x_1911_ = lean_io_bind_task(v___x_1910_, v___f_1909_, v___y_1876_, v_val_1796_);
v___y_1821_ = v___y_1857_;
v___y_1822_ = v___y_1861_;
v___y_1823_ = v___y_1862_;
v___y_1824_ = v___y_1864_;
v___y_1825_ = v___y_1865_;
v_snapshotTasks_1826_ = v_snapshotTasks_1871_;
v_traceTask_1827_ = v___x_1911_;
goto v___jp_1820_;
}
}
}
v___jp_1912_:
{
lean_object* v_env_1936_; lean_object* v_messages_1937_; lean_object* v_scopes_1938_; lean_object* v_infoState_1939_; lean_object* v_traceState_1940_; lean_object* v_snapshotTasks_1941_; lean_object* v_codeQualityEntryTasks_1942_; 
v_env_1936_ = lean_ctor_get(v___y_1929_, 0);
lean_inc_ref(v_env_1936_);
v_messages_1937_ = lean_ctor_get(v___y_1929_, 1);
lean_inc_ref(v_messages_1937_);
v_scopes_1938_ = lean_ctor_get(v___y_1929_, 2);
lean_inc(v_scopes_1938_);
v_infoState_1939_ = lean_ctor_get(v___y_1929_, 8);
lean_inc_ref(v_infoState_1939_);
v_traceState_1940_ = lean_ctor_get(v___y_1929_, 9);
lean_inc_ref(v_traceState_1940_);
v_snapshotTasks_1941_ = lean_ctor_get(v___y_1929_, 10);
lean_inc_ref(v_snapshotTasks_1941_);
v_codeQualityEntryTasks_1942_ = lean_ctor_get(v___y_1929_, 12);
lean_inc_ref(v_codeQualityEntryTasks_1942_);
v___y_1849_ = v___y_1913_;
v___y_1850_ = v___y_1914_;
v___y_1851_ = v___y_1915_;
v___y_1852_ = v___y_1916_;
v___y_1853_ = v___y_1918_;
v___y_1854_ = v___y_1917_;
v___y_1855_ = v___y_1919_;
v___y_1856_ = v___y_1920_;
v___y_1857_ = v___y_1921_;
v___y_1858_ = v___y_1922_;
v___y_1859_ = v___y_1923_;
v___y_1860_ = v___y_1924_;
v___y_1861_ = v___y_1925_;
v___y_1862_ = v___y_1926_;
v___y_1863_ = v___y_1927_;
v___y_1864_ = v___y_1928_;
v___y_1865_ = v___y_1929_;
v_env_1866_ = v_env_1936_;
v_messages_1867_ = v_messages_1937_;
v_scopes_1868_ = v_scopes_1938_;
v_infoState_1869_ = v_infoState_1939_;
v_traceState_1870_ = v_traceState_1940_;
v_snapshotTasks_1871_ = v_snapshotTasks_1941_;
v_codeQualityEntryTasks_1872_ = v_codeQualityEntryTasks_1942_;
v___y_1873_ = v___y_1930_;
v___y_1874_ = v___y_1931_;
v___y_1875_ = v___y_1932_;
v___y_1876_ = v___y_1933_;
v___y_1877_ = v___y_1934_;
v_reportedCmdState_1878_ = v_reportedCmdState_1935_;
goto v___jp_1848_;
}
v___jp_1943_:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___f_1964_; uint8_t v___x_1965_; 
v___x_1960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1960_, 0, v___y_1959_);
lean_ctor_set(v___x_1960_, 1, v_val_1802_);
lean_inc_ref(v___y_1947_);
lean_inc_n(v_pos_1808_, 2);
lean_inc(v_revCmds_1794_);
lean_inc(v_fst_1793_);
v___x_1961_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_fst_1793_, v_revCmds_1794_, v_cmdState_1809_, v_pos_1808_, v___x_1960_, v___y_1947_, v_a_1797_);
v___x_1962_ = lean_box(v_val_1796_);
v___x_1963_ = lean_box(v___x_1800_);
lean_inc(v___y_1946_);
lean_inc_ref(v_a_1797_);
lean_inc_ref(v___x_1804_);
lean_inc_ref(v___x_1961_);
lean_inc_ref(v___y_1949_);
lean_inc_ref(v___y_1950_);
v___f_1964_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed), 13, 11);
lean_closure_set(v___f_1964_, 0, v___y_1950_);
lean_closure_set(v___f_1964_, 1, v___y_1949_);
lean_closure_set(v___f_1964_, 2, v___x_1962_);
lean_closure_set(v___f_1964_, 3, v_val_1810_);
lean_closure_set(v___f_1964_, 4, v___x_1961_);
lean_closure_set(v___f_1964_, 5, v___x_1804_);
lean_closure_set(v___f_1964_, 6, v___x_1963_);
lean_closure_set(v___f_1964_, 7, v_a_1797_);
lean_closure_set(v___f_1964_, 8, v_pos_1808_);
lean_closure_set(v___f_1964_, 9, v___y_1946_);
lean_closure_set(v___f_1964_, 10, v___x_1811_);
v___x_1965_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1812_, v___x_1813_);
if (v___x_1965_ == 0)
{
lean_inc_ref(v___x_1961_);
lean_inc(v___y_1953_);
lean_inc(v___y_1952_);
lean_inc_ref(v___y_1951_);
lean_inc_ref(v___y_1950_);
lean_inc(v___y_1946_);
v___y_1913_ = v___y_1944_;
v___y_1914_ = v___y_1946_;
v___y_1915_ = v___y_1949_;
v___y_1916_ = v___y_1950_;
v___y_1917_ = v___y_1951_;
v___y_1918_ = v___y_1952_;
v___y_1919_ = v___y_1953_;
v___y_1920_ = v___y_1954_;
v___y_1921_ = v___y_1956_;
v___y_1922_ = v___y_1955_;
v___y_1923_ = v___f_1964_;
v___y_1924_ = v___y_1957_;
v___y_1925_ = v___y_1947_;
v___y_1926_ = v___y_1952_;
v___y_1927_ = v___y_1950_;
v___y_1928_ = v___y_1951_;
v___y_1929_ = v___x_1961_;
v___y_1930_ = v___y_1953_;
v___y_1931_ = v___y_1948_;
v___y_1932_ = v___y_1958_;
v___y_1933_ = v___y_1946_;
v___y_1934_ = v___y_1945_;
v_reportedCmdState_1935_ = v___x_1961_;
goto v___jp_1912_;
}
else
{
uint8_t v___x_1966_; 
lean_inc(v_fst_1793_);
v___x_1966_ = l_Lean_Parser_isTerminalCommand(v_fst_1793_);
if (v___x_1966_ == 0)
{
lean_object* v_env_1967_; lean_object* v_messages_1968_; lean_object* v_scopes_1969_; lean_object* v_infoState_1970_; lean_object* v_traceState_1971_; lean_object* v_snapshotTasks_1972_; lean_object* v_codeQualityEntryTasks_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
v_env_1967_ = lean_ctor_get(v___x_1961_, 0);
lean_inc_ref_n(v_env_1967_, 2);
v_messages_1968_ = lean_ctor_get(v___x_1961_, 1);
lean_inc_ref(v_messages_1968_);
v_scopes_1969_ = lean_ctor_get(v___x_1961_, 2);
lean_inc(v_scopes_1969_);
v_infoState_1970_ = lean_ctor_get(v___x_1961_, 8);
lean_inc_ref(v_infoState_1970_);
v_traceState_1971_ = lean_ctor_get(v___x_1961_, 9);
lean_inc_ref(v_traceState_1971_);
v_snapshotTasks_1972_ = lean_ctor_get(v___x_1961_, 10);
lean_inc_ref(v_snapshotTasks_1972_);
v_codeQualityEntryTasks_1973_ = lean_ctor_get(v___x_1961_, 12);
lean_inc_ref(v_codeQualityEntryTasks_1973_);
v___x_1974_ = lean_mk_empty_array_with_capacity(v___y_1954_);
lean_inc_ref(v___x_1974_);
v___x_1975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1974_);
lean_inc_n(v___y_1946_, 4);
v___x_1976_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1976_, 0, v___x_1975_);
lean_ctor_set(v___x_1976_, 1, v___x_1974_);
lean_ctor_set(v___x_1976_, 2, v___y_1946_);
lean_ctor_set(v___x_1976_, 3, v___y_1946_);
lean_ctor_set_usize(v___x_1976_, 4, v___y_1944_);
v___x_1977_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_1976_, 2);
v___x_1978_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1978_, 0, v___x_1976_);
lean_ctor_set(v___x_1978_, 1, v___x_1976_);
lean_ctor_set(v___x_1978_, 2, v___x_1977_);
v___x_1979_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1980_ = l_Lean_Options_empty;
v___x_1981_ = lean_box(0);
v___x_1982_ = lean_mk_empty_array_with_capacity(v___y_1946_);
lean_inc_ref_n(v___x_1982_, 3);
lean_inc_n(v___x_1799_, 2);
v___x_1983_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v___x_1983_, 0, v___x_1979_);
lean_ctor_set(v___x_1983_, 1, v___x_1980_);
lean_ctor_set(v___x_1983_, 2, v___x_1799_);
lean_ctor_set(v___x_1983_, 3, v___x_1981_);
lean_ctor_set(v___x_1983_, 4, v___x_1981_);
lean_ctor_set(v___x_1983_, 5, v___x_1982_);
lean_ctor_set(v___x_1983_, 6, v___x_1982_);
lean_ctor_set(v___x_1983_, 7, v___x_1981_);
lean_ctor_set(v___x_1983_, 8, v___x_1981_);
lean_ctor_set(v___x_1983_, 9, v___x_1981_);
lean_ctor_set_uint8(v___x_1983_, sizeof(void*)*10, v_val_1796_);
lean_ctor_set_uint8(v___x_1983_, sizeof(void*)*10 + 1, v_val_1796_);
lean_ctor_set_uint8(v___x_1983_, sizeof(void*)*10 + 2, v_val_1796_);
v___x_1984_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1983_);
lean_ctor_set(v___x_1984_, 1, v___x_1981_);
v___x_1985_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_1986_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
v___x_1987_ = l_Lean_DeclNameGenerator_ofPrefix(v___x_1799_);
v___x_1988_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_1989_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1989_, 0, v___x_1988_);
lean_ctor_set(v___x_1989_, 1, v___x_1988_);
lean_ctor_set(v___x_1989_, 2, v___x_1976_);
lean_ctor_set_uint8(v___x_1989_, sizeof(void*)*3, v___x_1800_);
v___x_1990_ = lean_box(0);
lean_inc_ref(v___y_1949_);
v___x_1991_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_1991_, 0, v_env_1967_);
lean_ctor_set(v___x_1991_, 1, v___x_1978_);
lean_ctor_set(v___x_1991_, 2, v___x_1984_);
lean_ctor_set(v___x_1991_, 3, v___x_1977_);
lean_ctor_set(v___x_1991_, 4, v___x_1985_);
lean_ctor_set(v___x_1991_, 5, v___y_1946_);
lean_ctor_set(v___x_1991_, 6, v___x_1986_);
lean_ctor_set(v___x_1991_, 7, v___x_1987_);
lean_ctor_set(v___x_1991_, 8, v___x_1989_);
lean_ctor_set(v___x_1991_, 9, v___y_1949_);
lean_ctor_set(v___x_1991_, 10, v___x_1982_);
lean_ctor_set(v___x_1991_, 11, v___x_1990_);
lean_ctor_set(v___x_1991_, 12, v___x_1982_);
lean_inc(v___y_1953_);
lean_inc_ref(v___y_1951_);
lean_inc(v___y_1952_);
lean_inc_ref(v___y_1950_);
v___y_1849_ = v___y_1944_;
v___y_1850_ = v___y_1946_;
v___y_1851_ = v___y_1949_;
v___y_1852_ = v___y_1950_;
v___y_1853_ = v___y_1952_;
v___y_1854_ = v___y_1951_;
v___y_1855_ = v___y_1953_;
v___y_1856_ = v___y_1954_;
v___y_1857_ = v___y_1956_;
v___y_1858_ = v___y_1955_;
v___y_1859_ = v___f_1964_;
v___y_1860_ = v___y_1957_;
v___y_1861_ = v___y_1947_;
v___y_1862_ = v___y_1952_;
v___y_1863_ = v___y_1950_;
v___y_1864_ = v___y_1951_;
v___y_1865_ = v___x_1961_;
v_env_1866_ = v_env_1967_;
v_messages_1867_ = v_messages_1968_;
v_scopes_1868_ = v_scopes_1969_;
v_infoState_1869_ = v_infoState_1970_;
v_traceState_1870_ = v_traceState_1971_;
v_snapshotTasks_1871_ = v_snapshotTasks_1972_;
v_codeQualityEntryTasks_1872_ = v_codeQualityEntryTasks_1973_;
v___y_1873_ = v___y_1953_;
v___y_1874_ = v___y_1948_;
v___y_1875_ = v___y_1958_;
v___y_1876_ = v___y_1946_;
v___y_1877_ = v___y_1945_;
v_reportedCmdState_1878_ = v___x_1991_;
goto v___jp_1848_;
}
else
{
lean_inc_ref(v___x_1961_);
lean_inc(v___y_1953_);
lean_inc(v___y_1952_);
lean_inc_ref(v___y_1951_);
lean_inc_ref(v___y_1950_);
lean_inc(v___y_1946_);
v___y_1913_ = v___y_1944_;
v___y_1914_ = v___y_1946_;
v___y_1915_ = v___y_1949_;
v___y_1916_ = v___y_1950_;
v___y_1917_ = v___y_1951_;
v___y_1918_ = v___y_1952_;
v___y_1919_ = v___y_1953_;
v___y_1920_ = v___y_1954_;
v___y_1921_ = v___y_1956_;
v___y_1922_ = v___y_1955_;
v___y_1923_ = v___f_1964_;
v___y_1924_ = v___y_1957_;
v___y_1925_ = v___y_1947_;
v___y_1926_ = v___y_1952_;
v___y_1927_ = v___y_1950_;
v___y_1928_ = v___y_1951_;
v___y_1929_ = v___x_1961_;
v___y_1930_ = v___y_1953_;
v___y_1931_ = v___y_1948_;
v___y_1932_ = v___y_1958_;
v___y_1933_ = v___y_1946_;
v___y_1934_ = v___y_1945_;
v_reportedCmdState_1935_ = v___x_1961_;
goto v___jp_1912_;
}
}
}
v___jp_1992_:
{
lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; size_t v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; 
v___x_1994_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_1798_);
v___x_1995_ = l_IO_CancelToken_new();
v___x_1996_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
lean_inc(v___x_1799_);
v___x_1997_ = l_Lean_Name_str___override(v___x_1799_, v___x_1996_);
v___x_1998_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_1999_ = l_Lean_Name_str___override(v___x_1997_, v___x_1998_);
v___x_2000_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2001_ = l_Lean_Name_str___override(v___x_1999_, v___x_2000_);
v___x_2002_ = l_Lean_Name_str___override(v___x_2001_, v___x_1998_);
v___x_2003_ = lean_unsigned_to_nat(0u);
v___x_2004_ = l_Lean_Name_num___override(v___x_2002_, v___x_2003_);
v___x_2005_ = l_Lean_Name_str___override(v___x_2004_, v___x_1998_);
v___x_2006_ = l_Lean_Name_str___override(v___x_2005_, v___x_2000_);
v___x_2007_ = l_Lean_Name_str___override(v___x_2006_, v___x_1998_);
v___x_2008_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2009_ = l_Lean_Name_str___override(v___x_2007_, v___x_2008_);
v___x_2010_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2011_ = l_Lean_Name_str___override(v___x_2009_, v___x_2010_);
v___x_2012_ = l_Lean_Name_toString(v___x_2011_, v___x_1800_);
v___x_2013_ = lean_box(0);
v___x_2014_ = lean_unsigned_to_nat(32u);
v___x_2015_ = ((size_t)5ULL);
v___x_2016_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
lean_inc_ref_n(v___x_2012_, 2);
v___x_2017_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2017_, 0, v___x_2012_);
lean_ctor_set(v___x_2017_, 1, v___x_1994_);
lean_ctor_set(v___x_2017_, 2, v___x_2013_);
lean_ctor_set(v___x_2017_, 3, v___x_2016_);
lean_ctor_set_uint8(v___x_2017_, sizeof(void*)*4, v_val_1796_);
v___x_2018_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2019_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2019_, 0, v___x_2012_);
lean_ctor_set(v___x_2019_, 1, v___x_2018_);
lean_ctor_set(v___x_2019_, 2, v___x_2013_);
lean_ctor_set(v___x_2019_, 3, v___x_2016_);
lean_ctor_set_uint8(v___x_2019_, sizeof(void*)*4, v_val_1796_);
lean_inc(v_fst_1801_);
v___x_2020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2020_, 0, v_fst_1801_);
v___x_2021_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2020_);
lean_inc_ref(v___x_1995_);
v___x_2022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2022_, 0, v___x_1995_);
v___x_2023_ = l_IO_Promise_result_x21___redArg(v_val_1802_);
lean_inc_ref(v___x_2023_);
lean_inc(v___x_2021_);
lean_inc_ref_n(v___x_2020_, 3);
v___x_2024_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2020_);
lean_ctor_set(v___x_2024_, 1, v___x_2021_);
lean_ctor_set(v___x_2024_, 2, v___x_2022_);
lean_ctor_set(v___x_2024_, 3, v___x_2023_);
v___x_2025_ = l_IO_Promise_result_x21___redArg(v_val_1803_);
lean_inc_ref(v___x_2025_);
lean_inc_n(v___x_1791_, 3);
v___x_2026_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2020_);
lean_ctor_set(v___x_2026_, 1, v___x_1791_);
lean_ctor_set(v___x_2026_, 2, v___x_2013_);
lean_ctor_set(v___x_2026_, 3, v___x_2025_);
v___x_2027_ = l_IO_Promise_result_x21___redArg(v_val_1810_);
lean_inc_ref(v___x_2027_);
v___x_2028_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2028_, 0, v___x_2020_);
lean_ctor_set(v___x_2028_, 1, v___x_1791_);
lean_ctor_set(v___x_2028_, 2, v___x_2013_);
lean_ctor_set(v___x_2028_, 3, v___x_2027_);
v___x_2029_ = l_IO_Promise_result_x21___redArg(v_val_1792_);
v___x_2030_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2030_, 0, v___x_2013_);
lean_ctor_set(v___x_2030_, 1, v___x_1791_);
lean_ctor_set(v___x_2030_, 2, v___x_2013_);
lean_ctor_set(v___x_2030_, 3, v___x_2029_);
lean_inc_ref(v___x_2019_);
v___x_2031_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2031_, 0, v___x_2019_);
lean_ctor_set(v___x_2031_, 1, v___x_2024_);
lean_ctor_set(v___x_2031_, 2, v___x_2026_);
lean_ctor_set(v___x_2031_, 3, v___x_2028_);
lean_ctor_set(v___x_2031_, 4, v___x_2030_);
v___x_2032_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2017_);
lean_ctor_set(v___x_2032_, 1, v_fst_1801_);
lean_ctor_set(v___x_2032_, 2, v_snd_1814_);
lean_ctor_set(v___x_2032_, 3, v___x_2031_);
lean_ctor_set(v___x_2032_, 4, v___y_1993_);
v___x_2033_ = lean_io_promise_resolve(v___x_2032_, v_prom_1815_);
if (!lean_is_scalar(v_old_x3f_1816_))
{
lean_object* v_val_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2045_; 
v_val_2034_ = lean_ctor_get(v_old_x3f_1816_, 0);
v_isSharedCheck_2045_ = !lean_is_exclusive(v_old_x3f_1816_);
if (v_isSharedCheck_2045_ == 0)
{
v___x_2036_ = v_old_x3f_1816_;
v_isShared_2037_ = v_isSharedCheck_2045_;
goto v_resetjp_2035_;
}
else
{
lean_inc(v_val_2034_);
lean_dec(v_old_x3f_1816_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2045_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v_elabSnap_2038_; lean_object* v_stx_2039_; lean_object* v_elabSnap_2040_; lean_object* v___x_2041_; lean_object* v___x_2043_; 
v_elabSnap_2038_ = lean_ctor_get(v_val_2034_, 3);
lean_inc_ref(v_elabSnap_2038_);
v_stx_2039_ = lean_ctor_get(v_val_2034_, 1);
lean_inc(v_stx_2039_);
lean_dec(v_val_2034_);
v_elabSnap_2040_ = lean_ctor_get(v_elabSnap_2038_, 1);
lean_inc_ref(v_elabSnap_2040_);
lean_dec_ref(v_elabSnap_2038_);
v___x_2041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2041_, 0, v_stx_2039_);
lean_ctor_set(v___x_2041_, 1, v_elabSnap_2040_);
if (v_isShared_2037_ == 0)
{
lean_ctor_set(v___x_2036_, 0, v___x_2041_);
v___x_2043_ = v___x_2036_;
goto v_reusejp_2042_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v___x_2041_);
v___x_2043_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2042_;
}
v_reusejp_2042_:
{
v___y_1944_ = v___x_2015_;
v___y_1945_ = v___x_2020_;
v___y_1946_ = v___x_2003_;
v___y_1947_ = v___x_1995_;
v___y_1948_ = v___x_2023_;
v___y_1949_ = v___x_2016_;
v___y_1950_ = v___x_2012_;
v___y_1951_ = v___x_2019_;
v___y_1952_ = v___x_2013_;
v___y_1953_ = v___x_2013_;
v___y_1954_ = v___x_2014_;
v___y_1955_ = v___x_2021_;
v___y_1956_ = v___x_2013_;
v___y_1957_ = v___x_2025_;
v___y_1958_ = v___x_2027_;
v___y_1959_ = v___x_2043_;
goto v___jp_1943_;
}
}
}
else
{
v___y_1944_ = v___x_2015_;
v___y_1945_ = v___x_2020_;
v___y_1946_ = v___x_2003_;
v___y_1947_ = v___x_1995_;
v___y_1948_ = v___x_2023_;
v___y_1949_ = v___x_2016_;
v___y_1950_ = v___x_2012_;
v___y_1951_ = v___x_2019_;
v___y_1952_ = v___x_2013_;
v___y_1953_ = v___x_2013_;
v___y_1954_ = v___x_2014_;
v___y_1955_ = v___x_2021_;
v___y_1956_ = v___x_2013_;
v___y_1957_ = v___x_2025_;
v___y_1958_ = v___x_2027_;
v___y_1959_ = v___x_2013_;
goto v___jp_1943_;
}
}
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3(void){
_start:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; 
v___x_2058_ = l_Lean_Language_instInhabitedDynamicSnapshot;
v___x_2059_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2058_);
return v___x_2059_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5(void){
_start:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2062_ = l_Lean_Language_instInhabitedSnapshotTree_default;
v___x_2063_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2062_);
return v___x_2063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8(lean_object* v_fst_2064_, lean_object* v_revCmds_2065_, lean_object* v_fst_2066_, uint8_t v_val_2067_, lean_object* v_a_2068_, lean_object* v_snd_2069_, lean_object* v___x_2070_, uint8_t v___x_2071_, lean_object* v___x_2072_, lean_object* v___f_2073_, lean_object* v___f_2074_, lean_object* v___f_2075_, lean_object* v_pos_2076_, lean_object* v_cmdState_2077_, lean_object* v___x_2078_, lean_object* v_opts_2079_, lean_object* v_prom_2080_, lean_object* v_old_x3f_2081_, lean_object* v_parseCancelTk_2082_){
_start:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v___y_2091_; lean_object* v___y_2092_; lean_object* v___y_2093_; lean_object* v___y_2094_; lean_object* v___y_2095_; lean_object* v_snapshotTasks_2096_; lean_object* v_traceTask_2097_; lean_object* v___y_2108_; lean_object* v___y_2109_; lean_object* v___y_2110_; lean_object* v___y_2111_; lean_object* v___y_2112_; lean_object* v___y_2113_; lean_object* v___y_2114_; lean_object* v___y_2115_; lean_object* v___y_2121_; size_t v___y_2122_; lean_object* v___y_2123_; lean_object* v___y_2124_; lean_object* v___y_2125_; lean_object* v___y_2126_; lean_object* v___y_2127_; lean_object* v___y_2128_; lean_object* v___y_2129_; lean_object* v___y_2130_; lean_object* v___y_2131_; lean_object* v___y_2132_; lean_object* v___y_2133_; lean_object* v___y_2134_; lean_object* v_env_2135_; lean_object* v_messages_2136_; lean_object* v_scopes_2137_; lean_object* v_infoState_2138_; lean_object* v_traceState_2139_; lean_object* v_snapshotTasks_2140_; lean_object* v_codeQualityEntryTasks_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2144_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2147_; lean_object* v___y_2148_; lean_object* v___y_2149_; lean_object* v___y_2150_; lean_object* v___y_2151_; lean_object* v_reportedCmdState_2152_; size_t v___y_2187_; lean_object* v___y_2188_; lean_object* v___y_2189_; lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v___y_2192_; lean_object* v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2195_; lean_object* v___y_2196_; lean_object* v___y_2197_; lean_object* v___y_2198_; lean_object* v___y_2199_; lean_object* v___y_2200_; lean_object* v___y_2201_; lean_object* v___y_2202_; lean_object* v___y_2203_; lean_object* v___y_2204_; lean_object* v___y_2205_; lean_object* v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v_reportedCmdState_2211_; lean_object* v___x_2219_; size_t v___y_2221_; lean_object* v___y_2222_; lean_object* v___y_2223_; lean_object* v___y_2224_; lean_object* v___y_2225_; lean_object* v___y_2226_; lean_object* v___y_2227_; lean_object* v___y_2228_; lean_object* v___y_2229_; lean_object* v___y_2230_; lean_object* v___y_2231_; lean_object* v___y_2232_; lean_object* v___y_2233_; lean_object* v___y_2234_; lean_object* v___y_2235_; lean_object* v___y_2236_; lean_object* v___y_2237_; lean_object* v___y_2238_; lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v_fst_2350_; lean_object* v_snd_2351_; uint8_t v___x_2363_; 
v___x_2084_ = lean_io_promise_new();
v___x_2085_ = lean_io_promise_new();
v___x_2086_ = lean_io_promise_new();
v___x_2087_ = lean_io_promise_new();
v___x_2219_ = l_Lean_internal_cmdlineSnapshots;
v___x_2363_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2079_, v___x_2219_);
if (v___x_2363_ == 0)
{
lean_inc_ref(v_fst_2066_);
lean_inc(v_fst_2064_);
v_fst_2350_ = v_fst_2064_;
v_snd_2351_ = v_fst_2066_;
goto v___jp_2349_;
}
else
{
uint8_t v___x_2364_; 
lean_inc(v_fst_2064_);
v___x_2364_ = l_Lean_Parser_isTerminalCommand(v_fst_2064_);
if (v___x_2364_ == 0)
{
lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2365_ = lean_box(0);
v___x_2366_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v_fst_2350_ = v___x_2365_;
v_snd_2351_ = v___x_2366_;
goto v___jp_2349_;
}
else
{
lean_inc_ref(v_fst_2066_);
lean_inc(v_fst_2064_);
v_fst_2350_ = v_fst_2064_;
v_snd_2351_ = v_fst_2066_;
goto v___jp_2349_;
}
}
v___jp_2088_:
{
lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; 
v___x_2098_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2098_, 0, v___y_2089_);
lean_ctor_set(v___x_2098_, 1, v___y_2090_);
lean_ctor_set(v___x_2098_, 2, v___y_2093_);
lean_ctor_set(v___x_2098_, 3, v_traceTask_2097_);
v___x_2099_ = lean_array_push(v_snapshotTasks_2096_, v___x_2098_);
v___x_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2100_, 0, v___y_2091_);
lean_ctor_set(v___x_2100_, 1, v___x_2099_);
v___x_2101_ = lean_io_promise_resolve(v___x_2100_, v___x_2087_);
lean_dec(v___x_2087_);
if (lean_obj_tag(v___y_2092_) == 1)
{
lean_object* v_val_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; 
v_val_2102_ = lean_ctor_get(v___y_2092_, 0);
lean_inc(v_val_2102_);
lean_dec_ref_known(v___y_2092_, 1);
v___x_2103_ = lean_box(0);
v___x_2104_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2104_, 0, v_fst_2064_);
lean_ctor_set(v___x_2104_, 1, v_revCmds_2065_);
v___x_2105_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2103_, v_fst_2066_, v___y_2095_, v_val_2102_, v_val_2067_, v___y_2094_, v___x_2104_, v_a_2068_);
return v___x_2105_;
}
else
{
lean_object* v___x_2106_; 
lean_dec_ref(v___y_2095_);
lean_dec_ref(v___y_2094_);
lean_dec(v___y_2092_);
lean_dec_ref(v_fst_2066_);
lean_dec(v_revCmds_2065_);
lean_dec(v_fst_2064_);
v___x_2106_ = lean_box(0);
return v___x_2106_;
}
}
v___jp_2107_:
{
lean_object* v_snapshotTasks_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; 
v_snapshotTasks_2116_ = lean_ctor_get(v___y_2114_, 10);
lean_inc_ref(v_snapshotTasks_2116_);
v___x_2117_ = lean_mk_empty_array_with_capacity(v___y_2108_);
lean_dec(v___y_2108_);
lean_inc_ref(v___y_2111_);
v___x_2118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2118_, 0, v___y_2111_);
lean_ctor_set(v___x_2118_, 1, v___x_2117_);
v___x_2119_ = lean_task_pure(v___x_2118_);
v___y_2089_ = v___y_2109_;
v___y_2090_ = v___y_2110_;
v___y_2091_ = v___y_2111_;
v___y_2092_ = v___y_2113_;
v___y_2093_ = v___y_2112_;
v___y_2094_ = v___y_2115_;
v___y_2095_ = v___y_2114_;
v_snapshotTasks_2096_ = v_snapshotTasks_2116_;
v_traceTask_2097_ = v___x_2119_;
goto v___jp_2088_;
}
v___jp_2120_:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v_opts_2162_; uint8_t v_hasTrace_2163_; 
v___x_2153_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_messages_2136_);
v___x_2154_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2154_, 0, v___y_2146_);
lean_ctor_set(v___x_2154_, 1, v___x_2153_);
lean_ctor_set(v___x_2154_, 2, v___y_2133_);
lean_ctor_set(v___x_2154_, 3, v_traceState_2139_);
lean_ctor_set_uint8(v___x_2154_, sizeof(void*)*4, v_val_2067_);
v___x_2155_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2154_);
lean_ctor_set(v___x_2155_, 1, v_reportedCmdState_2152_);
lean_ctor_set(v___x_2155_, 2, v_codeQualityEntryTasks_2141_);
v___x_2156_ = lean_io_promise_resolve(v___x_2155_, v___x_2085_);
lean_dec(v___x_2085_);
v___x_2157_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_2138_);
lean_inc(v___y_2144_);
v___x_2158_ = l_BaseIO_chainTask___redArg(v___x_2157_, v___y_2149_, v___y_2144_, v___x_2071_);
v___x_2159_ = l_Lean_inheritedTraceOptions;
v___x_2160_ = lean_st_ref_get(v___x_2159_);
v___x_2161_ = l_List_head_x21___redArg(v___x_2072_, v_scopes_2137_);
lean_dec(v_scopes_2137_);
lean_dec_ref(v___x_2072_);
v_opts_2162_ = lean_ctor_get(v___x_2161_, 1);
lean_inc_ref(v_opts_2162_);
lean_dec(v___x_2161_);
v_hasTrace_2163_ = lean_ctor_get_uint8(v_opts_2162_, sizeof(void*)*1);
if (v_hasTrace_2163_ == 0)
{
lean_dec_ref(v_opts_2162_);
lean_dec(v___x_2160_);
lean_dec_ref(v___y_2145_);
lean_dec_ref(v___y_2143_);
lean_dec_ref(v_snapshotTasks_2140_);
lean_dec_ref(v_env_2135_);
lean_dec(v___y_2132_);
lean_dec_ref(v___y_2131_);
lean_dec(v___y_2130_);
lean_dec(v___y_2127_);
lean_dec_ref(v___y_2126_);
lean_dec(v___y_2125_);
lean_dec(v___y_2124_);
lean_dec_ref(v___y_2123_);
lean_dec(v___y_2121_);
lean_dec(v_pos_2076_);
lean_dec_ref(v___f_2075_);
lean_dec_ref(v___f_2074_);
lean_dec_ref(v___f_2073_);
lean_dec(v___x_2070_);
v___y_2108_ = v___y_2144_;
v___y_2109_ = v___y_2129_;
v___y_2110_ = v___y_2147_;
v___y_2111_ = v___y_2148_;
v___y_2112_ = v___y_2150_;
v___y_2113_ = v___y_2151_;
v___y_2114_ = v___y_2134_;
v___y_2115_ = v___y_2142_;
goto v___jp_2107_;
}
else
{
lean_object* v___x_2164_; uint8_t v___x_2165_; 
v___x_2164_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2);
v___x_2165_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_2160_, v_opts_2162_, v___x_2164_);
lean_dec(v___x_2160_);
if (v___x_2165_ == 0)
{
lean_dec_ref(v_opts_2162_);
lean_dec_ref(v___y_2145_);
lean_dec_ref(v___y_2143_);
lean_dec_ref(v_snapshotTasks_2140_);
lean_dec_ref(v_env_2135_);
lean_dec(v___y_2132_);
lean_dec_ref(v___y_2131_);
lean_dec(v___y_2130_);
lean_dec(v___y_2127_);
lean_dec_ref(v___y_2126_);
lean_dec(v___y_2125_);
lean_dec(v___y_2124_);
lean_dec_ref(v___y_2123_);
lean_dec(v___y_2121_);
lean_dec(v_pos_2076_);
lean_dec_ref(v___f_2075_);
lean_dec_ref(v___f_2074_);
lean_dec_ref(v___f_2073_);
lean_dec(v___x_2070_);
v___y_2108_ = v___y_2144_;
v___y_2109_ = v___y_2129_;
v___y_2110_ = v___y_2147_;
v___y_2111_ = v___y_2148_;
v___y_2112_ = v___y_2150_;
v___y_2113_ = v___y_2151_;
v___y_2114_ = v___y_2134_;
v___y_2115_ = v___y_2142_;
goto v___jp_2107_;
}
else
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___f_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
lean_inc_n(v___y_2144_, 3);
v___x_2166_ = lean_task_map(v___f_2073_, v___y_2145_, v___y_2144_, v___x_2071_);
lean_inc_n(v___y_2150_, 3);
lean_inc_n(v___y_2132_, 2);
lean_inc_n(v___y_2130_, 2);
v___x_2167_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2167_, 0, v___y_2130_);
lean_ctor_set(v___x_2167_, 1, v___y_2132_);
lean_ctor_set(v___x_2167_, 2, v___y_2150_);
lean_ctor_set(v___x_2167_, 3, v___x_2166_);
v___x_2168_ = lean_task_map(v___f_2074_, v___y_2131_, v___y_2144_, v___x_2071_);
v___x_2169_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2169_, 0, v___y_2130_);
lean_ctor_set(v___x_2169_, 1, v___y_2132_);
lean_ctor_set(v___x_2169_, 2, v___y_2150_);
lean_ctor_set(v___x_2169_, 3, v___x_2168_);
v___x_2170_ = lean_task_map(v___f_2075_, v___y_2143_, v___y_2144_, v___x_2071_);
v___x_2171_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2171_, 0, v___y_2130_);
lean_ctor_set(v___x_2171_, 1, v___y_2132_);
lean_ctor_set(v___x_2171_, 2, v___y_2150_);
lean_ctor_set(v___x_2171_, 3, v___x_2170_);
v___x_2172_ = lean_unsigned_to_nat(3u);
v___x_2173_ = lean_mk_empty_array_with_capacity(v___x_2172_);
v___x_2174_ = lean_array_push(v___x_2173_, v___x_2167_);
v___x_2175_ = lean_array_push(v___x_2174_, v___x_2169_);
v___x_2176_ = lean_array_push(v___x_2175_, v___x_2171_);
v___x_2177_ = l_Array_append___redArg(v___x_2176_, v_snapshotTasks_2140_);
lean_inc_ref(v___y_2148_);
v___x_2178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2178_, 0, v___y_2148_);
lean_ctor_set(v___x_2178_, 1, v___x_2177_);
v___x_2179_ = lean_box_usize(v___y_2122_);
v___x_2180_ = lean_box(v___x_2071_);
v___x_2181_ = lean_box(v_val_2067_);
v___x_2182_ = lean_box(v___x_2165_);
lean_inc_ref(v___x_2178_);
lean_inc_ref(v___y_2128_);
lean_inc_ref(v_a_2068_);
v___f_2183_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed), 20, 18);
lean_closure_set(v___f_2183_, 0, v_a_2068_);
lean_closure_set(v___f_2183_, 1, v_opts_2162_);
lean_closure_set(v___f_2183_, 2, v___x_2070_);
lean_closure_set(v___f_2183_, 3, v___y_2125_);
lean_closure_set(v___f_2183_, 4, v___y_2127_);
lean_closure_set(v___f_2183_, 5, v___x_2179_);
lean_closure_set(v___f_2183_, 6, v___x_2180_);
lean_closure_set(v___f_2183_, 7, v_env_2135_);
lean_closure_set(v___f_2183_, 8, v___y_2128_);
lean_closure_set(v___f_2183_, 9, v___x_2178_);
lean_closure_set(v___f_2183_, 10, v_pos_2076_);
lean_closure_set(v___f_2183_, 11, v___x_2181_);
lean_closure_set(v___f_2183_, 12, v___y_2126_);
lean_closure_set(v___f_2183_, 13, v___y_2124_);
lean_closure_set(v___f_2183_, 14, v___y_2123_);
lean_closure_set(v___f_2183_, 15, v___x_2159_);
lean_closure_set(v___f_2183_, 16, v___y_2121_);
lean_closure_set(v___f_2183_, 17, v___x_2182_);
v___x_2184_ = l_Lean_Language_SnapshotTree_waitAll(v___x_2178_);
v___x_2185_ = lean_io_bind_task(v___x_2184_, v___f_2183_, v___y_2144_, v_val_2067_);
v___y_2089_ = v___y_2129_;
v___y_2090_ = v___y_2147_;
v___y_2091_ = v___y_2148_;
v___y_2092_ = v___y_2151_;
v___y_2093_ = v___y_2150_;
v___y_2094_ = v___y_2142_;
v___y_2095_ = v___y_2134_;
v_snapshotTasks_2096_ = v_snapshotTasks_2140_;
v_traceTask_2097_ = v___x_2185_;
goto v___jp_2088_;
}
}
}
v___jp_2186_:
{
lean_object* v_env_2212_; lean_object* v_messages_2213_; lean_object* v_scopes_2214_; lean_object* v_infoState_2215_; lean_object* v_traceState_2216_; lean_object* v_snapshotTasks_2217_; lean_object* v_codeQualityEntryTasks_2218_; 
v_env_2212_ = lean_ctor_get(v___y_2200_, 0);
lean_inc_ref(v_env_2212_);
v_messages_2213_ = lean_ctor_get(v___y_2200_, 1);
lean_inc_ref(v_messages_2213_);
v_scopes_2214_ = lean_ctor_get(v___y_2200_, 2);
lean_inc(v_scopes_2214_);
v_infoState_2215_ = lean_ctor_get(v___y_2200_, 8);
lean_inc_ref(v_infoState_2215_);
v_traceState_2216_ = lean_ctor_get(v___y_2200_, 9);
lean_inc_ref(v_traceState_2216_);
v_snapshotTasks_2217_ = lean_ctor_get(v___y_2200_, 10);
lean_inc_ref(v_snapshotTasks_2217_);
v_codeQualityEntryTasks_2218_ = lean_ctor_get(v___y_2200_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2218_);
v___y_2121_ = v___y_2188_;
v___y_2122_ = v___y_2187_;
v___y_2123_ = v___y_2189_;
v___y_2124_ = v___y_2190_;
v___y_2125_ = v___y_2191_;
v___y_2126_ = v___y_2193_;
v___y_2127_ = v___y_2192_;
v___y_2128_ = v___y_2194_;
v___y_2129_ = v___y_2195_;
v___y_2130_ = v___y_2196_;
v___y_2131_ = v___y_2197_;
v___y_2132_ = v___y_2198_;
v___y_2133_ = v___y_2199_;
v___y_2134_ = v___y_2200_;
v_env_2135_ = v_env_2212_;
v_messages_2136_ = v_messages_2213_;
v_scopes_2137_ = v_scopes_2214_;
v_infoState_2138_ = v_infoState_2215_;
v_traceState_2139_ = v_traceState_2216_;
v_snapshotTasks_2140_ = v_snapshotTasks_2217_;
v_codeQualityEntryTasks_2141_ = v_codeQualityEntryTasks_2218_;
v___y_2142_ = v___y_2201_;
v___y_2143_ = v___y_2202_;
v___y_2144_ = v___y_2203_;
v___y_2145_ = v___y_2204_;
v___y_2146_ = v___y_2205_;
v___y_2147_ = v___y_2206_;
v___y_2148_ = v___y_2207_;
v___y_2149_ = v___y_2208_;
v___y_2150_ = v___y_2209_;
v___y_2151_ = v___y_2210_;
v_reportedCmdState_2152_ = v_reportedCmdState_2211_;
goto v___jp_2120_;
}
v___jp_2220_:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___f_2243_; uint8_t v___x_2244_; 
v___x_2239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2239_, 0, v___y_2238_);
lean_ctor_set(v___x_2239_, 1, v___x_2084_);
lean_inc_ref(v___y_2226_);
lean_inc_n(v_pos_2076_, 2);
lean_inc(v_revCmds_2065_);
lean_inc(v_fst_2064_);
v___x_2240_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_fst_2064_, v_revCmds_2065_, v_cmdState_2077_, v_pos_2076_, v___x_2239_, v___y_2226_, v_a_2068_);
v___x_2241_ = lean_box(v_val_2067_);
v___x_2242_ = lean_box(v___x_2071_);
lean_inc(v___y_2227_);
lean_inc_ref(v_a_2068_);
lean_inc_ref(v___x_2072_);
lean_inc_ref(v___x_2240_);
lean_inc_ref(v___y_2232_);
lean_inc_ref(v___y_2231_);
v___f_2243_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed), 13, 11);
lean_closure_set(v___f_2243_, 0, v___y_2231_);
lean_closure_set(v___f_2243_, 1, v___y_2232_);
lean_closure_set(v___f_2243_, 2, v___x_2241_);
lean_closure_set(v___f_2243_, 3, v___x_2086_);
lean_closure_set(v___f_2243_, 4, v___x_2240_);
lean_closure_set(v___f_2243_, 5, v___x_2072_);
lean_closure_set(v___f_2243_, 6, v___x_2242_);
lean_closure_set(v___f_2243_, 7, v_a_2068_);
lean_closure_set(v___f_2243_, 8, v_pos_2076_);
lean_closure_set(v___f_2243_, 9, v___y_2227_);
lean_closure_set(v___f_2243_, 10, v___x_2078_);
v___x_2244_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2079_, v___x_2219_);
if (v___x_2244_ == 0)
{
lean_inc_ref(v___x_2240_);
lean_inc_ref(v___y_2231_);
lean_inc(v___y_2227_);
lean_inc(v___y_2225_);
lean_inc_ref(v___y_2224_);
lean_inc(v___y_2222_);
v___y_2187_ = v___y_2221_;
v___y_2188_ = v___y_2222_;
v___y_2189_ = v___y_2224_;
v___y_2190_ = v___y_2225_;
v___y_2191_ = v___y_2227_;
v___y_2192_ = v___y_2230_;
v___y_2193_ = v___y_2231_;
v___y_2194_ = v___y_2232_;
v___y_2195_ = v___y_2233_;
v___y_2196_ = v___y_2228_;
v___y_2197_ = v___y_2234_;
v___y_2198_ = v___y_2229_;
v___y_2199_ = v___y_2225_;
v___y_2200_ = v___x_2240_;
v___y_2201_ = v___y_2226_;
v___y_2202_ = v___y_2235_;
v___y_2203_ = v___y_2227_;
v___y_2204_ = v___y_2223_;
v___y_2205_ = v___y_2231_;
v___y_2206_ = v___y_2236_;
v___y_2207_ = v___y_2224_;
v___y_2208_ = v___f_2243_;
v___y_2209_ = v___y_2222_;
v___y_2210_ = v___y_2237_;
v_reportedCmdState_2211_ = v___x_2240_;
goto v___jp_2186_;
}
else
{
uint8_t v___x_2245_; 
lean_inc(v_fst_2064_);
v___x_2245_ = l_Lean_Parser_isTerminalCommand(v_fst_2064_);
if (v___x_2245_ == 0)
{
lean_object* v_env_2246_; lean_object* v_messages_2247_; lean_object* v_scopes_2248_; lean_object* v_infoState_2249_; lean_object* v_traceState_2250_; lean_object* v_snapshotTasks_2251_; lean_object* v_codeQualityEntryTasks_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; 
v_env_2246_ = lean_ctor_get(v___x_2240_, 0);
lean_inc_ref_n(v_env_2246_, 2);
v_messages_2247_ = lean_ctor_get(v___x_2240_, 1);
lean_inc_ref(v_messages_2247_);
v_scopes_2248_ = lean_ctor_get(v___x_2240_, 2);
lean_inc(v_scopes_2248_);
v_infoState_2249_ = lean_ctor_get(v___x_2240_, 8);
lean_inc_ref(v_infoState_2249_);
v_traceState_2250_ = lean_ctor_get(v___x_2240_, 9);
lean_inc_ref(v_traceState_2250_);
v_snapshotTasks_2251_ = lean_ctor_get(v___x_2240_, 10);
lean_inc_ref(v_snapshotTasks_2251_);
v_codeQualityEntryTasks_2252_ = lean_ctor_get(v___x_2240_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2252_);
v___x_2253_ = lean_mk_empty_array_with_capacity(v___y_2230_);
lean_inc_ref(v___x_2253_);
v___x_2254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2253_);
lean_inc_n(v___y_2227_, 4);
v___x_2255_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2255_, 0, v___x_2254_);
lean_ctor_set(v___x_2255_, 1, v___x_2253_);
lean_ctor_set(v___x_2255_, 2, v___y_2227_);
lean_ctor_set(v___x_2255_, 3, v___y_2227_);
lean_ctor_set_usize(v___x_2255_, 4, v___y_2221_);
v___x_2256_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_2255_, 2);
v___x_2257_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2257_, 0, v___x_2255_);
lean_ctor_set(v___x_2257_, 1, v___x_2255_);
lean_ctor_set(v___x_2257_, 2, v___x_2256_);
v___x_2258_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2259_ = l_Lean_Options_empty;
v___x_2260_ = lean_box(0);
v___x_2261_ = lean_mk_empty_array_with_capacity(v___y_2227_);
lean_inc_ref_n(v___x_2261_, 3);
lean_inc_n(v___x_2070_, 2);
v___x_2262_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v___x_2262_, 0, v___x_2258_);
lean_ctor_set(v___x_2262_, 1, v___x_2259_);
lean_ctor_set(v___x_2262_, 2, v___x_2070_);
lean_ctor_set(v___x_2262_, 3, v___x_2260_);
lean_ctor_set(v___x_2262_, 4, v___x_2260_);
lean_ctor_set(v___x_2262_, 5, v___x_2261_);
lean_ctor_set(v___x_2262_, 6, v___x_2261_);
lean_ctor_set(v___x_2262_, 7, v___x_2260_);
lean_ctor_set(v___x_2262_, 8, v___x_2260_);
lean_ctor_set(v___x_2262_, 9, v___x_2260_);
lean_ctor_set_uint8(v___x_2262_, sizeof(void*)*10, v_val_2067_);
lean_ctor_set_uint8(v___x_2262_, sizeof(void*)*10 + 1, v_val_2067_);
lean_ctor_set_uint8(v___x_2262_, sizeof(void*)*10 + 2, v_val_2067_);
v___x_2263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2263_, 0, v___x_2262_);
lean_ctor_set(v___x_2263_, 1, v___x_2260_);
v___x_2264_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_2265_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
v___x_2266_ = l_Lean_DeclNameGenerator_ofPrefix(v___x_2070_);
v___x_2267_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2268_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2268_, 0, v___x_2267_);
lean_ctor_set(v___x_2268_, 1, v___x_2267_);
lean_ctor_set(v___x_2268_, 2, v___x_2255_);
lean_ctor_set_uint8(v___x_2268_, sizeof(void*)*3, v___x_2071_);
v___x_2269_ = lean_box(0);
lean_inc_ref(v___y_2232_);
v___x_2270_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2270_, 0, v_env_2246_);
lean_ctor_set(v___x_2270_, 1, v___x_2257_);
lean_ctor_set(v___x_2270_, 2, v___x_2263_);
lean_ctor_set(v___x_2270_, 3, v___x_2256_);
lean_ctor_set(v___x_2270_, 4, v___x_2264_);
lean_ctor_set(v___x_2270_, 5, v___y_2227_);
lean_ctor_set(v___x_2270_, 6, v___x_2265_);
lean_ctor_set(v___x_2270_, 7, v___x_2266_);
lean_ctor_set(v___x_2270_, 8, v___x_2268_);
lean_ctor_set(v___x_2270_, 9, v___y_2232_);
lean_ctor_set(v___x_2270_, 10, v___x_2261_);
lean_ctor_set(v___x_2270_, 11, v___x_2269_);
lean_ctor_set(v___x_2270_, 12, v___x_2261_);
lean_inc_ref(v___y_2231_);
lean_inc(v___y_2225_);
lean_inc_ref(v___y_2224_);
lean_inc(v___y_2222_);
v___y_2121_ = v___y_2222_;
v___y_2122_ = v___y_2221_;
v___y_2123_ = v___y_2224_;
v___y_2124_ = v___y_2225_;
v___y_2125_ = v___y_2227_;
v___y_2126_ = v___y_2231_;
v___y_2127_ = v___y_2230_;
v___y_2128_ = v___y_2232_;
v___y_2129_ = v___y_2233_;
v___y_2130_ = v___y_2228_;
v___y_2131_ = v___y_2234_;
v___y_2132_ = v___y_2229_;
v___y_2133_ = v___y_2225_;
v___y_2134_ = v___x_2240_;
v_env_2135_ = v_env_2246_;
v_messages_2136_ = v_messages_2247_;
v_scopes_2137_ = v_scopes_2248_;
v_infoState_2138_ = v_infoState_2249_;
v_traceState_2139_ = v_traceState_2250_;
v_snapshotTasks_2140_ = v_snapshotTasks_2251_;
v_codeQualityEntryTasks_2141_ = v_codeQualityEntryTasks_2252_;
v___y_2142_ = v___y_2226_;
v___y_2143_ = v___y_2235_;
v___y_2144_ = v___y_2227_;
v___y_2145_ = v___y_2223_;
v___y_2146_ = v___y_2231_;
v___y_2147_ = v___y_2236_;
v___y_2148_ = v___y_2224_;
v___y_2149_ = v___f_2243_;
v___y_2150_ = v___y_2222_;
v___y_2151_ = v___y_2237_;
v_reportedCmdState_2152_ = v___x_2270_;
goto v___jp_2120_;
}
else
{
lean_inc_ref(v___x_2240_);
lean_inc_ref(v___y_2231_);
lean_inc(v___y_2227_);
lean_inc(v___y_2225_);
lean_inc_ref(v___y_2224_);
lean_inc(v___y_2222_);
v___y_2187_ = v___y_2221_;
v___y_2188_ = v___y_2222_;
v___y_2189_ = v___y_2224_;
v___y_2190_ = v___y_2225_;
v___y_2191_ = v___y_2227_;
v___y_2192_ = v___y_2230_;
v___y_2193_ = v___y_2231_;
v___y_2194_ = v___y_2232_;
v___y_2195_ = v___y_2233_;
v___y_2196_ = v___y_2228_;
v___y_2197_ = v___y_2234_;
v___y_2198_ = v___y_2229_;
v___y_2199_ = v___y_2225_;
v___y_2200_ = v___x_2240_;
v___y_2201_ = v___y_2226_;
v___y_2202_ = v___y_2235_;
v___y_2203_ = v___y_2227_;
v___y_2204_ = v___y_2223_;
v___y_2205_ = v___y_2231_;
v___y_2206_ = v___y_2236_;
v___y_2207_ = v___y_2224_;
v___y_2208_ = v___f_2243_;
v___y_2209_ = v___y_2222_;
v___y_2210_ = v___y_2237_;
v_reportedCmdState_2211_ = v___x_2240_;
goto v___jp_2186_;
}
}
}
v___jp_2271_:
{
lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; size_t v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2277_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_2069_);
v___x_2278_ = l_IO_CancelToken_new();
v___x_2279_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
lean_inc(v___x_2070_);
v___x_2280_ = l_Lean_Name_str___override(v___x_2070_, v___x_2279_);
v___x_2281_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2282_ = l_Lean_Name_str___override(v___x_2280_, v___x_2281_);
v___x_2283_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2284_ = l_Lean_Name_str___override(v___x_2282_, v___x_2283_);
v___x_2285_ = l_Lean_Name_str___override(v___x_2284_, v___x_2281_);
v___x_2286_ = lean_unsigned_to_nat(0u);
v___x_2287_ = l_Lean_Name_num___override(v___x_2285_, v___x_2286_);
v___x_2288_ = l_Lean_Name_str___override(v___x_2287_, v___x_2281_);
v___x_2289_ = l_Lean_Name_str___override(v___x_2288_, v___x_2283_);
v___x_2290_ = l_Lean_Name_str___override(v___x_2289_, v___x_2281_);
v___x_2291_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2292_ = l_Lean_Name_str___override(v___x_2290_, v___x_2291_);
v___x_2293_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2294_ = l_Lean_Name_str___override(v___x_2292_, v___x_2293_);
v___x_2295_ = l_Lean_Name_toString(v___x_2294_, v___x_2071_);
v___x_2296_ = lean_box(0);
v___x_2297_ = lean_unsigned_to_nat(32u);
v___x_2298_ = lean_mk_empty_array_with_capacity(v___x_2297_);
lean_dec_ref(v___x_2298_);
v___x_2299_ = ((size_t)5ULL);
v___x_2300_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
lean_inc_ref_n(v___x_2295_, 2);
v___x_2301_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2301_, 0, v___x_2295_);
lean_ctor_set(v___x_2301_, 1, v___x_2277_);
lean_ctor_set(v___x_2301_, 2, v___x_2296_);
lean_ctor_set(v___x_2301_, 3, v___x_2300_);
lean_ctor_set_uint8(v___x_2301_, sizeof(void*)*4, v_val_2067_);
v___x_2302_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2303_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2303_, 0, v___x_2295_);
lean_ctor_set(v___x_2303_, 1, v___x_2302_);
lean_ctor_set(v___x_2303_, 2, v___x_2296_);
lean_ctor_set(v___x_2303_, 3, v___x_2300_);
lean_ctor_set_uint8(v___x_2303_, sizeof(void*)*4, v_val_2067_);
lean_inc(v___y_2273_);
v___x_2304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2304_, 0, v___y_2273_);
v___x_2305_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2304_);
lean_inc_ref(v___x_2278_);
v___x_2306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2306_, 0, v___x_2278_);
v___x_2307_ = l_IO_Promise_result_x21___redArg(v___x_2084_);
lean_inc_ref(v___x_2307_);
lean_inc(v___x_2305_);
lean_inc_ref_n(v___x_2304_, 3);
v___x_2308_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2304_);
lean_ctor_set(v___x_2308_, 1, v___x_2305_);
lean_ctor_set(v___x_2308_, 2, v___x_2306_);
lean_ctor_set(v___x_2308_, 3, v___x_2307_);
v___x_2309_ = l_IO_Promise_result_x21___redArg(v___x_2085_);
lean_inc_ref(v___x_2309_);
lean_inc_n(v___y_2272_, 3);
v___x_2310_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2310_, 0, v___x_2304_);
lean_ctor_set(v___x_2310_, 1, v___y_2272_);
lean_ctor_set(v___x_2310_, 2, v___x_2296_);
lean_ctor_set(v___x_2310_, 3, v___x_2309_);
v___x_2311_ = l_IO_Promise_result_x21___redArg(v___x_2086_);
lean_inc_ref(v___x_2311_);
v___x_2312_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2304_);
lean_ctor_set(v___x_2312_, 1, v___y_2272_);
lean_ctor_set(v___x_2312_, 2, v___x_2296_);
lean_ctor_set(v___x_2312_, 3, v___x_2311_);
v___x_2313_ = l_IO_Promise_result_x21___redArg(v___x_2087_);
v___x_2314_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2296_);
lean_ctor_set(v___x_2314_, 1, v___y_2272_);
lean_ctor_set(v___x_2314_, 2, v___x_2296_);
lean_ctor_set(v___x_2314_, 3, v___x_2313_);
lean_inc_ref(v___x_2303_);
v___x_2315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2303_);
lean_ctor_set(v___x_2315_, 1, v___x_2308_);
lean_ctor_set(v___x_2315_, 2, v___x_2310_);
lean_ctor_set(v___x_2315_, 3, v___x_2312_);
lean_ctor_set(v___x_2315_, 4, v___x_2314_);
v___x_2316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2316_, 0, v___x_2301_);
lean_ctor_set(v___x_2316_, 1, v___y_2273_);
lean_ctor_set(v___x_2316_, 2, v___y_2274_);
lean_ctor_set(v___x_2316_, 3, v___x_2315_);
lean_ctor_set(v___x_2316_, 4, v___y_2276_);
v___x_2317_ = lean_io_promise_resolve(v___x_2316_, v_prom_2080_);
if (!lean_is_scalar(v_old_x3f_2081_))
{
lean_object* v_val_2318_; lean_object* v___x_2320_; uint8_t v_isShared_2321_; uint8_t v_isSharedCheck_2329_; 
v_val_2318_ = lean_ctor_get(v_old_x3f_2081_, 0);
v_isSharedCheck_2329_ = !lean_is_exclusive(v_old_x3f_2081_);
if (v_isSharedCheck_2329_ == 0)
{
v___x_2320_ = v_old_x3f_2081_;
v_isShared_2321_ = v_isSharedCheck_2329_;
goto v_resetjp_2319_;
}
else
{
lean_inc(v_val_2318_);
lean_dec(v_old_x3f_2081_);
v___x_2320_ = lean_box(0);
v_isShared_2321_ = v_isSharedCheck_2329_;
goto v_resetjp_2319_;
}
v_resetjp_2319_:
{
lean_object* v_elabSnap_2322_; lean_object* v_stx_2323_; lean_object* v_elabSnap_2324_; lean_object* v___x_2325_; lean_object* v___x_2327_; 
v_elabSnap_2322_ = lean_ctor_get(v_val_2318_, 3);
lean_inc_ref(v_elabSnap_2322_);
v_stx_2323_ = lean_ctor_get(v_val_2318_, 1);
lean_inc(v_stx_2323_);
lean_dec(v_val_2318_);
v_elabSnap_2324_ = lean_ctor_get(v_elabSnap_2322_, 1);
lean_inc_ref(v_elabSnap_2324_);
lean_dec_ref(v_elabSnap_2322_);
v___x_2325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2325_, 0, v_stx_2323_);
lean_ctor_set(v___x_2325_, 1, v_elabSnap_2324_);
if (v_isShared_2321_ == 0)
{
lean_ctor_set(v___x_2320_, 0, v___x_2325_);
v___x_2327_ = v___x_2320_;
goto v_reusejp_2326_;
}
else
{
lean_object* v_reuseFailAlloc_2328_; 
v_reuseFailAlloc_2328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2328_, 0, v___x_2325_);
v___x_2327_ = v_reuseFailAlloc_2328_;
goto v_reusejp_2326_;
}
v_reusejp_2326_:
{
v___y_2221_ = v___x_2299_;
v___y_2222_ = v___x_2296_;
v___y_2223_ = v___x_2307_;
v___y_2224_ = v___x_2303_;
v___y_2225_ = v___x_2296_;
v___y_2226_ = v___x_2278_;
v___y_2227_ = v___x_2286_;
v___y_2228_ = v___x_2304_;
v___y_2229_ = v___x_2305_;
v___y_2230_ = v___x_2297_;
v___y_2231_ = v___x_2295_;
v___y_2232_ = v___x_2300_;
v___y_2233_ = v___x_2296_;
v___y_2234_ = v___x_2309_;
v___y_2235_ = v___x_2311_;
v___y_2236_ = v___y_2272_;
v___y_2237_ = v___y_2275_;
v___y_2238_ = v___x_2327_;
goto v___jp_2220_;
}
}
}
else
{
v___y_2221_ = v___x_2299_;
v___y_2222_ = v___x_2296_;
v___y_2223_ = v___x_2307_;
v___y_2224_ = v___x_2303_;
v___y_2225_ = v___x_2296_;
v___y_2226_ = v___x_2278_;
v___y_2227_ = v___x_2286_;
v___y_2228_ = v___x_2304_;
v___y_2229_ = v___x_2305_;
v___y_2230_ = v___x_2297_;
v___y_2231_ = v___x_2295_;
v___y_2232_ = v___x_2300_;
v___y_2233_ = v___x_2296_;
v___y_2234_ = v___x_2309_;
v___y_2235_ = v___x_2311_;
v___y_2236_ = v___y_2272_;
v___y_2237_ = v___y_2275_;
v___y_2238_ = v___x_2296_;
goto v___jp_2220_;
}
}
v___jp_2330_:
{
lean_object* v___x_2334_; uint8_t v___x_2335_; 
v___x_2334_ = l_Lean_Language_SnapshotTask_ReportingRange_ofOptionInheriting(v___y_2333_);
lean_inc(v_fst_2064_);
v___x_2335_ = l_Lean_Parser_isTerminalCommand(v_fst_2064_);
if (v___x_2335_ == 0)
{
lean_object* v___x_2336_; lean_object* v_toProcessingContext_2337_; lean_object* v_pos_2338_; lean_object* v_endPos_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2336_ = lean_io_promise_new();
v_toProcessingContext_2337_ = lean_ctor_get(v_a_2068_, 0);
v_pos_2338_ = lean_ctor_get(v_fst_2066_, 0);
v_endPos_2339_ = lean_ctor_get(v_toProcessingContext_2337_, 3);
lean_inc(v___x_2336_);
v___x_2340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2336_);
v___x_2341_ = lean_box(0);
lean_inc(v_endPos_2339_);
lean_inc(v_pos_2338_);
v___x_2342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2342_, 0, v_pos_2338_);
lean_ctor_set(v___x_2342_, 1, v_endPos_2339_);
v___x_2343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2343_, 0, v___x_2342_);
v___x_2344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2344_, 0, v_parseCancelTk_2082_);
v___x_2345_ = l_IO_Promise_result_x21___redArg(v___x_2336_);
lean_dec(v___x_2336_);
v___x_2346_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2346_, 0, v___x_2341_);
lean_ctor_set(v___x_2346_, 1, v___x_2343_);
lean_ctor_set(v___x_2346_, 2, v___x_2344_);
lean_ctor_set(v___x_2346_, 3, v___x_2345_);
v___x_2347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2346_);
v___y_2272_ = v___x_2334_;
v___y_2273_ = v___y_2331_;
v___y_2274_ = v___y_2332_;
v___y_2275_ = v___x_2340_;
v___y_2276_ = v___x_2347_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2348_; 
lean_dec_ref(v_parseCancelTk_2082_);
v___x_2348_ = lean_box(0);
v___y_2272_ = v___x_2334_;
v___y_2273_ = v___y_2331_;
v___y_2274_ = v___y_2332_;
v___y_2275_ = v___x_2348_;
v___y_2276_ = v___x_2348_;
goto v___jp_2271_;
}
}
v___jp_2349_:
{
lean_object* v___x_2352_; 
lean_inc(v_fst_2064_);
v___x_2352_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(v_fst_2064_);
if (!lean_is_scalar(v___x_2352_))
{
lean_object* v_val_2354_; lean_object* v___x_2356_; uint8_t v_isShared_2357_; uint8_t v_isSharedCheck_2362_; 
v_val_2354_ = lean_ctor_get(v___x_2352_, 0);
v_isSharedCheck_2362_ = !lean_is_exclusive(v___x_2352_);
if (v_isSharedCheck_2362_ == 0)
{
v___x_2356_ = v___x_2352_;
v_isShared_2357_ = v_isSharedCheck_2362_;
goto v_resetjp_2355_;
}
else
{
lean_inc(v_val_2354_);
lean_dec(v___x_2352_);
v___x_2356_ = lean_box(0);
v_isShared_2357_ = v_isSharedCheck_2362_;
goto v_resetjp_2355_;
}
v_resetjp_2355_:
{
lean_object* v___x_2358_; lean_object* v___x_2360_; 
lean_inc(v_val_2354_);
v___x_2358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2358_, 0, v_val_2354_);
lean_ctor_set(v___x_2358_, 1, v_val_2354_);
if (v_isShared_2357_ == 0)
{
lean_ctor_set(v___x_2356_, 0, v___x_2358_);
v___x_2360_ = v___x_2356_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v___x_2358_);
v___x_2360_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
v___y_2331_ = v_fst_2350_;
v___y_2332_ = v_snd_2351_;
v___y_2333_ = v___x_2360_;
goto v___jp_2330_;
}
}
}
else
{
lean_object* v___x_2353_; 
v___x_2353_ = lean_box(0);
v___y_2331_ = v_fst_2350_;
v___y_2332_ = v_snd_2351_;
v___y_2333_ = v___x_2353_;
goto v___jp_2330_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8___boxed(lean_object** _args){
lean_object* v_fst_2367_ = _args[0];
lean_object* v_revCmds_2368_ = _args[1];
lean_object* v_fst_2369_ = _args[2];
lean_object* v_val_2370_ = _args[3];
lean_object* v_a_2371_ = _args[4];
lean_object* v_snd_2372_ = _args[5];
lean_object* v___x_2373_ = _args[6];
lean_object* v___x_2374_ = _args[7];
lean_object* v___x_2375_ = _args[8];
lean_object* v___f_2376_ = _args[9];
lean_object* v___f_2377_ = _args[10];
lean_object* v___f_2378_ = _args[11];
lean_object* v_pos_2379_ = _args[12];
lean_object* v_cmdState_2380_ = _args[13];
lean_object* v___x_2381_ = _args[14];
lean_object* v_opts_2382_ = _args[15];
lean_object* v_prom_2383_ = _args[16];
lean_object* v_old_x3f_2384_ = _args[17];
lean_object* v_parseCancelTk_2385_ = _args[18];
lean_object* v___y_2386_ = _args[19];
_start:
{
uint8_t v_val_37129__boxed_2387_; uint8_t v___x_37132__boxed_2388_; lean_object* v_res_2389_; 
v_val_37129__boxed_2387_ = lean_unbox(v_val_2370_);
v___x_37132__boxed_2388_ = lean_unbox(v___x_2374_);
v_res_2389_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8(v_fst_2367_, v_revCmds_2368_, v_fst_2369_, v_val_37129__boxed_2387_, v_a_2371_, v_snd_2372_, v___x_2373_, v___x_37132__boxed_2388_, v___x_2375_, v___f_2376_, v___f_2377_, v___f_2378_, v_pos_2379_, v_cmdState_2380_, v___x_2381_, v_opts_2382_, v_prom_2383_, v_old_x3f_2384_, v_parseCancelTk_2385_);
lean_dec(v_prom_2383_);
lean_dec_ref(v_opts_2382_);
lean_dec_ref(v_a_2371_);
return v_res_2389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(lean_object* v_old_x3f_2392_, lean_object* v_parserState_2393_, lean_object* v_cmdState_2394_, lean_object* v_prom_2395_, uint8_t v_sync_2396_, lean_object* v_parseCancelTk_2397_, lean_object* v_revCmds_2398_, lean_object* v_a_2399_){
_start:
{
lean_object* v_toSnapshot_2402_; lean_object* v_stx_2403_; lean_object* v_parserState_2404_; lean_object* v_elabSnap_2405_; lean_object* v_val_2406_; lean_object* v_newParserState_2407_; lean_object* v___y_2441_; lean_object* v___f_2442_; lean_object* v___f_2443_; lean_object* v___f_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___y_2448_; lean_object* v___y_2449_; lean_object* v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; uint8_t v___y_2453_; lean_object* v___y_2454_; lean_object* v___y_2455_; lean_object* v___y_2456_; lean_object* v___y_2457_; lean_object* v___y_2458_; uint8_t v___y_2459_; lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___y_2464_; lean_object* v___y_2473_; lean_object* v___y_2474_; lean_object* v___y_2475_; lean_object* v___y_2476_; uint8_t v___y_2477_; lean_object* v___y_2478_; lean_object* v___y_2479_; lean_object* v___y_2480_; lean_object* v___y_2481_; lean_object* v___y_2482_; uint8_t v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2485_; lean_object* v___y_2486_; lean_object* v_fst_2487_; lean_object* v_snd_2488_; lean_object* v___y_2501_; uint8_t v___y_2502_; lean_object* v___y_2503_; lean_object* v___y_2538_; lean_object* v___y_2539_; lean_object* v___y_2540_; lean_object* v___y_2541_; lean_object* v___y_2542_; lean_object* v___y_2543_; lean_object* v___y_2544_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; lean_object* v___x_2574_; 
v___f_2442_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__0));
v___f_2443_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__1));
v___f_2444_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__2));
v___x_2445_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2446_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_2574_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__6));
if (lean_obj_tag(v_old_x3f_2392_) == 1)
{
lean_object* v_val_2607_; lean_object* v_nextCmdSnap_x3f_2608_; 
v_val_2607_ = lean_ctor_get(v_old_x3f_2392_, 0);
v_nextCmdSnap_x3f_2608_ = lean_ctor_get(v_val_2607_, 4);
if (!lean_is_scalar(v_nextCmdSnap_x3f_2608_))
{
lean_object* v_toSnapshot_2609_; lean_object* v_stx_2610_; lean_object* v_parserState_2611_; lean_object* v_elabSnap_2612_; lean_object* v_val_2613_; lean_object* v___x_2614_; 
v_toSnapshot_2609_ = lean_ctor_get(v_val_2607_, 0);
v_stx_2610_ = lean_ctor_get(v_val_2607_, 1);
v_parserState_2611_ = lean_ctor_get(v_val_2607_, 2);
v_elabSnap_2612_ = lean_ctor_get(v_val_2607_, 3);
v_val_2613_ = lean_ctor_get(v_nextCmdSnap_x3f_2608_, 0);
lean_inc(v_val_2613_);
v___x_2614_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_2613_);
if (lean_obj_tag(v___x_2614_) == 1)
{
lean_object* v_val_2615_; lean_object* v_nextCmdSnap_x3f_2616_; 
v_val_2615_ = lean_ctor_get(v___x_2614_, 0);
lean_inc(v_val_2615_);
lean_dec_ref_known(v___x_2614_, 1);
v_nextCmdSnap_x3f_2616_ = lean_ctor_get(v_val_2615_, 4);
lean_inc(v_nextCmdSnap_x3f_2616_);
lean_dec(v_val_2615_);
if (!lean_is_scalar(v_nextCmdSnap_x3f_2616_))
{
lean_object* v_val_2617_; lean_object* v___x_2618_; 
v_val_2617_ = lean_ctor_get(v_nextCmdSnap_x3f_2616_, 0);
lean_inc(v_val_2617_);
lean_dec_ref_known(v_nextCmdSnap_x3f_2616_, 1);
v___x_2618_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_2617_);
if (lean_obj_tag(v___x_2618_) == 1)
{
lean_object* v_val_2619_; lean_object* v_parserState_2620_; lean_object* v_pos_2621_; uint8_t v___x_2622_; 
v_val_2619_ = lean_ctor_get(v___x_2618_, 0);
lean_inc(v_val_2619_);
lean_dec_ref_known(v___x_2618_, 1);
v_parserState_2620_ = lean_ctor_get(v_val_2619_, 2);
lean_inc_ref(v_parserState_2620_);
lean_dec(v_val_2619_);
v_pos_2621_ = lean_ctor_get(v_parserState_2620_, 0);
lean_inc(v_pos_2621_);
lean_dec_ref(v_parserState_2620_);
v___x_2622_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_2621_, v_a_2399_);
lean_dec(v_pos_2621_);
if (v___x_2622_ == 0)
{
goto v___jp_2575_;
}
else
{
lean_inc(v_val_2613_);
lean_inc_ref(v_elabSnap_2612_);
lean_inc_ref_n(v_parserState_2611_, 2);
lean_inc(v_stx_2610_);
lean_inc_ref(v_toSnapshot_2609_);
lean_dec_ref_known(v_old_x3f_2392_, 1);
lean_dec_ref(v_parseCancelTk_2397_);
lean_dec_ref(v_cmdState_2394_);
lean_dec_ref(v_parserState_2393_);
v_toSnapshot_2402_ = v_toSnapshot_2609_;
v_stx_2403_ = v_stx_2610_;
v_parserState_2404_ = v_parserState_2611_;
v_elabSnap_2405_ = v_elabSnap_2612_;
v_val_2406_ = v_val_2613_;
v_newParserState_2407_ = v_parserState_2611_;
goto v___jp_2401_;
}
}
else
{
lean_dec(v___x_2618_);
goto v___jp_2575_;
}
}
else
{
goto v___jp_2575_;
}
}
else
{
lean_dec(v___x_2614_);
goto v___jp_2575_;
}
}
else
{
goto v___jp_2575_;
}
}
else
{
goto v___jp_2575_;
}
v___jp_2401_:
{
lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v_resultSnap_2410_; lean_object* v_task_2411_; lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2434_; 
v___x_2408_ = lean_io_promise_new();
v___x_2409_ = l_IO_CancelToken_new();
v_resultSnap_2410_ = lean_ctor_get(v_elabSnap_2405_, 2);
lean_inc_ref(v_resultSnap_2410_);
v_task_2411_ = lean_ctor_get(v_resultSnap_2410_, 3);
v_isSharedCheck_2434_ = !lean_is_exclusive(v_resultSnap_2410_);
if (v_isSharedCheck_2434_ == 0)
{
lean_object* v_unused_2435_; lean_object* v_unused_2436_; lean_object* v_unused_2437_; 
v_unused_2435_ = lean_ctor_get(v_resultSnap_2410_, 2);
lean_dec(v_unused_2435_);
v_unused_2436_ = lean_ctor_get(v_resultSnap_2410_, 1);
lean_dec(v_unused_2436_);
v_unused_2437_ = lean_ctor_get(v_resultSnap_2410_, 0);
lean_dec(v_unused_2437_);
v___x_2413_ = v_resultSnap_2410_;
v_isShared_2414_ = v_isSharedCheck_2434_;
goto v_resetjp_2412_;
}
else
{
lean_inc(v_task_2411_);
lean_dec(v_resultSnap_2410_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2434_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v___x_2415_; lean_object* v___f_2416_; lean_object* v___x_2417_; uint8_t v___x_2418_; lean_object* v___x_2419_; lean_object* v_toProcessingContext_2420_; lean_object* v_pos_2421_; lean_object* v_endPos_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2429_; 
v___x_2415_ = lean_box(v_sync_2396_);
lean_inc_ref(v_a_2399_);
lean_inc_ref(v___x_2409_);
lean_inc(v___x_2408_);
lean_inc_ref(v_newParserState_2407_);
lean_inc(v_stx_2403_);
v___f_2416_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1___boxed), 10, 8);
lean_closure_set(v___f_2416_, 0, v_val_2406_);
lean_closure_set(v___f_2416_, 1, v_stx_2403_);
lean_closure_set(v___f_2416_, 2, v_revCmds_2398_);
lean_closure_set(v___f_2416_, 3, v_newParserState_2407_);
lean_closure_set(v___f_2416_, 4, v___x_2408_);
lean_closure_set(v___f_2416_, 5, v___x_2415_);
lean_closure_set(v___f_2416_, 6, v___x_2409_);
lean_closure_set(v___f_2416_, 7, v_a_2399_);
v___x_2417_ = lean_unsigned_to_nat(0u);
v___x_2418_ = 1;
v___x_2419_ = l_BaseIO_chainTask___redArg(v_task_2411_, v___f_2416_, v___x_2417_, v___x_2418_);
v_toProcessingContext_2420_ = lean_ctor_get(v_a_2399_, 0);
v_pos_2421_ = lean_ctor_get(v_newParserState_2407_, 0);
lean_inc(v_pos_2421_);
lean_dec_ref(v_newParserState_2407_);
v_endPos_2422_ = lean_ctor_get(v_toProcessingContext_2420_, 3);
v___x_2423_ = lean_box(0);
lean_inc(v_endPos_2422_);
v___x_2424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2424_, 0, v_pos_2421_);
lean_ctor_set(v___x_2424_, 1, v_endPos_2422_);
v___x_2425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2425_, 0, v___x_2424_);
v___x_2426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2426_, 0, v___x_2409_);
v___x_2427_ = l_IO_Promise_result_x21___redArg(v___x_2408_);
lean_dec(v___x_2408_);
if (v_isShared_2414_ == 0)
{
lean_ctor_set(v___x_2413_, 3, v___x_2427_);
lean_ctor_set(v___x_2413_, 2, v___x_2426_);
lean_ctor_set(v___x_2413_, 1, v___x_2425_);
lean_ctor_set(v___x_2413_, 0, v___x_2423_);
v___x_2429_ = v___x_2413_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v___x_2423_);
lean_ctor_set(v_reuseFailAlloc_2433_, 1, v___x_2425_);
lean_ctor_set(v_reuseFailAlloc_2433_, 2, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2433_, 3, v___x_2427_);
v___x_2429_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; 
v___x_2430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2429_);
v___x_2431_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2431_, 0, v_toSnapshot_2402_);
lean_ctor_set(v___x_2431_, 1, v_stx_2403_);
lean_ctor_set(v___x_2431_, 2, v_parserState_2404_);
lean_ctor_set(v___x_2431_, 3, v_elabSnap_2405_);
lean_ctor_set(v___x_2431_, 4, v___x_2430_);
v___x_2432_ = lean_io_promise_resolve(v___x_2431_, v_prom_2395_);
lean_dec(v_prom_2395_);
return v___x_2432_;
}
}
}
v___jp_2438_:
{
lean_object* v___x_2439_; 
v___x_2439_ = lean_box(0);
return v___x_2439_;
}
v___jp_2440_:
{
goto v___jp_2438_;
}
v___jp_2447_:
{
lean_object* v___x_2465_; uint8_t v___x_2466_; 
v___x_2465_ = l_Lean_Language_SnapshotTask_ReportingRange_ofOptionInheriting(v___y_2464_);
v___x_2466_ = l_Lean_Parser_isTerminalCommand(v___y_2462_);
if (v___x_2466_ == 0)
{
lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; 
v___x_2467_ = lean_io_promise_new();
v___x_2468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2467_);
v___x_2469_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2465_, v___y_2455_, v___y_2448_, v_revCmds_2398_, v___y_2451_, v___y_2453_, v_a_2399_, v___y_2457_, v___y_2463_, v___y_2459_, v___y_2452_, v___y_2458_, v___y_2449_, v___x_2445_, v___f_2444_, v___f_2443_, v___f_2442_, v___y_2460_, v_cmdState_2394_, v___y_2450_, v___x_2446_, v___y_2454_, v___y_2456_, v___y_2461_, v_prom_2395_, v_old_x3f_2392_, v_parseCancelTk_2397_, v___x_2468_);
lean_dec(v_prom_2395_);
lean_dec_ref(v___y_2454_);
lean_dec(v___y_2449_);
lean_dec(v___y_2455_);
v___y_2441_ = v___x_2469_;
goto v___jp_2440_;
}
else
{
lean_object* v___x_2470_; lean_object* v___x_2471_; 
v___x_2470_ = lean_box(0);
v___x_2471_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2465_, v___y_2455_, v___y_2448_, v_revCmds_2398_, v___y_2451_, v___y_2453_, v_a_2399_, v___y_2457_, v___y_2463_, v___y_2459_, v___y_2452_, v___y_2458_, v___y_2449_, v___x_2445_, v___f_2444_, v___f_2443_, v___f_2442_, v___y_2460_, v_cmdState_2394_, v___y_2450_, v___x_2446_, v___y_2454_, v___y_2456_, v___y_2461_, v_prom_2395_, v_old_x3f_2392_, v_parseCancelTk_2397_, v___x_2470_);
lean_dec(v_prom_2395_);
lean_dec_ref(v___y_2454_);
lean_dec(v___y_2449_);
lean_dec(v___y_2455_);
v___y_2441_ = v___x_2471_;
goto v___jp_2440_;
}
}
v___jp_2472_:
{
lean_object* v___x_2489_; 
lean_inc(v___y_2486_);
v___x_2489_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(v___y_2486_);
if (!lean_is_scalar(v___x_2489_))
{
lean_object* v_val_2491_; lean_object* v___x_2493_; uint8_t v_isShared_2494_; uint8_t v_isSharedCheck_2499_; 
v_val_2491_ = lean_ctor_get(v___x_2489_, 0);
v_isSharedCheck_2499_ = !lean_is_exclusive(v___x_2489_);
if (v_isSharedCheck_2499_ == 0)
{
v___x_2493_ = v___x_2489_;
v_isShared_2494_ = v_isSharedCheck_2499_;
goto v_resetjp_2492_;
}
else
{
lean_inc(v_val_2491_);
lean_dec(v___x_2489_);
v___x_2493_ = lean_box(0);
v_isShared_2494_ = v_isSharedCheck_2499_;
goto v_resetjp_2492_;
}
v_resetjp_2492_:
{
lean_object* v___x_2495_; lean_object* v___x_2497_; 
lean_inc(v_val_2491_);
v___x_2495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2495_, 0, v_val_2491_);
lean_ctor_set(v___x_2495_, 1, v_val_2491_);
if (v_isShared_2494_ == 0)
{
lean_ctor_set(v___x_2493_, 0, v___x_2495_);
v___x_2497_ = v___x_2493_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v___x_2495_);
v___x_2497_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
v___y_2448_ = v___y_2473_;
v___y_2449_ = v___y_2474_;
v___y_2450_ = v___y_2475_;
v___y_2451_ = v___y_2476_;
v___y_2452_ = v_fst_2487_;
v___y_2453_ = v___y_2477_;
v___y_2454_ = v___y_2478_;
v___y_2455_ = v___y_2479_;
v___y_2456_ = v___y_2480_;
v___y_2457_ = v___y_2481_;
v___y_2458_ = v___y_2482_;
v___y_2459_ = v___y_2483_;
v___y_2460_ = v___y_2484_;
v___y_2461_ = v_snd_2488_;
v___y_2462_ = v___y_2486_;
v___y_2463_ = v___y_2485_;
v___y_2464_ = v___x_2497_;
goto v___jp_2447_;
}
}
}
else
{
lean_object* v___x_2490_; 
v___x_2490_ = lean_box(0);
v___y_2448_ = v___y_2473_;
v___y_2449_ = v___y_2474_;
v___y_2450_ = v___y_2475_;
v___y_2451_ = v___y_2476_;
v___y_2452_ = v_fst_2487_;
v___y_2453_ = v___y_2477_;
v___y_2454_ = v___y_2478_;
v___y_2455_ = v___y_2479_;
v___y_2456_ = v___y_2480_;
v___y_2457_ = v___y_2481_;
v___y_2458_ = v___y_2482_;
v___y_2459_ = v___y_2483_;
v___y_2460_ = v___y_2484_;
v___y_2461_ = v_snd_2488_;
v___y_2462_ = v___y_2486_;
v___y_2463_ = v___y_2485_;
v___y_2464_ = v___x_2490_;
goto v___jp_2447_;
}
}
v___jp_2500_:
{
lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; uint8_t v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; 
v___x_2504_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
v___x_2505_ = l_Lean_Name_str___override(v___y_2503_, v___x_2504_);
v___x_2506_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2507_ = l_Lean_Name_str___override(v___x_2505_, v___x_2506_);
v___x_2508_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2509_ = l_Lean_Name_str___override(v___x_2507_, v___x_2508_);
v___x_2510_ = l_Lean_Name_str___override(v___x_2509_, v___x_2506_);
v___x_2511_ = lean_unsigned_to_nat(0u);
v___x_2512_ = l_Lean_Name_num___override(v___x_2510_, v___x_2511_);
v___x_2513_ = l_Lean_Name_str___override(v___x_2512_, v___x_2506_);
v___x_2514_ = l_Lean_Name_str___override(v___x_2513_, v___x_2508_);
v___x_2515_ = l_Lean_Name_str___override(v___x_2514_, v___x_2506_);
v___x_2516_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2517_ = l_Lean_Name_str___override(v___x_2515_, v___x_2516_);
v___x_2518_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2519_ = l_Lean_Name_str___override(v___x_2517_, v___x_2518_);
v___x_2520_ = l_Lean_Name_toString(v___x_2519_, v___y_2502_);
v___x_2521_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2522_ = lean_box(0);
v___x_2523_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_2524_ = 0;
v___x_2525_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2525_, 0, v___x_2520_);
lean_ctor_set(v___x_2525_, 1, v___x_2521_);
lean_ctor_set(v___x_2525_, 2, v___x_2522_);
lean_ctor_set(v___x_2525_, 3, v___x_2523_);
lean_ctor_set_uint8(v___x_2525_, sizeof(void*)*4, v___x_2524_);
v___x_2526_ = lean_box(0);
v___x_2527_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3);
v___x_2528_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4));
lean_inc_ref_n(v___x_2525_, 3);
v___x_2529_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2525_);
lean_ctor_set(v___x_2529_, 1, v_cmdState_2394_);
lean_ctor_set(v___x_2529_, 2, v___x_2528_);
v___x_2530_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_2522_, v___x_2529_);
v___x_2531_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_2522_, v___x_2525_);
v___x_2532_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5);
v___x_2533_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2525_);
lean_ctor_set(v___x_2533_, 1, v___x_2527_);
lean_ctor_set(v___x_2533_, 2, v___x_2530_);
lean_ctor_set(v___x_2533_, 3, v___x_2531_);
lean_ctor_set(v___x_2533_, 4, v___x_2532_);
v___x_2534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2534_, 0, v___x_2525_);
lean_ctor_set(v___x_2534_, 1, v___x_2526_);
lean_ctor_set(v___x_2534_, 2, v___y_2501_);
lean_ctor_set(v___x_2534_, 3, v___x_2533_);
lean_ctor_set(v___x_2534_, 4, v___x_2522_);
v___x_2535_ = lean_io_promise_resolve(v___x_2534_, v_prom_2395_);
lean_dec(v_prom_2395_);
v___x_2536_ = lean_box(0);
return v___x_2536_;
}
v___jp_2537_:
{
uint8_t v___x_2548_; uint8_t v___x_2549_; 
v___x_2548_ = l_IO_CancelToken_isSet(v_parseCancelTk_2397_);
v___x_2549_ = 1;
if (v___x_2548_ == 0)
{
lean_dec(v___y_2547_);
if (v_sync_2396_ == 0)
{
lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; uint8_t v___x_2555_; 
v___x_2550_ = lean_io_promise_new();
v___x_2551_ = lean_io_promise_new();
v___x_2552_ = lean_io_promise_new();
v___x_2553_ = lean_io_promise_new();
v___x_2554_ = l_Lean_internal_cmdlineSnapshots;
v___x_2555_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v___y_2546_, v___x_2554_);
lean_dec_ref(v___y_2546_);
if (v___x_2555_ == 0)
{
lean_inc(v___y_2544_);
v___y_2473_ = v___y_2538_;
v___y_2474_ = v___x_2551_;
v___y_2475_ = v___x_2552_;
v___y_2476_ = v___y_2539_;
v___y_2477_ = v___x_2548_;
v___y_2478_ = v___y_2540_;
v___y_2479_ = v___x_2553_;
v___y_2480_ = v___x_2554_;
v___y_2481_ = v___y_2541_;
v___y_2482_ = v___x_2550_;
v___y_2483_ = v___x_2549_;
v___y_2484_ = v___y_2542_;
v___y_2485_ = v___y_2543_;
v___y_2486_ = v___y_2544_;
v_fst_2487_ = v___y_2544_;
v_snd_2488_ = v___y_2545_;
goto v___jp_2472_;
}
else
{
uint8_t v___x_2556_; 
lean_inc(v___y_2544_);
v___x_2556_ = l_Lean_Parser_isTerminalCommand(v___y_2544_);
if (v___x_2556_ == 0)
{
lean_object* v___x_2557_; lean_object* v___x_2558_; 
lean_dec_ref(v___y_2545_);
v___x_2557_ = lean_box(0);
v___x_2558_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v___y_2473_ = v___y_2538_;
v___y_2474_ = v___x_2551_;
v___y_2475_ = v___x_2552_;
v___y_2476_ = v___y_2539_;
v___y_2477_ = v___x_2548_;
v___y_2478_ = v___y_2540_;
v___y_2479_ = v___x_2553_;
v___y_2480_ = v___x_2554_;
v___y_2481_ = v___y_2541_;
v___y_2482_ = v___x_2550_;
v___y_2483_ = v___x_2549_;
v___y_2484_ = v___y_2542_;
v___y_2485_ = v___y_2543_;
v___y_2486_ = v___y_2544_;
v_fst_2487_ = v___x_2557_;
v_snd_2488_ = v___x_2558_;
goto v___jp_2472_;
}
else
{
lean_inc(v___y_2544_);
v___y_2473_ = v___y_2538_;
v___y_2474_ = v___x_2551_;
v___y_2475_ = v___x_2552_;
v___y_2476_ = v___y_2539_;
v___y_2477_ = v___x_2548_;
v___y_2478_ = v___y_2540_;
v___y_2479_ = v___x_2553_;
v___y_2480_ = v___x_2554_;
v___y_2481_ = v___y_2541_;
v___y_2482_ = v___x_2550_;
v___y_2483_ = v___x_2549_;
v___y_2484_ = v___y_2542_;
v___y_2485_ = v___y_2543_;
v___y_2486_ = v___y_2544_;
v_fst_2487_ = v___y_2544_;
v_snd_2488_ = v___y_2545_;
goto v___jp_2472_;
}
}
}
else
{
lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___f_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; 
lean_dec_ref(v___y_2546_);
lean_dec_ref(v___y_2545_);
lean_dec(v___y_2544_);
v___x_2559_ = lean_box(v___x_2548_);
v___x_2560_ = lean_box(v___x_2549_);
lean_inc_ref(v_a_2399_);
v___f_2561_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8___boxed), 20, 19);
lean_closure_set(v___f_2561_, 0, v___y_2538_);
lean_closure_set(v___f_2561_, 1, v_revCmds_2398_);
lean_closure_set(v___f_2561_, 2, v___y_2539_);
lean_closure_set(v___f_2561_, 3, v___x_2559_);
lean_closure_set(v___f_2561_, 4, v_a_2399_);
lean_closure_set(v___f_2561_, 5, v___y_2541_);
lean_closure_set(v___f_2561_, 6, v___y_2543_);
lean_closure_set(v___f_2561_, 7, v___x_2560_);
lean_closure_set(v___f_2561_, 8, v___x_2445_);
lean_closure_set(v___f_2561_, 9, v___f_2444_);
lean_closure_set(v___f_2561_, 10, v___f_2443_);
lean_closure_set(v___f_2561_, 11, v___f_2442_);
lean_closure_set(v___f_2561_, 12, v___y_2542_);
lean_closure_set(v___f_2561_, 13, v_cmdState_2394_);
lean_closure_set(v___f_2561_, 14, v___x_2446_);
lean_closure_set(v___f_2561_, 15, v___y_2540_);
lean_closure_set(v___f_2561_, 16, v_prom_2395_);
lean_closure_set(v___f_2561_, 17, v_old_x3f_2392_);
lean_closure_set(v___f_2561_, 18, v_parseCancelTk_2397_);
v___x_2562_ = lean_unsigned_to_nat(0u);
v___x_2563_ = lean_io_as_task(v___f_2561_, v___x_2562_);
lean_dec_ref(v___x_2563_);
goto v___jp_2438_;
}
}
else
{
lean_dec_ref(v___y_2546_);
lean_dec(v___y_2544_);
lean_dec(v___y_2543_);
lean_dec(v___y_2542_);
lean_dec_ref(v___y_2541_);
lean_dec_ref(v___y_2540_);
lean_dec_ref(v___y_2539_);
lean_dec(v___y_2538_);
lean_dec(v_revCmds_2398_);
lean_dec_ref(v_parseCancelTk_2397_);
if (lean_obj_tag(v_old_x3f_2392_) == 1)
{
lean_object* v_val_2564_; lean_object* v___x_2565_; lean_object* v_children_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; uint8_t v___x_2569_; 
v_val_2564_ = lean_ctor_get(v_old_x3f_2392_, 0);
lean_inc(v_val_2564_);
lean_dec_ref_known(v_old_x3f_2392_, 1);
v___x_2565_ = l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__5(v_val_2564_);
v_children_2566_ = lean_ctor_get(v___x_2565_, 1);
lean_inc_ref(v_children_2566_);
lean_dec_ref(v___x_2565_);
v___x_2567_ = lean_unsigned_to_nat(0u);
v___x_2568_ = lean_array_get_size(v_children_2566_);
v___x_2569_ = lean_nat_dec_lt(v___x_2567_, v___x_2568_);
if (v___x_2569_ == 0)
{
lean_dec_ref(v_children_2566_);
v___y_2501_ = v___y_2545_;
v___y_2502_ = v___x_2549_;
v___y_2503_ = v___y_2547_;
goto v___jp_2500_;
}
else
{
lean_object* v___x_2570_; size_t v___x_2571_; size_t v___x_2572_; lean_object* v___x_2573_; 
v___x_2570_ = lean_box(0);
v___x_2571_ = ((size_t)0ULL);
v___x_2572_ = lean_usize_of_nat(v___x_2568_);
v___x_2573_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_children_2566_, v___x_2571_, v___x_2572_, v___x_2570_);
lean_dec_ref(v_children_2566_);
v___y_2501_ = v___y_2545_;
v___y_2502_ = v___x_2549_;
v___y_2503_ = v___y_2547_;
goto v___jp_2500_;
}
}
else
{
lean_dec(v_old_x3f_2392_);
v___y_2501_ = v___y_2545_;
v___y_2502_ = v___x_2549_;
v___y_2503_ = v___y_2547_;
goto v___jp_2500_;
}
}
}
v___jp_2575_:
{
lean_object* v_env_2576_; lean_object* v_scopes_2577_; lean_object* v___x_2578_; lean_object* v_opts_2579_; lean_object* v_currNamespace_2580_; lean_object* v_openDecls_2581_; lean_object* v___x_2582_; lean_object* v___f_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v_snd_2587_; 
v_env_2576_ = lean_ctor_get(v_cmdState_2394_, 0);
v_scopes_2577_ = lean_ctor_get(v_cmdState_2394_, 2);
v___x_2578_ = l_List_head_x21___redArg(v___x_2445_, v_scopes_2577_);
v_opts_2579_ = lean_ctor_get(v___x_2578_, 1);
lean_inc_ref_n(v_opts_2579_, 2);
v_currNamespace_2580_ = lean_ctor_get(v___x_2578_, 2);
lean_inc(v_currNamespace_2580_);
v_openDecls_2581_ = lean_ctor_get(v___x_2578_, 3);
lean_inc(v_openDecls_2581_);
lean_dec(v___x_2578_);
lean_inc_ref(v_env_2576_);
v___x_2582_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2582_, 0, v_env_2576_);
lean_ctor_set(v___x_2582_, 1, v_opts_2579_);
lean_ctor_set(v___x_2582_, 2, v_currNamespace_2580_);
lean_ctor_set(v___x_2582_, 3, v_openDecls_2581_);
lean_inc_ref(v_parserState_2393_);
lean_inc_ref(v_a_2399_);
v___f_2583_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2583_, 0, v_a_2399_);
lean_closure_set(v___f_2583_, 1, v___x_2582_);
lean_closure_set(v___f_2583_, 2, v_parserState_2393_);
v___x_2584_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__7));
v___x_2585_ = lean_box(0);
v___x_2586_ = lean_profileit(v___x_2584_, v_opts_2579_, v___f_2583_, v___x_2585_);
v_snd_2587_ = lean_ctor_get(v___x_2586_, 1);
lean_inc(v_snd_2587_);
if (lean_obj_tag(v_old_x3f_2392_) == 1)
{
lean_object* v_val_2588_; lean_object* v_fst_2589_; lean_object* v_fst_2590_; lean_object* v_snd_2591_; lean_object* v_pos_2592_; lean_object* v_toSnapshot_2593_; lean_object* v_stx_2594_; lean_object* v_parserState_2595_; lean_object* v_elabSnap_2596_; lean_object* v_nextCmdSnap_x3f_2597_; uint8_t v___x_2598_; 
v_val_2588_ = lean_ctor_get(v_old_x3f_2392_, 0);
v_fst_2589_ = lean_ctor_get(v___x_2586_, 0);
lean_inc_n(v_fst_2589_, 2);
lean_dec(v___x_2586_);
v_fst_2590_ = lean_ctor_get(v_snd_2587_, 0);
lean_inc(v_fst_2590_);
v_snd_2591_ = lean_ctor_get(v_snd_2587_, 1);
lean_inc(v_snd_2591_);
lean_dec(v_snd_2587_);
v_pos_2592_ = lean_ctor_get(v_parserState_2393_, 0);
lean_inc(v_pos_2592_);
lean_dec_ref(v_parserState_2393_);
v_toSnapshot_2593_ = lean_ctor_get(v_val_2588_, 0);
v_stx_2594_ = lean_ctor_get(v_val_2588_, 1);
v_parserState_2595_ = lean_ctor_get(v_val_2588_, 2);
v_elabSnap_2596_ = lean_ctor_get(v_val_2588_, 3);
v_nextCmdSnap_x3f_2597_ = lean_ctor_get(v_val_2588_, 4);
lean_inc(v_stx_2594_);
v___x_2598_ = l_Lean_Syntax_eqWithInfo(v_fst_2589_, v_stx_2594_);
if (v___x_2598_ == 0)
{
if (!lean_is_scalar(v_nextCmdSnap_x3f_2597_))
{
lean_object* v_val_2599_; lean_object* v___x_2600_; 
v_val_2599_ = lean_ctor_get(v_nextCmdSnap_x3f_2597_, 0);
lean_inc(v_val_2599_);
v___x_2600_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___x_2574_, v_val_2599_);
lean_inc_ref(v_opts_2579_);
lean_inc(v_fst_2590_);
lean_inc(v_fst_2589_);
v___y_2538_ = v_fst_2589_;
v___y_2539_ = v_fst_2590_;
v___y_2540_ = v_opts_2579_;
v___y_2541_ = v_snd_2591_;
v___y_2542_ = v_pos_2592_;
v___y_2543_ = v___x_2585_;
v___y_2544_ = v_fst_2589_;
v___y_2545_ = v_fst_2590_;
v___y_2546_ = v_opts_2579_;
v___y_2547_ = v___x_2585_;
goto v___jp_2537_;
}
else
{
lean_inc_ref(v_opts_2579_);
lean_inc(v_fst_2590_);
lean_inc(v_fst_2589_);
v___y_2538_ = v_fst_2589_;
v___y_2539_ = v_fst_2590_;
v___y_2540_ = v_opts_2579_;
v___y_2541_ = v_snd_2591_;
v___y_2542_ = v_pos_2592_;
v___y_2543_ = v___x_2585_;
v___y_2544_ = v_fst_2589_;
v___y_2545_ = v_fst_2590_;
v___y_2546_ = v_opts_2579_;
v___y_2547_ = v___x_2585_;
goto v___jp_2537_;
}
}
else
{
lean_inc(v_val_2588_);
lean_dec(v_pos_2592_);
lean_dec(v_snd_2591_);
lean_dec(v_fst_2589_);
lean_dec_ref_known(v_old_x3f_2392_, 1);
lean_dec_ref(v_opts_2579_);
lean_dec_ref(v_parseCancelTk_2397_);
lean_dec_ref(v_cmdState_2394_);
if (lean_obj_tag(v_nextCmdSnap_x3f_2597_) == 1)
{
lean_object* v_val_2601_; 
lean_inc_ref(v_nextCmdSnap_x3f_2597_);
lean_inc_ref(v_elabSnap_2596_);
lean_inc_ref(v_parserState_2595_);
lean_inc(v_stx_2594_);
lean_inc_ref(v_toSnapshot_2593_);
lean_dec(v_val_2588_);
v_val_2601_ = lean_ctor_get(v_nextCmdSnap_x3f_2597_, 0);
lean_inc(v_val_2601_);
lean_dec_ref_known(v_nextCmdSnap_x3f_2597_, 1);
v_toSnapshot_2402_ = v_toSnapshot_2593_;
v_stx_2403_ = v_stx_2594_;
v_parserState_2404_ = v_parserState_2595_;
v_elabSnap_2405_ = v_elabSnap_2596_;
v_val_2406_ = v_val_2601_;
v_newParserState_2407_ = v_fst_2590_;
goto v___jp_2401_;
}
else
{
lean_object* v___x_2602_; 
lean_dec(v_fst_2590_);
lean_dec(v_revCmds_2398_);
v___x_2602_ = lean_io_promise_resolve(v_val_2588_, v_prom_2395_);
lean_dec(v_prom_2395_);
return v___x_2602_;
}
}
}
else
{
lean_object* v_fst_2603_; lean_object* v_fst_2604_; lean_object* v_snd_2605_; lean_object* v_pos_2606_; 
v_fst_2603_ = lean_ctor_get(v___x_2586_, 0);
lean_inc_n(v_fst_2603_, 2);
lean_dec(v___x_2586_);
v_fst_2604_ = lean_ctor_get(v_snd_2587_, 0);
lean_inc_n(v_fst_2604_, 2);
v_snd_2605_ = lean_ctor_get(v_snd_2587_, 1);
lean_inc(v_snd_2605_);
lean_dec(v_snd_2587_);
v_pos_2606_ = lean_ctor_get(v_parserState_2393_, 0);
lean_inc(v_pos_2606_);
lean_dec_ref(v_parserState_2393_);
lean_inc_ref(v_opts_2579_);
v___y_2538_ = v_fst_2603_;
v___y_2539_ = v_fst_2604_;
v___y_2540_ = v_opts_2579_;
v___y_2541_ = v_snd_2605_;
v___y_2542_ = v_pos_2606_;
v___y_2543_ = v___x_2585_;
v___y_2544_ = v_fst_2603_;
v___y_2545_ = v_fst_2604_;
v___y_2546_ = v_opts_2579_;
v___y_2547_ = v___x_2585_;
goto v___jp_2537_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0(lean_object* v_oldResult_2623_, lean_object* v_stx_2624_, lean_object* v_revCmds_2625_, lean_object* v_newParserState_2626_, lean_object* v_val_2627_, uint8_t v_sync_2628_, lean_object* v_val_2629_, lean_object* v_a_2630_, lean_object* v_oldNext_2631_){
_start:
{
lean_object* v_cmdState_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; 
v_cmdState_2633_ = lean_ctor_get(v_oldResult_2623_, 1);
lean_inc_ref(v_cmdState_2633_);
lean_dec_ref(v_oldResult_2623_);
v___x_2634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2634_, 0, v_oldNext_2631_);
v___x_2635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2635_, 0, v_stx_2624_);
lean_ctor_set(v___x_2635_, 1, v_revCmds_2625_);
v___x_2636_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2634_, v_newParserState_2626_, v_cmdState_2633_, v_val_2627_, v_sync_2628_, v_val_2629_, v___x_2635_, v_a_2630_);
return v___x_2636_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___boxed(lean_object** _args){
lean_object* v___x_2637_ = _args[0];
lean_object* v_val_2638_ = _args[1];
lean_object* v_fst_2639_ = _args[2];
lean_object* v_revCmds_2640_ = _args[3];
lean_object* v_fst_2641_ = _args[4];
lean_object* v_val_2642_ = _args[5];
lean_object* v_a_2643_ = _args[6];
lean_object* v_snd_2644_ = _args[7];
lean_object* v___x_2645_ = _args[8];
lean_object* v___x_2646_ = _args[9];
lean_object* v_fst_2647_ = _args[10];
lean_object* v_val_2648_ = _args[11];
lean_object* v_val_2649_ = _args[12];
lean_object* v___x_2650_ = _args[13];
lean_object* v___f_2651_ = _args[14];
lean_object* v___f_2652_ = _args[15];
lean_object* v___f_2653_ = _args[16];
lean_object* v_pos_2654_ = _args[17];
lean_object* v_cmdState_2655_ = _args[18];
lean_object* v_val_2656_ = _args[19];
lean_object* v___x_2657_ = _args[20];
lean_object* v_opts_2658_ = _args[21];
lean_object* v___x_2659_ = _args[22];
lean_object* v_snd_2660_ = _args[23];
lean_object* v_prom_2661_ = _args[24];
lean_object* v_old_x3f_2662_ = _args[25];
lean_object* v_parseCancelTk_2663_ = _args[26];
lean_object* v_next_x3f_2664_ = _args[27];
lean_object* v___y_2665_ = _args[28];
_start:
{
uint8_t v_val_36734__boxed_2666_; uint8_t v___x_36737__boxed_2667_; lean_object* v_res_2668_; 
v_val_36734__boxed_2666_ = lean_unbox(v_val_2642_);
v___x_36737__boxed_2667_ = lean_unbox(v___x_2646_);
v_res_2668_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2637_, v_val_2638_, v_fst_2639_, v_revCmds_2640_, v_fst_2641_, v_val_36734__boxed_2666_, v_a_2643_, v_snd_2644_, v___x_2645_, v___x_36737__boxed_2667_, v_fst_2647_, v_val_2648_, v_val_2649_, v___x_2650_, v___f_2651_, v___f_2652_, v___f_2653_, v_pos_2654_, v_cmdState_2655_, v_val_2656_, v___x_2657_, v_opts_2658_, v___x_2659_, v_snd_2660_, v_prom_2661_, v_old_x3f_2662_, v_parseCancelTk_2663_, v_next_x3f_2664_);
lean_dec(v_prom_2661_);
lean_dec_ref(v___x_2659_);
lean_dec_ref(v_opts_2658_);
lean_dec(v_val_2649_);
lean_dec_ref(v_a_2643_);
lean_dec(v_val_2638_);
return v_res_2668_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___boxed(lean_object* v_old_x3f_2669_, lean_object* v_parserState_2670_, lean_object* v_cmdState_2671_, lean_object* v_prom_2672_, lean_object* v_sync_2673_, lean_object* v_parseCancelTk_2674_, lean_object* v_revCmds_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_){
_start:
{
uint8_t v_sync_boxed_2678_; lean_object* v_res_2679_; 
v_sync_boxed_2678_ = lean_unbox(v_sync_2673_);
v_res_2679_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v_old_x3f_2669_, v_parserState_2670_, v_cmdState_2671_, v_prom_2672_, v_sync_boxed_2678_, v_parseCancelTk_2674_, v_revCmds_2675_, v_a_2676_);
lean_dec_ref(v_a_2676_);
return v_res_2679_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6(lean_object* v_as_2680_, size_t v_i_2681_, size_t v_stop_2682_, lean_object* v_b_2683_, lean_object* v___y_2684_){
_start:
{
lean_object* v___x_2686_; 
v___x_2686_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_as_2680_, v_i_2681_, v_stop_2682_, v_b_2683_);
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___boxed(lean_object* v_as_2687_, lean_object* v_i_2688_, lean_object* v_stop_2689_, lean_object* v_b_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_){
_start:
{
size_t v_i_boxed_2693_; size_t v_stop_boxed_2694_; lean_object* v_res_2695_; 
v_i_boxed_2693_ = lean_unbox_usize(v_i_2688_);
lean_dec(v_i_2688_);
v_stop_boxed_2694_ = lean_unbox_usize(v_stop_2689_);
lean_dec(v_stop_2689_);
v_res_2695_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6(v_as_2687_, v_i_boxed_2693_, v_stop_boxed_2694_, v_b_2690_, v___y_2691_);
lean_dec_ref(v___y_2691_);
lean_dec_ref(v_as_2687_);
return v_res_2695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(lean_object* v_opts_2696_, lean_object* v_opt_2697_){
_start:
{
lean_object* v_name_2698_; lean_object* v_map_2699_; lean_object* v___x_2700_; 
v_name_2698_ = lean_ctor_get(v_opt_2697_, 0);
v_map_2699_ = lean_ctor_get(v_opts_2696_, 0);
v___x_2700_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2699_, v_name_2698_);
if (!lean_is_scalar(v___x_2700_))
{
lean_object* v_val_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2711_; 
v_val_2702_ = lean_ctor_get(v___x_2700_, 0);
v_isSharedCheck_2711_ = !lean_is_exclusive(v___x_2700_);
if (v_isSharedCheck_2711_ == 0)
{
v___x_2704_ = v___x_2700_;
v_isShared_2705_ = v_isSharedCheck_2711_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_val_2702_);
lean_dec(v___x_2700_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2711_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
if (lean_obj_tag(v_val_2702_) == 0)
{
lean_object* v_v_2706_; lean_object* v___x_2708_; 
v_v_2706_ = lean_ctor_get(v_val_2702_, 0);
lean_inc_ref(v_v_2706_);
lean_dec_ref_known(v_val_2702_, 1);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 0, v_v_2706_);
v___x_2708_ = v___x_2704_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v_v_2706_);
v___x_2708_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
return v___x_2708_;
}
}
else
{
lean_object* v___x_2710_; 
lean_del_object(v___x_2704_);
lean_dec(v_val_2702_);
v___x_2710_ = lean_box(0);
return v___x_2710_;
}
}
}
else
{
lean_object* v___x_2701_; 
v___x_2701_ = lean_box(0);
return v___x_2701_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0___boxed(lean_object* v_opts_2712_, lean_object* v_opt_2713_){
_start:
{
lean_object* v_res_2714_; 
v_res_2714_ = l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(v_opts_2712_, v_opt_2713_);
lean_dec_ref(v_opt_2713_);
lean_dec_ref(v_opts_2712_);
return v_res_2714_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__0(lean_object* v___x_2715_, lean_object* v_x_2716_){
_start:
{
lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2717_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2715_);
v___x_2718_ = lean_box(0);
v___x_2719_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2719_, 0, v_x_2716_);
lean_ctor_set(v___x_2719_, 1, v___x_2717_);
lean_ctor_set(v___x_2719_, 2, v___x_2718_);
return v___x_2719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(lean_object* v_setupImports_2729_, lean_object* v_stx_2730_, lean_object* v_origStx_2731_, lean_object* v_toProcessingContext_2732_, lean_object* v_fileMap_2733_, lean_object* v_parserState_2734_, lean_object* v_a_2735_, lean_object* v___x_2736_, lean_object* v___x_2737_, lean_object* v___x_2738_, lean_object* v___x_2739_, lean_object* v___y_2740_){
_start:
{
lean_object* v_toProcessingContext_2742_; lean_object* v___x_2743_; 
v_toProcessingContext_2742_ = lean_ctor_get(v___y_2740_, 0);
lean_inc_ref(v_toProcessingContext_2742_);
lean_inc(v_stx_2730_);
v___x_2743_ = lean_apply_3(v_setupImports_2729_, v_stx_2730_, v_toProcessingContext_2742_, lean_box(0));
if (lean_ptr_tag(v___x_2743_) == 0)
{
lean_object* v_a_2744_; lean_object* v___x_2746_; uint8_t v_isShared_2747_; uint8_t v_isSharedCheck_2918_; 
v_a_2744_ = lean_ctor_get(v___x_2743_, 0);
v_isSharedCheck_2918_ = !lean_is_exclusive(v___x_2743_);
if (v_isSharedCheck_2918_ == 0)
{
v___x_2746_ = v___x_2743_;
v_isShared_2747_ = v_isSharedCheck_2918_;
goto v_resetjp_2745_;
}
else
{
lean_inc(v_a_2744_);
lean_dec(v___x_2743_);
v___x_2746_ = lean_box(0);
v_isShared_2747_ = v_isSharedCheck_2918_;
goto v_resetjp_2745_;
}
v_resetjp_2745_:
{
if (lean_obj_tag(v_a_2744_) == 0)
{
lean_object* v_a_2748_; uint8_t v_tag_2749_; 
lean_del_object(v___x_2746_);
lean_dec_ref(v___x_2739_);
lean_dec(v___x_2737_);
lean_dec(v___x_2736_);
lean_dec_ref(v_parserState_2734_);
lean_dec_ref(v_fileMap_2733_);
lean_dec_ref(v_toProcessingContext_2732_);
lean_dec(v_origStx_2731_);
lean_dec(v_stx_2730_);
v_a_2748_ = lean_ctor_get(v_a_2744_, 0);
lean_inc(v_a_2748_);
lean_dec_ref_known(v_a_2744_, 1);
v_tag_2749_ = 0;
struct lean_results_1 _res = {v_a_2748_, v_tag_2749_};
return _res;
}
else
{
lean_object* v_a_2750_; lean_object* v___x_2752_; uint8_t v_isShared_2753_; uint8_t v_isSharedCheck_2917_; 
v_a_2750_ = lean_ctor_get(v_a_2744_, 0);
v_isSharedCheck_2917_ = !lean_is_exclusive(v_a_2744_);
if (v_isSharedCheck_2917_ == 0)
{
v___x_2752_ = v_a_2744_;
v_isShared_2753_ = v_isSharedCheck_2917_;
goto v_resetjp_2751_;
}
else
{
lean_inc(v_a_2750_);
lean_dec(v_a_2744_);
v___x_2752_ = lean_box(0);
v_isShared_2753_ = v_isSharedCheck_2917_;
goto v_resetjp_2751_;
}
v_resetjp_2751_:
{
lean_object* v___x_2754_; lean_object* v_mainModuleName_2755_; lean_object* v_package_x3f_2756_; uint8_t v_isModule_2757_; lean_object* v_imports_2758_; lean_object* v_opts_2759_; uint32_t v_trustLevel_2760_; lean_object* v_importArts_2761_; lean_object* v_plugins_2762_; double v___x_2763_; double v___x_2764_; double v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; uint8_t v___x_2768_; lean_object* v___x_2770_; 
v___x_2754_ = lean_io_mono_nanos_now();
v_mainModuleName_2755_ = lean_ctor_get(v_a_2750_, 0);
lean_inc(v_mainModuleName_2755_);
v_package_x3f_2756_ = lean_ctor_get(v_a_2750_, 1);
lean_inc(v_package_x3f_2756_);
v_isModule_2757_ = lean_ctor_get_uint8(v_a_2750_, sizeof(void*)*6 + 4);
v_imports_2758_ = lean_ctor_get(v_a_2750_, 2);
lean_inc_ref(v_imports_2758_);
v_opts_2759_ = lean_ctor_get(v_a_2750_, 3);
lean_inc_ref(v_opts_2759_);
v_trustLevel_2760_ = lean_ctor_get_uint32(v_a_2750_, sizeof(void*)*6);
v_importArts_2761_ = lean_ctor_get(v_a_2750_, 4);
lean_inc(v_importArts_2761_);
v_plugins_2762_ = lean_ctor_get(v_a_2750_, 5);
lean_inc_ref(v_plugins_2762_);
lean_dec(v_a_2750_);
v___x_2763_ = lean_float_of_nat(v___x_2754_);
lean_dec(v___x_2754_);
v___x_2764_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2765_ = lean_float_div(v___x_2763_, v___x_2764_);
v___x_2766_ = l_Lean_Elab_HeaderSyntax_startPos(v_stx_2730_);
v___x_2767_ = l_Lean_MessageLog_empty;
v___x_2768_ = 1;
lean_inc(v_stx_2730_);
if (v_isShared_2753_ == 0)
{
lean_ctor_set(v___x_2752_, 0, v_stx_2730_);
v___x_2770_ = v___x_2752_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2916_; 
v_reuseFailAlloc_2916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2916_, 0, v_stx_2730_);
v___x_2770_ = v_reuseFailAlloc_2916_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
lean_object* v___x_2772_; 
if (v_isShared_2747_ == 0)
{
lean_ctor_set_tag(v___x_2746_, 1);
lean_ctor_set(v___x_2746_, 0, v_origStx_2731_);
v___x_2772_ = v___x_2746_;
goto v_reusejp_2771_;
}
else
{
lean_object* v_reuseFailAlloc_2915_; 
v_reuseFailAlloc_2915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2915_, 0, v_origStx_2731_);
v___x_2772_ = v_reuseFailAlloc_2915_;
goto v_reusejp_2771_;
}
v_reusejp_2771_:
{
lean_object* v___y_2773_; uint8_t v___y_2774_; 
lean_inc_ref(v___x_2770_);
lean_inc_ref(v_opts_2759_);
{
struct lean_results_1 _res = l_Lean_Elab_processHeaderCore(v___x_2766_, v_imports_2758_, v_isModule_2757_, v_opts_2759_, v___x_2767_, v_toProcessingContext_2732_, v_trustLevel_2760_, v_plugins_2762_, v___x_2768_, v_mainModuleName_2755_, v_package_x3f_2756_, v_importArts_2761_, v___x_2770_, v___x_2772_);
v___y_2773_ = _res.v0;
v___y_2774_ = _res.v1;
}
if (v___y_2774_ == 0)
{
lean_object* v_fst_2775_; lean_object* v_snd_2776_; lean_object* v___x_2778_; uint8_t v_isShared_2779_; uint8_t v_isSharedCheck_2913_; 
v_fst_2775_ = lean_ctor_get(v___y_2773_, 0);
v_snd_2776_ = lean_ctor_get(v___y_2773_, 1);
v_isSharedCheck_2913_ = !lean_is_exclusive(v___y_2773_);
if (v_isSharedCheck_2913_ == 0)
{
v___x_2778_ = v___y_2773_;
v_isShared_2779_ = v_isSharedCheck_2913_;
goto v_resetjp_2777_;
}
else
{
lean_inc(v_snd_2776_);
lean_inc(v_fst_2775_);
lean_dec(v___y_2773_);
v___x_2778_ = lean_box(0);
v_isShared_2779_ = v_isSharedCheck_2913_;
goto v_resetjp_2777_;
}
v_resetjp_2777_:
{
lean_object* v___x_2780_; double v___x_2781_; double v___x_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; lean_object* v___y_2786_; lean_object* v___y_2787_; lean_object* v___y_2788_; lean_object* v___y_2789_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v_traceState_2798_; 
v___x_2780_ = lean_io_mono_nanos_now();
v___x_2781_ = lean_float_of_nat(v___x_2780_);
lean_dec(v___x_2780_);
v___x_2782_ = lean_float_div(v___x_2781_, v___x_2764_);
lean_inc(v_snd_2776_);
v___x_2783_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_2776_);
v___x_2784_ = l_Lean_MessageLog_hasErrors(v_snd_2776_);
if (v___x_2784_ == 0)
{
lean_object* v___x_2884_; lean_object* v___x_2885_; 
lean_dec_ref(v___x_2739_);
v___x_2884_ = l_Lean_trace_profiler_output;
v___x_2885_ = l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(v_opts_2759_, v___x_2884_);
if (!lean_is_scalar(v___x_2885_))
{
lean_dec_ref_known(v___x_2885_, 1);
goto v___jp_2868_;
}
else
{
lean_object* v___x_2886_; uint8_t v___x_2887_; 
v___x_2886_ = l_Lean_trace_profiler_serve;
v___x_2887_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2759_, v___x_2886_);
if (v___x_2887_ == 0)
{
lean_object* v___x_2888_; 
v___x_2888_ = l_Lean_instInhabitedTraceState_default;
v_traceState_2798_ = v___x_2888_;
goto v___jp_2797_;
}
else
{
goto v___jp_2868_;
}
}
}
else
{
lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; uint64_t v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; size_t v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; uint8_t v_tag_2912_; 
lean_del_object(v___x_2778_);
lean_dec(v_snd_2776_);
lean_dec(v_fst_2775_);
lean_dec_ref(v___x_2770_);
lean_dec_ref(v_opts_2759_);
lean_dec(v___x_2737_);
lean_dec_ref(v_parserState_2734_);
lean_dec_ref(v_fileMap_2733_);
lean_dec(v_stx_2730_);
v___x_2889_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2890_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2891_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_2736_, 2);
v___x_2892_ = l_Lean_Name_num___override(v___x_2891_, v___x_2736_);
v___x_2893_ = l_Lean_Name_str___override(v___x_2892_, v___x_2889_);
v___x_2894_ = l_Lean_Name_str___override(v___x_2893_, v___x_2890_);
v___x_2895_ = l_Lean_Name_str___override(v___x_2894_, v___x_2889_);
v___x_2896_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2897_ = l_Lean_Name_str___override(v___x_2895_, v___x_2896_);
v___x_2898_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0));
v___x_2899_ = l_Lean_Name_str___override(v___x_2897_, v___x_2898_);
v___x_2900_ = l_Lean_Name_toString(v___x_2899_, v___x_2768_);
v___x_2901_ = lean_box(0);
v___x_2902_ = 0ULL;
v___x_2903_ = lean_unsigned_to_nat(32u);
v___x_2904_ = lean_mk_empty_array_with_capacity(v___x_2903_);
v___x_2905_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_2906_ = ((size_t)5ULL);
v___x_2907_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2907_, 0, v___x_2905_);
lean_ctor_set(v___x_2907_, 1, v___x_2904_);
lean_ctor_set(v___x_2907_, 2, v___x_2736_);
lean_ctor_set(v___x_2907_, 3, v___x_2736_);
lean_ctor_set_usize(v___x_2907_, 4, v___x_2906_);
v___x_2908_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2908_, 0, v___x_2907_);
lean_ctor_set_uint64(v___x_2908_, sizeof(void*)*1, v___x_2902_);
v___x_2909_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2909_, 0, v___x_2900_);
lean_ctor_set(v___x_2909_, 1, v___x_2783_);
lean_ctor_set(v___x_2909_, 2, v___x_2901_);
lean_ctor_set(v___x_2909_, 3, v___x_2908_);
lean_ctor_set_uint8(v___x_2909_, sizeof(void*)*4, v___x_2784_);
v___x_2910_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2739_);
v___x_2911_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2911_, 0, v___x_2909_);
lean_ctor_set(v___x_2911_, 1, v___x_2910_);
lean_ctor_set(v___x_2911_, 2, v___x_2901_);
v_tag_2912_ = 0;
struct lean_results_1 _res = {v___x_2911_, v_tag_2912_};
return _res;
}
v___jp_2785_:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; uint8_t v_tag_2796_; 
v___x_2792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2792_, 0, v___y_2791_);
v___x_2793_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2793_, 0, v___y_2786_);
lean_ctor_set(v___x_2793_, 1, v___x_2783_);
lean_ctor_set(v___x_2793_, 2, v___x_2792_);
lean_ctor_set(v___x_2793_, 3, v___y_2790_);
lean_ctor_set_uint8(v___x_2793_, sizeof(void*)*4, v___x_2784_);
v___x_2794_ = l_Lean_Language_SnapshotTask_finished___redArg(v___y_2788_, v___x_2793_);
v___x_2795_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2795_, 0, v___y_2787_);
lean_ctor_set(v___x_2795_, 1, v___x_2794_);
lean_ctor_set(v___x_2795_, 2, v___y_2789_);
v_tag_2796_ = 0;
struct lean_results_1 _res = {v___x_2795_, v_tag_2796_};
return _res;
}
v___jp_2797_:
{
lean_object* v___y_2799_; uint8_t v___y_2800_; 
{
struct lean_results_1 _res = l_Lean_Language_Lean_reparseOptions(v_opts_2759_);
v___y_2799_ = _res.v0;
v___y_2800_ = _res.v1;
}
if (v___y_2800_ == 0)
{
lean_object* v___x_2801_; lean_object* v_env_2802_; lean_object* v_messages_2803_; lean_object* v_scopes_2804_; lean_object* v_usedQuotCtxts_2805_; lean_object* v_nextMacroScope_2806_; lean_object* v_maxRecDepth_2807_; lean_object* v_ngen_2808_; lean_object* v_auxDeclNGen_2809_; lean_object* v_snapshotTasks_2810_; lean_object* v_prevLinterStates_2811_; lean_object* v_codeQualityEntryTasks_2812_; lean_object* v___x_2814_; uint8_t v_isShared_2815_; uint8_t v_isSharedCheck_2864_; 
lean_inc(v_fst_2775_);
v___x_2801_ = l_Lean_Elab_Command_mkState(v_fst_2775_, v_snd_2776_, v___y_2799_);
v_env_2802_ = lean_ctor_get(v___x_2801_, 0);
v_messages_2803_ = lean_ctor_get(v___x_2801_, 1);
v_scopes_2804_ = lean_ctor_get(v___x_2801_, 2);
v_usedQuotCtxts_2805_ = lean_ctor_get(v___x_2801_, 3);
v_nextMacroScope_2806_ = lean_ctor_get(v___x_2801_, 4);
v_maxRecDepth_2807_ = lean_ctor_get(v___x_2801_, 5);
v_ngen_2808_ = lean_ctor_get(v___x_2801_, 6);
v_auxDeclNGen_2809_ = lean_ctor_get(v___x_2801_, 7);
v_snapshotTasks_2810_ = lean_ctor_get(v___x_2801_, 10);
v_prevLinterStates_2811_ = lean_ctor_get(v___x_2801_, 11);
v_codeQualityEntryTasks_2812_ = lean_ctor_get(v___x_2801_, 12);
v_isSharedCheck_2864_ = !lean_is_exclusive(v___x_2801_);
if (v_isSharedCheck_2864_ == 0)
{
lean_object* v_unused_2865_; lean_object* v_unused_2866_; 
v_unused_2865_ = lean_ctor_get(v___x_2801_, 9);
lean_dec(v_unused_2865_);
v_unused_2866_ = lean_ctor_get(v___x_2801_, 8);
lean_dec(v_unused_2866_);
v___x_2814_ = v___x_2801_;
v_isShared_2815_ = v_isSharedCheck_2864_;
goto v_resetjp_2813_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2812_);
lean_inc(v_prevLinterStates_2811_);
lean_inc(v_snapshotTasks_2810_);
lean_inc(v_auxDeclNGen_2809_);
lean_inc(v_ngen_2808_);
lean_inc(v_maxRecDepth_2807_);
lean_inc(v_nextMacroScope_2806_);
lean_inc(v_usedQuotCtxts_2805_);
lean_inc(v_scopes_2804_);
lean_inc(v_messages_2803_);
lean_inc(v_env_2802_);
lean_dec(v___x_2801_);
v___x_2814_ = lean_box(0);
v_isShared_2815_ = v_isSharedCheck_2864_;
goto v_resetjp_2813_;
}
v_resetjp_2813_:
{
lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2824_; 
v___x_2816_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2817_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(v_fst_2775_, v_fileMap_2733_, v_stx_2730_);
v___x_2818_ = lean_unsigned_to_nat(1u);
v___x_2819_ = lean_mk_empty_array_with_capacity(v___x_2818_);
v___x_2820_ = lean_array_push(v___x_2819_, v___x_2817_);
v___x_2821_ = l_Lean_Array_toPArray_x27___redArg(v___x_2820_);
lean_dec_ref(v___x_2820_);
lean_inc_ref(v___x_2821_);
v___x_2822_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2822_, 0, v___x_2816_);
lean_ctor_set(v___x_2822_, 1, v___x_2816_);
lean_ctor_set(v___x_2822_, 2, v___x_2821_);
lean_ctor_set_uint8(v___x_2822_, sizeof(void*)*3, v___x_2768_);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 9, v_traceState_2798_);
lean_ctor_set(v___x_2814_, 8, v___x_2822_);
v___x_2824_ = v___x_2814_;
goto v_reusejp_2823_;
}
else
{
lean_object* v_reuseFailAlloc_2863_; 
v_reuseFailAlloc_2863_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2863_, 0, v_env_2802_);
lean_ctor_set(v_reuseFailAlloc_2863_, 1, v_messages_2803_);
lean_ctor_set(v_reuseFailAlloc_2863_, 2, v_scopes_2804_);
lean_ctor_set(v_reuseFailAlloc_2863_, 3, v_usedQuotCtxts_2805_);
lean_ctor_set(v_reuseFailAlloc_2863_, 4, v_nextMacroScope_2806_);
lean_ctor_set(v_reuseFailAlloc_2863_, 5, v_maxRecDepth_2807_);
lean_ctor_set(v_reuseFailAlloc_2863_, 6, v_ngen_2808_);
lean_ctor_set(v_reuseFailAlloc_2863_, 7, v_auxDeclNGen_2809_);
lean_ctor_set(v_reuseFailAlloc_2863_, 8, v___x_2822_);
lean_ctor_set(v_reuseFailAlloc_2863_, 9, v_traceState_2798_);
lean_ctor_set(v_reuseFailAlloc_2863_, 10, v_snapshotTasks_2810_);
lean_ctor_set(v_reuseFailAlloc_2863_, 11, v_prevLinterStates_2811_);
lean_ctor_set(v_reuseFailAlloc_2863_, 12, v_codeQualityEntryTasks_2812_);
v___x_2824_ = v_reuseFailAlloc_2863_;
goto v_reusejp_2823_;
}
v_reusejp_2823_:
{
lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; size_t v___x_2837_; lean_object* v___x_2838_; lean_object* v_size_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; uint64_t v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2856_; 
v___x_2825_ = lean_io_promise_new();
v___x_2826_ = l_IO_CancelToken_new();
v___x_2827_ = lean_box(0);
v___x_2828_ = lean_box(0);
lean_inc_ref(v___x_2826_);
lean_inc(v___x_2825_);
lean_inc_ref(v___x_2824_);
v___x_2829_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2827_, v_parserState_2734_, v___x_2824_, v___x_2825_, v___x_2768_, v___x_2826_, v___x_2828_, v_a_2735_);
v___x_2830_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2831_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2832_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_2736_, 3);
v___x_2833_ = l_Lean_Name_num___override(v___x_2832_, v___x_2736_);
v___x_2834_ = lean_unsigned_to_nat(32u);
v___x_2835_ = lean_mk_empty_array_with_capacity(v___x_2834_);
v___x_2836_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_2837_ = ((size_t)5ULL);
v___x_2838_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2838_, 0, v___x_2836_);
lean_ctor_set(v___x_2838_, 1, v___x_2835_);
lean_ctor_set(v___x_2838_, 2, v___x_2736_);
lean_ctor_set(v___x_2838_, 3, v___x_2736_);
lean_ctor_set_usize(v___x_2838_, 4, v___x_2837_);
v_size_2839_ = lean_ctor_get(v___x_2821_, 2);
v___x_2840_ = l_Lean_Name_str___override(v___x_2833_, v___x_2830_);
v___x_2841_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2737_);
v___x_2842_ = l_Lean_Name_str___override(v___x_2840_, v___x_2831_);
v___x_2843_ = l_Lean_Name_str___override(v___x_2842_, v___x_2830_);
v___x_2844_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2845_ = l_Lean_Name_str___override(v___x_2843_, v___x_2844_);
v___x_2846_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0));
v___x_2847_ = l_Lean_Name_str___override(v___x_2845_, v___x_2846_);
v___x_2848_ = l_Lean_Name_toString(v___x_2847_, v___x_2768_);
v___x_2849_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2850_ = 0ULL;
v___x_2851_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2851_, 0, v___x_2838_);
lean_ctor_set_uint64(v___x_2851_, sizeof(void*)*1, v___x_2850_);
v___x_2852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2852_, 0, v___x_2826_);
v___x_2853_ = l_IO_Promise_result_x21___redArg(v___x_2825_);
lean_dec(v___x_2825_);
v___x_2854_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2854_, 0, v___x_2737_);
lean_ctor_set(v___x_2854_, 1, v___x_2841_);
lean_ctor_set(v___x_2854_, 2, v___x_2852_);
lean_ctor_set(v___x_2854_, 3, v___x_2853_);
if (v_isShared_2779_ == 0)
{
lean_ctor_set(v___x_2778_, 1, v___x_2854_);
lean_ctor_set(v___x_2778_, 0, v___x_2824_);
v___x_2856_ = v___x_2778_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v___x_2824_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v___x_2854_);
v___x_2856_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; uint8_t v___x_2859_; 
v___x_2857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2857_, 0, v___x_2856_);
lean_inc_ref(v___x_2851_);
lean_inc_ref(v___x_2848_);
v___x_2858_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2858_, 0, v___x_2848_);
lean_ctor_set(v___x_2858_, 1, v___x_2849_);
lean_ctor_set(v___x_2858_, 2, v___x_2827_);
lean_ctor_set(v___x_2858_, 3, v___x_2851_);
lean_ctor_set_uint8(v___x_2858_, sizeof(void*)*4, v___x_2784_);
v___x_2859_ = lean_nat_dec_lt(v___x_2736_, v_size_2839_);
if (v___x_2859_ == 0)
{
lean_object* v___x_2860_; 
lean_dec_ref(v___x_2821_);
lean_dec(v___x_2736_);
v___x_2860_ = l_outOfBounds___redArg(v___x_2738_);
v___y_2786_ = v___x_2848_;
v___y_2787_ = v___x_2858_;
v___y_2788_ = v___x_2770_;
v___y_2789_ = v___x_2857_;
v___y_2790_ = v___x_2851_;
v___y_2791_ = v___x_2860_;
goto v___jp_2785_;
}
else
{
lean_object* v___x_2861_; 
v___x_2861_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2738_, v___x_2821_, v___x_2736_);
lean_dec(v___x_2736_);
lean_dec_ref(v___x_2821_);
v___y_2786_ = v___x_2848_;
v___y_2787_ = v___x_2858_;
v___y_2788_ = v___x_2770_;
v___y_2789_ = v___x_2857_;
v___y_2790_ = v___x_2851_;
v___y_2791_ = v___x_2861_;
goto v___jp_2785_;
}
}
}
}
}
else
{
uint8_t v_tag_2867_; 
lean_dec_ref(v_traceState_2798_);
lean_dec_ref(v___x_2783_);
lean_del_object(v___x_2778_);
lean_dec(v_snd_2776_);
lean_dec(v_fst_2775_);
lean_dec_ref(v___x_2770_);
lean_dec(v___x_2737_);
lean_dec(v___x_2736_);
lean_dec_ref(v_parserState_2734_);
lean_dec_ref(v_fileMap_2733_);
lean_dec(v_stx_2730_);
v_tag_2867_ = 1;
struct lean_results_1 _res = {v___y_2799_, v_tag_2867_};
return _res;
}
}
v___jp_2868_:
{
uint64_t v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; 
v___x_2869_ = 0ULL;
v___x_2870_ = lean_box(0);
v___x_2871_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2));
v___x_2872_ = lean_box(0);
v___x_2873_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2874_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2874_, 0, v___x_2871_);
lean_ctor_set(v___x_2874_, 1, v___x_2872_);
lean_ctor_set(v___x_2874_, 2, v___x_2873_);
lean_ctor_set_float(v___x_2874_, sizeof(void*)*3, v___x_2765_);
lean_ctor_set_float(v___x_2874_, sizeof(void*)*3 + 8, v___x_2782_);
lean_ctor_set_uint8(v___x_2874_, sizeof(void*)*3 + 16, v___x_2768_);
v___x_2875_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5));
v___x_2876_ = lean_mk_empty_array_with_capacity(v___x_2736_);
v___x_2877_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2877_, 0, v___x_2874_);
lean_ctor_set(v___x_2877_, 1, v___x_2875_);
lean_ctor_set(v___x_2877_, 2, v___x_2876_);
v___x_2878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2878_, 0, v___x_2870_);
lean_ctor_set(v___x_2878_, 1, v___x_2877_);
v___x_2879_ = lean_unsigned_to_nat(1u);
v___x_2880_ = lean_mk_empty_array_with_capacity(v___x_2879_);
v___x_2881_ = lean_array_push(v___x_2880_, v___x_2878_);
v___x_2882_ = l_Lean_Array_toPArray_x27___redArg(v___x_2881_);
lean_dec_ref(v___x_2881_);
v___x_2883_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2883_, 0, v___x_2882_);
lean_ctor_set_uint64(v___x_2883_, sizeof(void*)*1, v___x_2869_);
v_traceState_2798_ = v___x_2883_;
goto v___jp_2797_;
}
}
}
else
{
uint8_t v_tag_2914_; 
lean_dec_ref(v___x_2770_);
lean_dec_ref(v_opts_2759_);
lean_dec_ref(v___x_2739_);
lean_dec(v___x_2737_);
lean_dec(v___x_2736_);
lean_dec_ref(v_parserState_2734_);
lean_dec_ref(v_fileMap_2733_);
lean_dec(v_stx_2730_);
v_tag_2914_ = 1;
struct lean_results_1 _res = {v___y_2773_, v_tag_2914_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2919_; uint8_t v_tag_2920_; 
lean_dec_ref(v___x_2739_);
lean_dec(v___x_2737_);
lean_dec(v___x_2736_);
lean_dec_ref(v_parserState_2734_);
lean_dec_ref(v_fileMap_2733_);
lean_dec_ref(v_toProcessingContext_2732_);
lean_dec(v_origStx_2731_);
lean_dec(v_stx_2730_);
v_a_2919_ = lean_ctor_get(v___x_2743_, 0);
lean_inc(v_a_2919_);
lean_dec_ref_known(v___x_2743_, 1);
v_tag_2920_ = 1;
struct lean_results_1 _res = {v_a_2919_, v_tag_2920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___boxed(lean_object* v_setupImports_2921_, lean_object* v_stx_2922_, lean_object* v_origStx_2923_, lean_object* v_toProcessingContext_2924_, lean_object* v_fileMap_2925_, lean_object* v_parserState_2926_, lean_object* v_a_2927_, lean_object* v___x_2928_, lean_object* v___x_2929_, lean_object* v___x_2930_, lean_object* v___x_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_){
_start:
{
lean_object* v_res_2934_; 
{
struct lean_results_1 _res = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(v_setupImports_2921_, v_stx_2922_, v_origStx_2923_, v_toProcessingContext_2924_, v_fileMap_2925_, v_parserState_2926_, v_a_2927_, v___x_2928_, v___x_2929_, v___x_2930_, v___x_2931_, v___y_2932_);
v_res_2934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2934_, 0, _res.v0);
}
lean_dec_ref(v___y_2932_);
lean_dec_ref(v___x_2930_);
lean_dec_ref(v_a_2927_);
return v_res_2934_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0(void){
_start:
{
lean_object* v___x_2935_; lean_object* v___f_2936_; 
v___x_2935_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___f_2936_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__0), 2, 1);
lean_closure_set(v___f_2936_, 0, v___x_2935_);
return v___f_2936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(lean_object* v_setupImports_2937_, lean_object* v_stx_2938_, lean_object* v_origStx_2939_, lean_object* v_parserState_2940_, lean_object* v_a_2941_){
_start:
{
lean_object* v_toProcessingContext_2943_; lean_object* v_fileMap_2944_; lean_object* v_endPos_2945_; lean_object* v___x_2946_; lean_object* v___f_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___f_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; 
v_toProcessingContext_2943_ = lean_ctor_get(v_a_2941_, 0);
v_fileMap_2944_ = lean_ctor_get(v_toProcessingContext_2943_, 2);
v_endPos_2945_ = lean_ctor_get(v_toProcessingContext_2943_, 3);
v___x_2946_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___f_2947_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0);
v___x_2948_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_2949_ = lean_box(0);
v___x_2950_ = lean_unsigned_to_nat(0u);
lean_inc_ref_n(v_a_2941_, 2);
lean_inc_ref(v_fileMap_2944_);
lean_inc_ref(v_toProcessingContext_2943_);
v___f_2951_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___boxed), 13, 11);
lean_closure_set(v___f_2951_, 0, v_setupImports_2937_);
lean_closure_set(v___f_2951_, 1, v_stx_2938_);
lean_closure_set(v___f_2951_, 2, v_origStx_2939_);
lean_closure_set(v___f_2951_, 3, v_toProcessingContext_2943_);
lean_closure_set(v___f_2951_, 4, v_fileMap_2944_);
lean_closure_set(v___f_2951_, 5, v_parserState_2940_);
lean_closure_set(v___f_2951_, 6, v_a_2941_);
lean_closure_set(v___f_2951_, 7, v___x_2950_);
lean_closure_set(v___f_2951_, 8, v___x_2949_);
lean_closure_set(v___f_2951_, 9, v___x_2948_);
lean_closure_set(v___f_2951_, 10, v___x_2946_);
lean_inc(v_endPos_2945_);
v___x_2952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2952_, 0, v___x_2950_);
lean_ctor_set(v___x_2952_, 1, v_endPos_2945_);
v___x_2953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2953_, 0, v___x_2952_);
v___x_2954_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___boxed), 5, 4);
lean_closure_set(v___x_2954_, 0, lean_box(0));
lean_closure_set(v___x_2954_, 1, v___f_2947_);
lean_closure_set(v___x_2954_, 2, v___f_2951_);
lean_closure_set(v___x_2954_, 3, v_a_2941_);
v___x_2955_ = l_Lean_Language_SnapshotTask_ofIO___redArg(v___x_2949_, v___x_2949_, v___x_2953_, v___x_2954_);
return v___x_2955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___boxed(lean_object* v_setupImports_2956_, lean_object* v_stx_2957_, lean_object* v_origStx_2958_, lean_object* v_parserState_2959_, lean_object* v_a_2960_, lean_object* v_a_2961_){
_start:
{
lean_object* v_res_2962_; 
v_res_2962_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(v_setupImports_2956_, v_stx_2957_, v_origStx_2958_, v_parserState_2959_, v_a_2960_);
lean_dec_ref(v_a_2960_);
return v_res_2962_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0(void){
_start:
{
lean_object* v___x_2963_; lean_object* v___x_2964_; 
v___x_2963_ = lean_box(0);
v___x_2964_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2963_);
return v___x_2964_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3(void){
_start:
{
uint8_t v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; 
v___x_2969_ = 1;
v___x_2970_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__2));
v___x_2971_ = l_Lean_Name_toString(v___x_2970_, v___x_2969_);
return v___x_2971_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4(void){
_start:
{
uint8_t v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; 
v___x_2972_ = 0;
v___x_2973_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_2974_ = lean_box(0);
v___x_2975_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2976_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_2977_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2977_, 0, v___x_2976_);
lean_ctor_set(v___x_2977_, 1, v___x_2975_);
lean_ctor_set(v___x_2977_, 2, v___x_2974_);
lean_ctor_set(v___x_2977_, 3, v___x_2973_);
lean_ctor_set_uint8(v___x_2977_, sizeof(void*)*4, v___x_2972_);
return v___x_2977_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0(lean_object* v_cmdState_2978_, lean_object* v_newStx_2979_, lean_object* v_fileMap_2980_, lean_object* v_newParserState_2981_, lean_object* v_a_2982_, lean_object* v_toSnapshot_2983_, lean_object* v_oldCmd_2984_){
_start:
{
lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v_infoState_2988_; lean_object* v_env_2989_; lean_object* v_messages_2990_; lean_object* v_scopes_2991_; lean_object* v_usedQuotCtxts_2992_; lean_object* v_nextMacroScope_2993_; lean_object* v_maxRecDepth_2994_; lean_object* v_ngen_2995_; lean_object* v_auxDeclNGen_2996_; lean_object* v_traceState_2997_; lean_object* v_snapshotTasks_2998_; lean_object* v_prevLinterStates_2999_; lean_object* v_codeQualityEntryTasks_3000_; lean_object* v___x_3002_; uint8_t v_isShared_3003_; uint8_t v_isSharedCheck_3055_; 
v___x_2986_ = lean_io_promise_new();
v___x_2987_ = l_IO_CancelToken_new();
v_infoState_2988_ = lean_ctor_get(v_cmdState_2978_, 8);
v_env_2989_ = lean_ctor_get(v_cmdState_2978_, 0);
v_messages_2990_ = lean_ctor_get(v_cmdState_2978_, 1);
v_scopes_2991_ = lean_ctor_get(v_cmdState_2978_, 2);
v_usedQuotCtxts_2992_ = lean_ctor_get(v_cmdState_2978_, 3);
v_nextMacroScope_2993_ = lean_ctor_get(v_cmdState_2978_, 4);
v_maxRecDepth_2994_ = lean_ctor_get(v_cmdState_2978_, 5);
v_ngen_2995_ = lean_ctor_get(v_cmdState_2978_, 6);
v_auxDeclNGen_2996_ = lean_ctor_get(v_cmdState_2978_, 7);
v_traceState_2997_ = lean_ctor_get(v_cmdState_2978_, 9);
v_snapshotTasks_2998_ = lean_ctor_get(v_cmdState_2978_, 10);
v_prevLinterStates_2999_ = lean_ctor_get(v_cmdState_2978_, 11);
v_codeQualityEntryTasks_3000_ = lean_ctor_get(v_cmdState_2978_, 12);
v_isSharedCheck_3055_ = !lean_is_exclusive(v_cmdState_2978_);
if (v_isSharedCheck_3055_ == 0)
{
v___x_3002_ = v_cmdState_2978_;
v_isShared_3003_ = v_isSharedCheck_3055_;
goto v_resetjp_3001_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3000_);
lean_inc(v_prevLinterStates_2999_);
lean_inc(v_snapshotTasks_2998_);
lean_inc(v_traceState_2997_);
lean_inc(v_infoState_2988_);
lean_inc(v_auxDeclNGen_2996_);
lean_inc(v_ngen_2995_);
lean_inc(v_maxRecDepth_2994_);
lean_inc(v_nextMacroScope_2993_);
lean_inc(v_usedQuotCtxts_2992_);
lean_inc(v_scopes_2991_);
lean_inc(v_messages_2990_);
lean_inc(v_env_2989_);
lean_dec(v_cmdState_2978_);
v___x_3002_ = lean_box(0);
v_isShared_3003_ = v_isSharedCheck_3055_;
goto v_resetjp_3001_;
}
v_resetjp_3001_:
{
uint8_t v_enabled_3004_; lean_object* v_assignment_3005_; lean_object* v_lazyAssignment_3006_; lean_object* v___x_3008_; uint8_t v_isShared_3009_; uint8_t v_isSharedCheck_3053_; 
v_enabled_3004_ = lean_ctor_get_uint8(v_infoState_2988_, sizeof(void*)*3);
v_assignment_3005_ = lean_ctor_get(v_infoState_2988_, 0);
v_lazyAssignment_3006_ = lean_ctor_get(v_infoState_2988_, 1);
v_isSharedCheck_3053_ = !lean_is_exclusive(v_infoState_2988_);
if (v_isSharedCheck_3053_ == 0)
{
lean_object* v_unused_3054_; 
v_unused_3054_ = lean_ctor_get(v_infoState_2988_, 2);
lean_dec(v_unused_3054_);
v___x_3008_ = v_infoState_2988_;
v_isShared_3009_ = v_isSharedCheck_3053_;
goto v_resetjp_3007_;
}
else
{
lean_inc(v_lazyAssignment_3006_);
lean_inc(v_assignment_3005_);
lean_dec(v_infoState_2988_);
v___x_3008_ = lean_box(0);
v_isShared_3009_ = v_isSharedCheck_3053_;
goto v_resetjp_3007_;
}
v_resetjp_3007_:
{
lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3017_; 
lean_inc(v_newStx_2979_);
v___x_3010_ = l_Lean_Syntax_unsetTrailing(v_newStx_2979_);
lean_inc_ref(v_env_2989_);
v___x_3011_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(v_env_2989_, v_fileMap_2980_, v___x_3010_);
v___x_3012_ = lean_unsigned_to_nat(1u);
v___x_3013_ = lean_mk_empty_array_with_capacity(v___x_3012_);
lean_inc_ref(v___x_3011_);
v___x_3014_ = lean_array_push(v___x_3013_, v___x_3011_);
v___x_3015_ = l_Lean_Array_toPArray_x27___redArg(v___x_3014_);
lean_dec_ref(v___x_3014_);
if (v_isShared_3009_ == 0)
{
lean_ctor_set(v___x_3008_, 2, v___x_3015_);
v___x_3017_ = v___x_3008_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3052_; 
v_reuseFailAlloc_3052_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3052_, 0, v_assignment_3005_);
lean_ctor_set(v_reuseFailAlloc_3052_, 1, v_lazyAssignment_3006_);
lean_ctor_set(v_reuseFailAlloc_3052_, 2, v___x_3015_);
lean_ctor_set_uint8(v_reuseFailAlloc_3052_, sizeof(void*)*3, v_enabled_3004_);
v___x_3017_ = v_reuseFailAlloc_3052_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
lean_object* v___x_3019_; 
if (v_isShared_3003_ == 0)
{
lean_ctor_set(v___x_3002_, 8, v___x_3017_);
v___x_3019_ = v___x_3002_;
goto v_reusejp_3018_;
}
else
{
lean_object* v_reuseFailAlloc_3051_; 
v_reuseFailAlloc_3051_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3051_, 0, v_env_2989_);
lean_ctor_set(v_reuseFailAlloc_3051_, 1, v_messages_2990_);
lean_ctor_set(v_reuseFailAlloc_3051_, 2, v_scopes_2991_);
lean_ctor_set(v_reuseFailAlloc_3051_, 3, v_usedQuotCtxts_2992_);
lean_ctor_set(v_reuseFailAlloc_3051_, 4, v_nextMacroScope_2993_);
lean_ctor_set(v_reuseFailAlloc_3051_, 5, v_maxRecDepth_2994_);
lean_ctor_set(v_reuseFailAlloc_3051_, 6, v_ngen_2995_);
lean_ctor_set(v_reuseFailAlloc_3051_, 7, v_auxDeclNGen_2996_);
lean_ctor_set(v_reuseFailAlloc_3051_, 8, v___x_3017_);
lean_ctor_set(v_reuseFailAlloc_3051_, 9, v_traceState_2997_);
lean_ctor_set(v_reuseFailAlloc_3051_, 10, v_snapshotTasks_2998_);
lean_ctor_set(v_reuseFailAlloc_3051_, 11, v_prevLinterStates_2999_);
lean_ctor_set(v_reuseFailAlloc_3051_, 12, v_codeQualityEntryTasks_3000_);
v___x_3019_ = v_reuseFailAlloc_3051_;
goto v_reusejp_3018_;
}
v_reusejp_3018_:
{
lean_object* v___x_3020_; uint8_t v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v_diagnostics_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3047_; 
v___x_3020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3020_, 0, v_oldCmd_2984_);
v___x_3021_ = 1;
v___x_3022_ = lean_box(0);
lean_inc_ref(v___x_2987_);
lean_inc(v___x_2986_);
lean_inc_ref(v___x_3019_);
v___x_3023_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_3020_, v_newParserState_2981_, v___x_3019_, v___x_2986_, v___x_3021_, v___x_2987_, v___x_3022_, v_a_2982_);
v_diagnostics_3024_ = lean_ctor_get(v_toSnapshot_2983_, 1);
v_isSharedCheck_3047_ = !lean_is_exclusive(v_toSnapshot_2983_);
if (v_isSharedCheck_3047_ == 0)
{
lean_object* v_unused_3048_; lean_object* v_unused_3049_; lean_object* v_unused_3050_; 
v_unused_3048_ = lean_ctor_get(v_toSnapshot_2983_, 3);
lean_dec(v_unused_3048_);
v_unused_3049_ = lean_ctor_get(v_toSnapshot_2983_, 2);
lean_dec(v_unused_3049_);
v_unused_3050_ = lean_ctor_get(v_toSnapshot_2983_, 0);
lean_dec(v_unused_3050_);
v___x_3026_ = v_toSnapshot_2983_;
v_isShared_3027_ = v_isSharedCheck_3047_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_diagnostics_3024_);
lean_dec(v_toSnapshot_2983_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3047_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; uint8_t v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3042_; 
v___x_3028_ = lean_box(0);
v___x_3029_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0);
v___x_3030_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3031_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3032_, 0, v___x_2987_);
v___x_3033_ = l_IO_Promise_result_x21___redArg(v___x_2986_);
lean_dec(v___x_2986_);
v___x_3034_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3034_, 0, v___x_3028_);
lean_ctor_set(v___x_3034_, 1, v___x_3029_);
lean_ctor_set(v___x_3034_, 2, v___x_3032_);
lean_ctor_set(v___x_3034_, 3, v___x_3033_);
v___x_3035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3035_, 0, v___x_3019_);
lean_ctor_set(v___x_3035_, 1, v___x_3034_);
v___x_3036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3036_, 0, v___x_3035_);
v___x_3037_ = 0;
v___x_3038_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4);
v___x_3039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3039_, 0, v_newStx_2979_);
v___x_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3040_, 0, v___x_3011_);
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 3, v___x_3031_);
lean_ctor_set(v___x_3026_, 2, v___x_3040_);
lean_ctor_set(v___x_3026_, 0, v___x_3030_);
v___x_3042_ = v___x_3026_;
goto v_reusejp_3041_;
}
else
{
lean_object* v_reuseFailAlloc_3046_; 
v_reuseFailAlloc_3046_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3046_, 0, v___x_3030_);
lean_ctor_set(v_reuseFailAlloc_3046_, 1, v_diagnostics_3024_);
lean_ctor_set(v_reuseFailAlloc_3046_, 2, v___x_3040_);
lean_ctor_set(v_reuseFailAlloc_3046_, 3, v___x_3031_);
v___x_3042_ = v_reuseFailAlloc_3046_;
goto v_reusejp_3041_;
}
v_reusejp_3041_:
{
lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; 
lean_ctor_set_uint8(v___x_3042_, sizeof(void*)*4, v___x_3037_);
v___x_3043_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3039_, v___x_3042_);
v___x_3044_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3044_, 0, v___x_3038_);
lean_ctor_set(v___x_3044_, 1, v___x_3043_);
lean_ctor_set(v___x_3044_, 2, v___x_3036_);
v___x_3045_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3028_, v___x_3044_);
return v___x_3045_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___boxed(lean_object* v_cmdState_3056_, lean_object* v_newStx_3057_, lean_object* v_fileMap_3058_, lean_object* v_newParserState_3059_, lean_object* v_a_3060_, lean_object* v_toSnapshot_3061_, lean_object* v_oldCmd_3062_, lean_object* v___y_3063_){
_start:
{
lean_object* v_res_3064_; 
v_res_3064_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0(v_cmdState_3056_, v_newStx_3057_, v_fileMap_3058_, v_newParserState_3059_, v_a_3060_, v_toSnapshot_3061_, v_oldCmd_3062_);
lean_dec_ref(v_a_3060_);
return v_res_3064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1(lean_object* v_newStx_3065_, lean_object* v_fileMap_3066_, lean_object* v_newParserState_3067_, lean_object* v_a_3068_, lean_object* v___x_3069_, lean_object* v_oldProcessed_3070_){
_start:
{
lean_object* v_result_x3f_3072_; 
v_result_x3f_3072_ = lean_ctor_get(v_oldProcessed_3070_, 2);
if (lean_obj_tag(v_result_x3f_3072_) == 1)
{
lean_object* v_val_3073_; lean_object* v_firstCmdSnap_3074_; lean_object* v_toSnapshot_3075_; lean_object* v_cmdState_3076_; lean_object* v_stx_x3f_3077_; lean_object* v___f_3078_; lean_object* v___x_3079_; uint8_t v___x_3080_; lean_object* v___x_3081_; 
v_val_3073_ = lean_ctor_get(v_result_x3f_3072_, 0);
lean_inc(v_val_3073_);
v_firstCmdSnap_3074_ = lean_ctor_get(v_val_3073_, 1);
lean_inc_ref(v_firstCmdSnap_3074_);
v_toSnapshot_3075_ = lean_ctor_get(v_oldProcessed_3070_, 0);
lean_inc_ref(v_toSnapshot_3075_);
lean_dec_ref(v_oldProcessed_3070_);
v_cmdState_3076_ = lean_ctor_get(v_val_3073_, 0);
lean_inc_ref(v_cmdState_3076_);
lean_dec(v_val_3073_);
v_stx_x3f_3077_ = lean_ctor_get(v_firstCmdSnap_3074_, 0);
lean_inc(v_stx_x3f_3077_);
lean_inc_ref(v_a_3068_);
v___f_3078_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___boxed), 8, 6);
lean_closure_set(v___f_3078_, 0, v_cmdState_3076_);
lean_closure_set(v___f_3078_, 1, v_newStx_3065_);
lean_closure_set(v___f_3078_, 2, v_fileMap_3066_);
lean_closure_set(v___f_3078_, 3, v_newParserState_3067_);
lean_closure_set(v___f_3078_, 4, v_a_3068_);
lean_closure_set(v___f_3078_, 5, v_toSnapshot_3075_);
v___x_3079_ = lean_box(0);
v___x_3080_ = 1;
v___x_3081_ = l_Lean_Language_SnapshotTask_bindIO___redArg(v_firstCmdSnap_3074_, v___f_3078_, v_stx_x3f_3077_, v___x_3069_, v___x_3079_, v___x_3080_);
return v___x_3081_;
}
else
{
lean_object* v___x_3082_; lean_object* v___x_3083_; 
lean_dec(v___x_3069_);
lean_dec_ref(v_newParserState_3067_);
lean_dec_ref(v_fileMap_3066_);
v___x_3082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3082_, 0, v_newStx_3065_);
v___x_3083_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3082_, v_oldProcessed_3070_);
return v___x_3083_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1___boxed(lean_object* v_newStx_3084_, lean_object* v_fileMap_3085_, lean_object* v_newParserState_3086_, lean_object* v_a_3087_, lean_object* v___x_3088_, lean_object* v_oldProcessed_3089_, lean_object* v___y_3090_){
_start:
{
lean_object* v_res_3091_; 
v_res_3091_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1(v_newStx_3084_, v_fileMap_3085_, v_newParserState_3086_, v_a_3087_, v___x_3088_, v_oldProcessed_3089_);
lean_dec_ref(v_a_3087_);
return v_res_3091_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0(void){
_start:
{
uint8_t v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3092_ = 0;
v___x_3093_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3094_ = lean_box(0);
v___x_3095_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3096_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3097_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3097_, 0, v___x_3096_);
lean_ctor_set(v___x_3097_, 1, v___x_3095_);
lean_ctor_set(v___x_3097_, 2, v___x_3094_);
lean_ctor_set(v___x_3097_, 3, v___x_3093_);
lean_ctor_set_uint8(v___x_3097_, sizeof(void*)*4, v___x_3092_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(lean_object* v_toProcessingContext_3098_, lean_object* v_a_3099_, lean_object* v_old_3100_, lean_object* v_newStx_3101_, lean_object* v_newParserState_3102_, lean_object* v___y_3103_){
_start:
{
lean_object* v_result_x3f_3105_; 
v_result_x3f_3105_ = lean_ctor_get(v_old_3100_, 4);
lean_inc(v_result_x3f_3105_);
if (lean_obj_tag(v_result_x3f_3105_) == 1)
{
lean_object* v_val_3106_; lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3161_; 
v_val_3106_ = lean_ctor_get(v_result_x3f_3105_, 0);
v_isSharedCheck_3161_ = !lean_is_exclusive(v_result_x3f_3105_);
if (v_isSharedCheck_3161_ == 0)
{
v___x_3108_ = v_result_x3f_3105_;
v_isShared_3109_ = v_isSharedCheck_3161_;
goto v_resetjp_3107_;
}
else
{
lean_inc(v_val_3106_);
lean_dec(v_result_x3f_3105_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3161_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
lean_object* v_processedSnap_3110_; lean_object* v___x_3112_; uint8_t v_isShared_3113_; uint8_t v_isSharedCheck_3159_; 
v_processedSnap_3110_ = lean_ctor_get(v_val_3106_, 1);
v_isSharedCheck_3159_ = !lean_is_exclusive(v_val_3106_);
if (v_isSharedCheck_3159_ == 0)
{
lean_object* v_unused_3160_; 
v_unused_3160_ = lean_ctor_get(v_val_3106_, 0);
lean_dec(v_unused_3160_);
v___x_3112_ = v_val_3106_;
v_isShared_3113_ = v_isSharedCheck_3159_;
goto v_resetjp_3111_;
}
else
{
lean_inc(v_processedSnap_3110_);
lean_dec(v_val_3106_);
v___x_3112_ = lean_box(0);
v_isShared_3113_ = v_isSharedCheck_3159_;
goto v_resetjp_3111_;
}
v_resetjp_3111_:
{
lean_object* v_toSnapshot_3114_; lean_object* v___x_3116_; uint8_t v_isShared_3117_; uint8_t v_isSharedCheck_3154_; 
v_toSnapshot_3114_ = lean_ctor_get(v_old_3100_, 0);
v_isSharedCheck_3154_ = !lean_is_exclusive(v_old_3100_);
if (v_isSharedCheck_3154_ == 0)
{
lean_object* v_unused_3155_; lean_object* v_unused_3156_; lean_object* v_unused_3157_; lean_object* v_unused_3158_; 
v_unused_3155_ = lean_ctor_get(v_old_3100_, 4);
lean_dec(v_unused_3155_);
v_unused_3156_ = lean_ctor_get(v_old_3100_, 3);
lean_dec(v_unused_3156_);
v_unused_3157_ = lean_ctor_get(v_old_3100_, 2);
lean_dec(v_unused_3157_);
v_unused_3158_ = lean_ctor_get(v_old_3100_, 1);
lean_dec(v_unused_3158_);
v___x_3116_ = v_old_3100_;
v_isShared_3117_ = v_isSharedCheck_3154_;
goto v_resetjp_3115_;
}
else
{
lean_inc(v_toSnapshot_3114_);
lean_dec(v_old_3100_);
v___x_3116_ = lean_box(0);
v_isShared_3117_ = v_isSharedCheck_3154_;
goto v_resetjp_3115_;
}
v_resetjp_3115_:
{
lean_object* v_pos_3118_; lean_object* v_fileMap_3119_; lean_object* v_endPos_3120_; lean_object* v_stx_x3f_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___f_3124_; lean_object* v___x_3125_; uint8_t v___x_3126_; lean_object* v___x_3127_; lean_object* v_diagnostics_3128_; lean_object* v___x_3130_; uint8_t v_isShared_3131_; uint8_t v_isSharedCheck_3150_; 
v_pos_3118_ = lean_ctor_get(v_newParserState_3102_, 0);
v_fileMap_3119_ = lean_ctor_get(v_toProcessingContext_3098_, 2);
v_endPos_3120_ = lean_ctor_get(v_toProcessingContext_3098_, 3);
v_stx_x3f_3121_ = lean_ctor_get(v_processedSnap_3110_, 0);
lean_inc(v_stx_x3f_3121_);
lean_inc(v_endPos_3120_);
lean_inc(v_pos_3118_);
v___x_3122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3122_, 0, v_pos_3118_);
lean_ctor_set(v___x_3122_, 1, v_endPos_3120_);
v___x_3123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3123_, 0, v___x_3122_);
lean_inc_ref(v___x_3123_);
lean_inc_ref(v_a_3099_);
lean_inc_ref(v_newParserState_3102_);
lean_inc_ref(v_fileMap_3119_);
lean_inc(v_newStx_3101_);
v___f_3124_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1___boxed), 7, 5);
lean_closure_set(v___f_3124_, 0, v_newStx_3101_);
lean_closure_set(v___f_3124_, 1, v_fileMap_3119_);
lean_closure_set(v___f_3124_, 2, v_newParserState_3102_);
lean_closure_set(v___f_3124_, 3, v_a_3099_);
lean_closure_set(v___f_3124_, 4, v___x_3123_);
v___x_3125_ = lean_box(0);
v___x_3126_ = 1;
v___x_3127_ = l_Lean_Language_SnapshotTask_bindIO___redArg(v_processedSnap_3110_, v___f_3124_, v_stx_x3f_3121_, v___x_3123_, v___x_3125_, v___x_3126_);
v_diagnostics_3128_ = lean_ctor_get(v_toSnapshot_3114_, 1);
v_isSharedCheck_3150_ = !lean_is_exclusive(v_toSnapshot_3114_);
if (v_isSharedCheck_3150_ == 0)
{
lean_object* v_unused_3151_; lean_object* v_unused_3152_; lean_object* v_unused_3153_; 
v_unused_3151_ = lean_ctor_get(v_toSnapshot_3114_, 3);
lean_dec(v_unused_3151_);
v_unused_3152_ = lean_ctor_get(v_toSnapshot_3114_, 2);
lean_dec(v_unused_3152_);
v_unused_3153_ = lean_ctor_get(v_toSnapshot_3114_, 0);
lean_dec(v_unused_3153_);
v___x_3130_ = v_toSnapshot_3114_;
v_isShared_3131_ = v_isSharedCheck_3150_;
goto v_resetjp_3129_;
}
else
{
lean_inc(v_diagnostics_3128_);
lean_dec(v_toSnapshot_3114_);
v___x_3130_ = lean_box(0);
v_isShared_3131_ = v_isSharedCheck_3150_;
goto v_resetjp_3129_;
}
v_resetjp_3129_:
{
lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3135_; 
v___x_3132_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3133_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
if (v_isShared_3113_ == 0)
{
lean_ctor_set(v___x_3112_, 1, v___x_3127_);
lean_ctor_set(v___x_3112_, 0, v_newParserState_3102_);
v___x_3135_ = v___x_3112_;
goto v_reusejp_3134_;
}
else
{
lean_object* v_reuseFailAlloc_3149_; 
v_reuseFailAlloc_3149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3149_, 0, v_newParserState_3102_);
lean_ctor_set(v_reuseFailAlloc_3149_, 1, v___x_3127_);
v___x_3135_ = v_reuseFailAlloc_3149_;
goto v_reusejp_3134_;
}
v_reusejp_3134_:
{
lean_object* v___x_3137_; 
if (v_isShared_3109_ == 0)
{
lean_ctor_set(v___x_3108_, 0, v___x_3135_);
v___x_3137_ = v___x_3108_;
goto v_reusejp_3136_;
}
else
{
lean_object* v_reuseFailAlloc_3148_; 
v_reuseFailAlloc_3148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3148_, 0, v___x_3135_);
v___x_3137_ = v_reuseFailAlloc_3148_;
goto v_reusejp_3136_;
}
v_reusejp_3136_:
{
uint8_t v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3142_; 
v___x_3138_ = 0;
v___x_3139_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0);
lean_inc(v_newStx_3101_);
v___x_3140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3140_, 0, v_newStx_3101_);
if (v_isShared_3131_ == 0)
{
lean_ctor_set(v___x_3130_, 3, v___x_3133_);
lean_ctor_set(v___x_3130_, 2, v___x_3125_);
lean_ctor_set(v___x_3130_, 0, v___x_3132_);
v___x_3142_ = v___x_3130_;
goto v_reusejp_3141_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v___x_3132_);
lean_ctor_set(v_reuseFailAlloc_3147_, 1, v_diagnostics_3128_);
lean_ctor_set(v_reuseFailAlloc_3147_, 2, v___x_3125_);
lean_ctor_set(v_reuseFailAlloc_3147_, 3, v___x_3133_);
v___x_3142_ = v_reuseFailAlloc_3147_;
goto v_reusejp_3141_;
}
v_reusejp_3141_:
{
lean_object* v___x_3143_; lean_object* v___x_3145_; 
lean_ctor_set_uint8(v___x_3142_, sizeof(void*)*4, v___x_3138_);
v___x_3143_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3140_, v___x_3142_);
if (v_isShared_3117_ == 0)
{
lean_ctor_set(v___x_3116_, 4, v___x_3137_);
lean_ctor_set(v___x_3116_, 3, v_newStx_3101_);
lean_ctor_set(v___x_3116_, 2, v_toProcessingContext_3098_);
lean_ctor_set(v___x_3116_, 1, v___x_3143_);
lean_ctor_set(v___x_3116_, 0, v___x_3139_);
v___x_3145_ = v___x_3116_;
goto v_reusejp_3144_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v___x_3139_);
lean_ctor_set(v_reuseFailAlloc_3146_, 1, v___x_3143_);
lean_ctor_set(v_reuseFailAlloc_3146_, 2, v_toProcessingContext_3098_);
lean_ctor_set(v_reuseFailAlloc_3146_, 3, v_newStx_3101_);
lean_ctor_set(v_reuseFailAlloc_3146_, 4, v___x_3137_);
v___x_3145_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3144_;
}
v_reusejp_3144_:
{
return v___x_3145_;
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
lean_dec(v_result_x3f_3105_);
lean_dec_ref(v_newParserState_3102_);
lean_dec(v_newStx_3101_);
lean_dec_ref(v_toProcessingContext_3098_);
return v_old_3100_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___boxed(lean_object* v_toProcessingContext_3162_, lean_object* v_a_3163_, lean_object* v_old_3164_, lean_object* v_newStx_3165_, lean_object* v_newParserState_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_){
_start:
{
lean_object* v_res_3169_; 
v_res_3169_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(v_toProcessingContext_3162_, v_a_3163_, v_old_3164_, v_newStx_3165_, v_newParserState_3166_, v___y_3167_);
lean_dec_ref(v___y_3167_);
lean_dec_ref(v_a_3163_);
return v_res_3169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__3(lean_object* v___x_3170_, lean_object* v_toProcessingContext_3171_, lean_object* v_x_3172_){
_start:
{
lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; 
v___x_3173_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_3170_);
v___x_3174_ = lean_box(0);
v___x_3175_ = lean_box(0);
v___x_3176_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3176_, 0, v_x_3172_);
lean_ctor_set(v___x_3176_, 1, v___x_3173_);
lean_ctor_set(v___x_3176_, 2, v_toProcessingContext_3171_);
lean_ctor_set(v___x_3176_, 3, v___x_3174_);
lean_ctor_set(v___x_3176_, 4, v___x_3175_);
return v___x_3176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(lean_object* v_toProcessingContext_3177_, lean_object* v___x_3178_, lean_object* v_setupImports_3179_, lean_object* v_old_x3f_3180_, lean_object* v___x_3181_, lean_object* v___f_3182_, lean_object* v___y_3183_){
_start:
{
lean_object* v___y_3185_; uint8_t v___y_3186_; 
lean_inc(v___x_3178_);
lean_inc_ref(v_toProcessingContext_3177_);
{
struct lean_results_1 _res = l_Lean_Parser_parseHeader(v_toProcessingContext_3177_, v___x_3178_);
v___y_3185_ = _res.v0;
v___y_3186_ = _res.v1;
}
if (v___y_3186_ == 0)
{
lean_object* v_snd_3187_; lean_object* v_fst_3188_; lean_object* v_fst_3189_; lean_object* v_snd_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3271_; 
v_snd_3187_ = lean_ctor_get(v___y_3185_, 1);
lean_inc(v_snd_3187_);
v_fst_3188_ = lean_ctor_get(v___y_3185_, 0);
lean_inc(v_fst_3188_);
lean_dec(v___y_3185_);
v_fst_3189_ = lean_ctor_get(v_snd_3187_, 0);
v_snd_3190_ = lean_ctor_get(v_snd_3187_, 1);
v_isSharedCheck_3271_ = !lean_is_exclusive(v_snd_3187_);
if (v_isSharedCheck_3271_ == 0)
{
v___x_3192_ = v_snd_3187_;
v_isShared_3193_ = v_isSharedCheck_3271_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_snd_3190_);
lean_inc(v_fst_3189_);
lean_dec(v_snd_3187_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3271_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
uint8_t v___x_3194_; uint8_t v___x_3195_; 
v___x_3194_ = l_Lean_MessageLog_hasErrors(v_snd_3190_);
v___x_3195_ = 1;
if (v___x_3194_ == 0)
{
lean_object* v___x_3196_; lean_object* v___y_3198_; 
lean_inc(v_fst_3188_);
v___x_3196_ = l_Lean_Syntax_unsetTrailing(v_fst_3188_);
if (lean_obj_tag(v_old_x3f_3180_) == 1)
{
lean_object* v_val_3232_; lean_object* v_stx_3233_; lean_object* v_result_x3f_3234_; lean_object* v___x_3235_; uint8_t v___x_3236_; 
v_val_3232_ = lean_ctor_get(v_old_x3f_3180_, 0);
lean_inc(v_val_3232_);
lean_dec_ref_known(v_old_x3f_3180_, 1);
v_stx_3233_ = lean_ctor_get(v_val_3232_, 3);
v_result_x3f_3234_ = lean_ctor_get(v_val_3232_, 4);
lean_inc(v_stx_3233_);
v___x_3235_ = l_Lean_Syntax_unsetTrailing(v_stx_3233_);
lean_inc(v___x_3196_);
v___x_3236_ = l_Lean_Syntax_eqWithInfo(v___x_3196_, v___x_3235_);
if (v___x_3236_ == 0)
{
lean_inc(v_result_x3f_3234_);
lean_dec(v_val_3232_);
lean_dec_ref(v___f_3182_);
if (!lean_is_scalar(v_result_x3f_3234_))
{
lean_object* v_val_3237_; lean_object* v_processedSnap_3238_; lean_object* v___x_3239_; 
v_val_3237_ = lean_ctor_get(v_result_x3f_3234_, 0);
lean_inc(v_val_3237_);
lean_dec_ref_known(v_result_x3f_3234_, 1);
v_processedSnap_3238_ = lean_ctor_get(v_val_3237_, 1);
lean_inc_ref(v_processedSnap_3238_);
lean_dec(v_val_3237_);
v___x_3239_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___x_3181_, v_processedSnap_3238_);
v___y_3198_ = v___y_3183_;
goto v___jp_3197_;
}
else
{
lean_dec_ref(v___x_3181_);
v___y_3198_ = v___y_3183_;
goto v___jp_3197_;
}
}
else
{
lean_object* v___x_3240_; uint8_t v_tag_3241_; 
lean_dec(v___x_3196_);
lean_del_object(v___x_3192_);
lean_dec(v_snd_3190_);
lean_dec_ref(v___x_3181_);
lean_dec_ref(v_setupImports_3179_);
lean_dec(v___x_3178_);
lean_dec_ref(v_toProcessingContext_3177_);
lean_inc_ref(v___y_3183_);
v___x_3240_ = lean_apply_5(v___f_3182_, v_val_3232_, v_fst_3188_, v_fst_3189_, v___y_3183_, lean_box(0));
v_tag_3241_ = 0;
struct lean_results_1 _res = {v___x_3240_, v_tag_3241_};
return _res;
}
}
else
{
lean_dec_ref(v___f_3182_);
lean_dec_ref(v___x_3181_);
lean_dec(v_old_x3f_3180_);
v___y_3198_ = v___y_3183_;
goto v___jp_3197_;
}
v___jp_3197_:
{
lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; uint64_t v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; size_t v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3223_; 
v___x_3199_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_3190_);
v___x_3200_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
lean_inc(v_fst_3189_);
lean_inc(v_fst_3188_);
v___x_3201_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(v_setupImports_3179_, v___x_3196_, v_fst_3188_, v_fst_3189_, v___y_3198_);
v___x_3202_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3203_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_3178_, 2);
v___x_3204_ = l_Lean_Name_num___override(v___x_3203_, v___x_3178_);
v___x_3205_ = l_Lean_Name_str___override(v___x_3204_, v___x_3200_);
v___x_3206_ = l_Lean_Name_str___override(v___x_3205_, v___x_3202_);
v___x_3207_ = l_Lean_Name_str___override(v___x_3206_, v___x_3200_);
v___x_3208_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3209_ = l_Lean_Name_str___override(v___x_3207_, v___x_3208_);
v___x_3210_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1));
v___x_3211_ = l_Lean_Name_str___override(v___x_3209_, v___x_3210_);
v___x_3212_ = l_Lean_Name_toString(v___x_3211_, v___x_3195_);
v___x_3213_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3214_ = lean_box(0);
v___x_3215_ = 0ULL;
v___x_3216_ = lean_unsigned_to_nat(32u);
v___x_3217_ = lean_mk_empty_array_with_capacity(v___x_3216_);
v___x_3218_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3219_ = ((size_t)5ULL);
v___x_3220_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3220_, 0, v___x_3218_);
lean_ctor_set(v___x_3220_, 1, v___x_3217_);
lean_ctor_set(v___x_3220_, 2, v___x_3178_);
lean_ctor_set(v___x_3220_, 3, v___x_3178_);
lean_ctor_set_usize(v___x_3220_, 4, v___x_3219_);
v___x_3221_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3221_, 0, v___x_3220_);
lean_ctor_set_uint64(v___x_3221_, sizeof(void*)*1, v___x_3215_);
if (v_isShared_3193_ == 0)
{
lean_ctor_set(v___x_3192_, 1, v___x_3201_);
v___x_3223_ = v___x_3192_;
goto v_reusejp_3222_;
}
else
{
lean_object* v_reuseFailAlloc_3231_; 
v_reuseFailAlloc_3231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3231_, 0, v_fst_3189_);
lean_ctor_set(v_reuseFailAlloc_3231_, 1, v___x_3201_);
v___x_3223_ = v_reuseFailAlloc_3231_;
goto v_reusejp_3222_;
}
v_reusejp_3222_:
{
lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; uint8_t v_tag_3230_; 
v___x_3224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3224_, 0, v___x_3223_);
lean_inc_ref(v___x_3221_);
lean_inc_ref(v___x_3212_);
v___x_3225_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3225_, 0, v___x_3212_);
lean_ctor_set(v___x_3225_, 1, v___x_3213_);
lean_ctor_set(v___x_3225_, 2, v___x_3214_);
lean_ctor_set(v___x_3225_, 3, v___x_3221_);
lean_ctor_set_uint8(v___x_3225_, sizeof(void*)*4, v___x_3194_);
lean_inc(v_fst_3188_);
v___x_3226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3226_, 0, v_fst_3188_);
v___x_3227_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3227_, 0, v___x_3212_);
lean_ctor_set(v___x_3227_, 1, v___x_3199_);
lean_ctor_set(v___x_3227_, 2, v___x_3214_);
lean_ctor_set(v___x_3227_, 3, v___x_3221_);
lean_ctor_set_uint8(v___x_3227_, sizeof(void*)*4, v___x_3194_);
v___x_3228_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3226_, v___x_3227_);
v___x_3229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3229_, 0, v___x_3225_);
lean_ctor_set(v___x_3229_, 1, v___x_3228_);
lean_ctor_set(v___x_3229_, 2, v_toProcessingContext_3177_);
lean_ctor_set(v___x_3229_, 3, v_fst_3188_);
lean_ctor_set(v___x_3229_, 4, v___x_3224_);
v_tag_3230_ = 0;
struct lean_results_1 _res = {v___x_3229_, v_tag_3230_};
return _res;
}
}
}
else
{
lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; uint64_t v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; size_t v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; uint8_t v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; uint8_t v_tag_3270_; 
lean_del_object(v___x_3192_);
lean_dec(v_fst_3189_);
lean_dec_ref(v___f_3182_);
lean_dec_ref(v___x_3181_);
lean_dec(v_old_x3f_3180_);
lean_dec_ref(v_setupImports_3179_);
v___x_3242_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_3190_);
v___x_3243_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_3244_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3245_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_3178_, 2);
v___x_3246_ = l_Lean_Name_num___override(v___x_3245_, v___x_3178_);
v___x_3247_ = l_Lean_Name_str___override(v___x_3246_, v___x_3243_);
v___x_3248_ = l_Lean_Name_str___override(v___x_3247_, v___x_3244_);
v___x_3249_ = l_Lean_Name_str___override(v___x_3248_, v___x_3243_);
v___x_3250_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3251_ = l_Lean_Name_str___override(v___x_3249_, v___x_3250_);
v___x_3252_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1));
v___x_3253_ = l_Lean_Name_str___override(v___x_3251_, v___x_3252_);
v___x_3254_ = l_Lean_Name_toString(v___x_3253_, v___x_3195_);
v___x_3255_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3256_ = lean_box(0);
v___x_3257_ = 0ULL;
v___x_3258_ = lean_unsigned_to_nat(32u);
v___x_3259_ = lean_mk_empty_array_with_capacity(v___x_3258_);
v___x_3260_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3261_ = ((size_t)5ULL);
v___x_3262_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3262_, 0, v___x_3260_);
lean_ctor_set(v___x_3262_, 1, v___x_3259_);
lean_ctor_set(v___x_3262_, 2, v___x_3178_);
lean_ctor_set(v___x_3262_, 3, v___x_3178_);
lean_ctor_set_usize(v___x_3262_, 4, v___x_3261_);
v___x_3263_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3263_, 0, v___x_3262_);
lean_ctor_set_uint64(v___x_3263_, sizeof(void*)*1, v___x_3257_);
lean_inc_ref(v___x_3263_);
lean_inc_ref(v___x_3254_);
v___x_3264_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3264_, 0, v___x_3254_);
lean_ctor_set(v___x_3264_, 1, v___x_3255_);
lean_ctor_set(v___x_3264_, 2, v___x_3256_);
lean_ctor_set(v___x_3264_, 3, v___x_3263_);
lean_ctor_set_uint8(v___x_3264_, sizeof(void*)*4, v___x_3194_);
lean_inc(v_fst_3188_);
v___x_3265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3265_, 0, v_fst_3188_);
v___x_3266_ = 0;
v___x_3267_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3267_, 0, v___x_3254_);
lean_ctor_set(v___x_3267_, 1, v___x_3242_);
lean_ctor_set(v___x_3267_, 2, v___x_3256_);
lean_ctor_set(v___x_3267_, 3, v___x_3263_);
lean_ctor_set_uint8(v___x_3267_, sizeof(void*)*4, v___x_3266_);
v___x_3268_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3265_, v___x_3267_);
v___x_3269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3269_, 0, v___x_3264_);
lean_ctor_set(v___x_3269_, 1, v___x_3268_);
lean_ctor_set(v___x_3269_, 2, v_toProcessingContext_3177_);
lean_ctor_set(v___x_3269_, 3, v_fst_3188_);
lean_ctor_set(v___x_3269_, 4, v___x_3256_);
v_tag_3270_ = 0;
struct lean_results_1 _res = {v___x_3269_, v_tag_3270_};
return _res;
}
}
}
else
{
uint8_t v_tag_3272_; 
lean_dec_ref(v___f_3182_);
lean_dec_ref(v___x_3181_);
lean_dec(v_old_x3f_3180_);
lean_dec_ref(v_setupImports_3179_);
lean_dec(v___x_3178_);
lean_dec_ref(v_toProcessingContext_3177_);
v_tag_3272_ = 1;
struct lean_results_1 _res = {v___y_3185_, v_tag_3272_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4___boxed(lean_object* v_toProcessingContext_3273_, lean_object* v___x_3274_, lean_object* v_setupImports_3275_, lean_object* v_old_x3f_3276_, lean_object* v___x_3277_, lean_object* v___f_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_){
_start:
{
lean_object* v_res_3281_; 
{
struct lean_results_1 _res = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(v_toProcessingContext_3273_, v___x_3274_, v_setupImports_3275_, v_old_x3f_3276_, v___x_3277_, v___f_3278_, v___y_3279_);
v_res_3281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3281_, 0, _res.v0);
}
lean_dec_ref(v___y_3279_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader(lean_object* v_setupImports_3282_, lean_object* v_old_x3f_3283_, lean_object* v_a_3284_){
_start:
{
lean_object* v_toProcessingContext_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___f_3289_; lean_object* v___f_3290_; lean_object* v___y_3292_; 
v_toProcessingContext_3286_ = lean_ctor_get(v_a_3284_, 0);
v___x_3287_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___x_3288_ = l_Lean_Language_Lean_instToSnapshotTreeHeaderProcessedSnapshot;
lean_inc_ref(v_a_3284_);
lean_inc_ref_n(v_toProcessingContext_3286_, 2);
v___f_3289_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___boxed), 7, 2);
lean_closure_set(v___f_3289_, 0, v_toProcessingContext_3286_);
lean_closure_set(v___f_3289_, 1, v_a_3284_);
v___f_3290_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__3), 3, 2);
lean_closure_set(v___f_3290_, 0, v___x_3287_);
lean_closure_set(v___f_3290_, 1, v_toProcessingContext_3286_);
if (lean_obj_tag(v_old_x3f_3283_) == 1)
{
lean_object* v_val_3296_; lean_object* v_result_x3f_3297_; 
v_val_3296_ = lean_ctor_get(v_old_x3f_3283_, 0);
v_result_x3f_3297_ = lean_ctor_get(v_val_3296_, 4);
if (lean_obj_tag(v_result_x3f_3297_) == 1)
{
lean_object* v_stx_3298_; lean_object* v_val_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; 
v_stx_3298_ = lean_ctor_get(v_val_3296_, 3);
v_val_3299_ = lean_ctor_get(v_result_x3f_3297_, 0);
lean_inc(v_val_3296_);
v___x_3300_ = l_Lean_Language_Lean_HeaderParsedSnapshot_processedResult(v_val_3296_);
v___x_3301_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v___x_3300_);
if (lean_obj_tag(v___x_3301_) == 1)
{
lean_object* v_val_3302_; 
v_val_3302_ = lean_ctor_get(v___x_3301_, 0);
lean_inc(v_val_3302_);
lean_dec_ref_known(v___x_3301_, 1);
if (lean_obj_tag(v_val_3302_) == 1)
{
lean_object* v_val_3303_; lean_object* v_firstCmdSnap_3304_; lean_object* v___x_3305_; 
v_val_3303_ = lean_ctor_get(v_val_3302_, 0);
lean_inc(v_val_3303_);
lean_dec_ref_known(v_val_3302_, 1);
v_firstCmdSnap_3304_ = lean_ctor_get(v_val_3303_, 1);
lean_inc_ref(v_firstCmdSnap_3304_);
lean_dec(v_val_3303_);
v___x_3305_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_firstCmdSnap_3304_);
if (lean_obj_tag(v___x_3305_) == 1)
{
lean_object* v_val_3306_; lean_object* v_nextCmdSnap_x3f_3307_; 
v_val_3306_ = lean_ctor_get(v___x_3305_, 0);
lean_inc(v_val_3306_);
lean_dec_ref_known(v___x_3305_, 1);
v_nextCmdSnap_x3f_3307_ = lean_ctor_get(v_val_3306_, 4);
lean_inc(v_nextCmdSnap_x3f_3307_);
lean_dec(v_val_3306_);
if (!lean_is_scalar(v_nextCmdSnap_x3f_3307_))
{
lean_object* v_val_3308_; lean_object* v___x_3309_; 
v_val_3308_ = lean_ctor_get(v_nextCmdSnap_x3f_3307_, 0);
lean_inc(v_val_3308_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3307_, 1);
v___x_3309_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_3308_);
if (lean_obj_tag(v___x_3309_) == 1)
{
lean_object* v_val_3310_; lean_object* v_parserState_3311_; lean_object* v_pos_3312_; uint8_t v___x_3313_; 
v_val_3310_ = lean_ctor_get(v___x_3309_, 0);
lean_inc(v_val_3310_);
lean_dec_ref_known(v___x_3309_, 1);
v_parserState_3311_ = lean_ctor_get(v_val_3310_, 2);
lean_inc_ref(v_parserState_3311_);
lean_dec(v_val_3310_);
v_pos_3312_ = lean_ctor_get(v_parserState_3311_, 0);
lean_inc(v_pos_3312_);
lean_dec_ref(v_parserState_3311_);
v___x_3313_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_3312_, v_a_3284_);
lean_dec(v_pos_3312_);
if (v___x_3313_ == 0)
{
v___y_3292_ = v_a_3284_;
goto v___jp_3291_;
}
else
{
lean_object* v_parserState_3314_; lean_object* v___x_3315_; 
lean_inc(v_stx_3298_);
lean_inc(v_val_3296_);
lean_dec_ref_known(v_old_x3f_3283_, 1);
lean_dec_ref(v___f_3290_);
lean_dec_ref(v___f_3289_);
lean_dec_ref(v_setupImports_3282_);
v_parserState_3314_ = lean_ctor_get(v_val_3299_, 0);
lean_inc_ref(v_parserState_3314_);
lean_inc_ref(v_toProcessingContext_3286_);
v___x_3315_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(v_toProcessingContext_3286_, v_a_3284_, v_val_3296_, v_stx_3298_, v_parserState_3314_, v_a_3284_);
return v___x_3315_;
}
}
else
{
lean_dec(v___x_3309_);
v___y_3292_ = v_a_3284_;
goto v___jp_3291_;
}
}
else
{
v___y_3292_ = v_a_3284_;
goto v___jp_3291_;
}
}
else
{
lean_dec(v___x_3305_);
v___y_3292_ = v_a_3284_;
goto v___jp_3291_;
}
}
else
{
lean_dec(v_val_3302_);
v___y_3292_ = v_a_3284_;
goto v___jp_3291_;
}
}
else
{
lean_dec(v___x_3301_);
v___y_3292_ = v_a_3284_;
goto v___jp_3291_;
}
}
else
{
v___y_3292_ = v_a_3284_;
goto v___jp_3291_;
}
}
else
{
v___y_3292_ = v_a_3284_;
goto v___jp_3291_;
}
v___jp_3291_:
{
lean_object* v___x_3293_; lean_object* v___f_3294_; lean_object* v___x_3295_; 
v___x_3293_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_toProcessingContext_3286_);
v___f_3294_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4___boxed), 8, 6);
lean_closure_set(v___f_3294_, 0, v_toProcessingContext_3286_);
lean_closure_set(v___f_3294_, 1, v___x_3293_);
lean_closure_set(v___f_3294_, 2, v_setupImports_3282_);
lean_closure_set(v___f_3294_, 3, v_old_x3f_3283_);
lean_closure_set(v___f_3294_, 4, v___x_3288_);
lean_closure_set(v___f_3294_, 5, v___f_3289_);
v___x_3295_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(v___f_3290_, v___f_3294_, v___y_3292_);
return v___x_3295_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___boxed(lean_object* v_setupImports_3316_, lean_object* v_old_x3f_3317_, lean_object* v_a_3318_, lean_object* v_a_3319_){
_start:
{
lean_object* v_res_3320_; 
v_res_3320_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader(v_setupImports_3316_, v_old_x3f_3317_, v_a_3318_);
lean_dec_ref(v_a_3318_);
return v_res_3320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process(lean_object* v_setupImports_3321_, lean_object* v_old_x3f_3322_, lean_object* v_a_3323_){
_start:
{
lean_object* v___x_3325_; 
lean_inc(v_old_x3f_3322_);
v___x_3325_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___boxed), 4, 2);
lean_closure_set(v___x_3325_, 0, v_setupImports_3321_);
lean_closure_set(v___x_3325_, 1, v_old_x3f_3322_);
if (!lean_is_scalar(v_old_x3f_3322_))
{
lean_object* v_val_3328_; lean_object* v___x_3330_; uint8_t v_isShared_3331_; uint8_t v_isSharedCheck_3337_; 
v_val_3328_ = lean_ctor_get(v_old_x3f_3322_, 0);
v_isSharedCheck_3337_ = !lean_is_exclusive(v_old_x3f_3322_);
if (v_isSharedCheck_3337_ == 0)
{
v___x_3330_ = v_old_x3f_3322_;
v_isShared_3331_ = v_isSharedCheck_3337_;
goto v_resetjp_3329_;
}
else
{
lean_inc(v_val_3328_);
lean_dec(v_old_x3f_3322_);
v___x_3330_ = lean_box(0);
v_isShared_3331_ = v_isSharedCheck_3337_;
goto v_resetjp_3329_;
}
v_resetjp_3329_:
{
lean_object* v_ictx_3332_; lean_object* v___x_3334_; 
v_ictx_3332_ = lean_ctor_get(v_val_3328_, 2);
lean_inc_ref(v_ictx_3332_);
lean_dec(v_val_3328_);
if (v_isShared_3331_ == 0)
{
lean_ctor_set(v___x_3330_, 0, v_ictx_3332_);
v___x_3334_ = v___x_3330_;
goto v_reusejp_3333_;
}
else
{
lean_object* v_reuseFailAlloc_3336_; 
v_reuseFailAlloc_3336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3336_, 0, v_ictx_3332_);
v___x_3334_ = v_reuseFailAlloc_3336_;
goto v_reusejp_3333_;
}
v_reusejp_3333_:
{
lean_object* v___x_3335_; 
v___x_3335_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___x_3325_, v___x_3334_, v_a_3323_);
return v___x_3335_;
}
}
}
else
{
lean_object* v___x_3326_; lean_object* v___x_3327_; 
v___x_3326_ = lean_box(0);
v___x_3327_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___x_3325_, v___x_3326_, v_a_3323_);
return v___x_3327_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process___boxed(lean_object* v_setupImports_3338_, lean_object* v_old_x3f_3339_, lean_object* v_a_3340_, lean_object* v_a_3341_){
_start:
{
lean_object* v_res_3342_; 
v_res_3342_ = l_Lean_Language_Lean_process(v_setupImports_3338_, v_old_x3f_3339_, v_a_3340_);
lean_dec_ref(v_a_3340_);
return v_res_3342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands(lean_object* v_inputCtx_3343_, lean_object* v_parserState_3344_, lean_object* v_commandState_3345_, lean_object* v_old_x3f_3346_){
_start:
{
lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3356_; 
v___x_3348_ = lean_io_promise_new();
v___x_3349_ = l_IO_CancelToken_new();
if (!lean_is_scalar(v_old_x3f_3346_))
{
lean_object* v_val_3372_; lean_object* v_snd_3373_; lean_object* v___x_3374_; 
v_val_3372_ = lean_ctor_get(v_old_x3f_3346_, 0);
v_snd_3373_ = lean_ctor_get(v_val_3372_, 1);
lean_inc(v_snd_3373_);
v___x_3374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3374_, 0, v_snd_3373_);
v___y_3356_ = v___x_3374_;
goto v___jp_3355_;
}
else
{
lean_object* v___x_3371_; 
v___x_3371_ = lean_box(0);
v___y_3356_ = v___x_3371_;
goto v___jp_3355_;
}
v___jp_3350_:
{
lean_object* v___x_3353_; lean_object* v___x_3354_; 
v___x_3353_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___y_3351_, v___y_3352_, v_inputCtx_3343_);
lean_dec(v___x_3353_);
v___x_3354_ = l_IO_Promise_result_x21___redArg(v___x_3348_);
lean_dec(v___x_3348_);
return v___x_3354_;
}
v___jp_3355_:
{
uint8_t v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; 
v___x_3357_ = 1;
v___x_3358_ = lean_box(0);
v___x_3359_ = lean_box(v___x_3357_);
lean_inc(v___x_3348_);
v___x_3360_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___boxed), 9, 7);
lean_closure_set(v___x_3360_, 0, v___y_3356_);
lean_closure_set(v___x_3360_, 1, v_parserState_3344_);
lean_closure_set(v___x_3360_, 2, v_commandState_3345_);
lean_closure_set(v___x_3360_, 3, v___x_3348_);
lean_closure_set(v___x_3360_, 4, v___x_3359_);
lean_closure_set(v___x_3360_, 5, v___x_3349_);
lean_closure_set(v___x_3360_, 6, v___x_3358_);
if (!lean_is_scalar(v_old_x3f_3346_))
{
lean_object* v_val_3362_; lean_object* v___x_3364_; uint8_t v_isShared_3365_; uint8_t v_isSharedCheck_3370_; 
v_val_3362_ = lean_ctor_get(v_old_x3f_3346_, 0);
v_isSharedCheck_3370_ = !lean_is_exclusive(v_old_x3f_3346_);
if (v_isSharedCheck_3370_ == 0)
{
v___x_3364_ = v_old_x3f_3346_;
v_isShared_3365_ = v_isSharedCheck_3370_;
goto v_resetjp_3363_;
}
else
{
lean_inc(v_val_3362_);
lean_dec(v_old_x3f_3346_);
v___x_3364_ = lean_box(0);
v_isShared_3365_ = v_isSharedCheck_3370_;
goto v_resetjp_3363_;
}
v_resetjp_3363_:
{
lean_object* v_fst_3366_; lean_object* v___x_3368_; 
v_fst_3366_ = lean_ctor_get(v_val_3362_, 0);
lean_inc(v_fst_3366_);
lean_dec(v_val_3362_);
if (v_isShared_3365_ == 0)
{
lean_ctor_set(v___x_3364_, 0, v_fst_3366_);
v___x_3368_ = v___x_3364_;
goto v_reusejp_3367_;
}
else
{
lean_object* v_reuseFailAlloc_3369_; 
v_reuseFailAlloc_3369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3369_, 0, v_fst_3366_);
v___x_3368_ = v_reuseFailAlloc_3369_;
goto v_reusejp_3367_;
}
v_reusejp_3367_:
{
v___y_3351_ = v___x_3360_;
v___y_3352_ = v___x_3368_;
goto v___jp_3350_;
}
}
}
else
{
lean_object* v___x_3361_; 
v___x_3361_ = lean_box(0);
v___y_3351_ = v___x_3360_;
v___y_3352_ = v___x_3361_;
goto v___jp_3350_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands___boxed(lean_object* v_inputCtx_3375_, lean_object* v_parserState_3376_, lean_object* v_commandState_3377_, lean_object* v_old_x3f_3378_, lean_object* v_a_3379_){
_start:
{
lean_object* v_res_3380_; 
v_res_3380_ = l_Lean_Language_Lean_processCommands(v_inputCtx_3375_, v_parserState_3376_, v_commandState_3377_, v_old_x3f_3378_);
lean_dec_ref(v_inputCtx_3375_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_waitForFinalCmdState_x3f_goCmd(lean_object* v_snap_3381_){
_start:
{
lean_object* v_nextCmdSnap_x3f_3382_; 
v_nextCmdSnap_x3f_3382_ = lean_ctor_get(v_snap_3381_, 4);
if (lean_obj_tag(v_nextCmdSnap_x3f_3382_) == 1)
{
lean_object* v_val_3383_; lean_object* v___x_3384_; 
lean_inc_ref(v_nextCmdSnap_x3f_3382_);
lean_dec_ref(v_snap_3381_);
v_val_3383_ = lean_ctor_get(v_nextCmdSnap_x3f_3382_, 0);
lean_inc(v_val_3383_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3382_, 1);
v___x_3384_ = l_Lean_Language_SnapshotTask_get___redArg(v_val_3383_);
v_snap_3381_ = v___x_3384_;
goto _start;
}
else
{
lean_object* v_elabSnap_3386_; lean_object* v_resultSnap_3387_; lean_object* v___x_3388_; lean_object* v_cmdState_3389_; lean_object* v___x_3390_; 
v_elabSnap_3386_ = lean_ctor_get(v_snap_3381_, 3);
lean_inc_ref(v_elabSnap_3386_);
lean_dec_ref(v_snap_3381_);
v_resultSnap_3387_ = lean_ctor_get(v_elabSnap_3386_, 2);
lean_inc_ref(v_resultSnap_3387_);
lean_dec_ref(v_elabSnap_3386_);
v___x_3388_ = l_Lean_Language_SnapshotTask_get___redArg(v_resultSnap_3387_);
v_cmdState_3389_ = lean_ctor_get(v___x_3388_, 1);
lean_inc_ref(v_cmdState_3389_);
lean_dec(v___x_3388_);
v___x_3390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3390_, 0, v_cmdState_3389_);
return v___x_3390_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_waitForFinalCmdState_x3f(lean_object* v_snap_3391_){
_start:
{
lean_object* v_result_x3f_3392_; 
v_result_x3f_3392_ = lean_ctor_get(v_snap_3391_, 4);
lean_inc(v_result_x3f_3392_);
lean_dec_ref(v_snap_3391_);
if (!lean_is_scalar(v_result_x3f_3392_))
{
lean_object* v_val_3394_; lean_object* v_processedSnap_3395_; lean_object* v___x_3396_; lean_object* v_result_x3f_3397_; 
v_val_3394_ = lean_ctor_get(v_result_x3f_3392_, 0);
lean_inc(v_val_3394_);
lean_dec_ref_known(v_result_x3f_3392_, 1);
v_processedSnap_3395_ = lean_ctor_get(v_val_3394_, 1);
lean_inc_ref(v_processedSnap_3395_);
lean_dec(v_val_3394_);
v___x_3396_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3395_);
v_result_x3f_3397_ = lean_ctor_get(v___x_3396_, 2);
lean_inc(v_result_x3f_3397_);
lean_dec(v___x_3396_);
if (!lean_is_scalar(v_result_x3f_3397_))
{
lean_object* v_val_3399_; lean_object* v_firstCmdSnap_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; 
v_val_3399_ = lean_ctor_get(v_result_x3f_3397_, 0);
lean_inc(v_val_3399_);
lean_dec_ref_known(v_result_x3f_3397_, 1);
v_firstCmdSnap_3400_ = lean_ctor_get(v_val_3399_, 1);
lean_inc_ref(v_firstCmdSnap_3400_);
lean_dec(v_val_3399_);
v___x_3401_ = l_Lean_Language_SnapshotTask_get___redArg(v_firstCmdSnap_3400_);
v___x_3402_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_waitForFinalCmdState_x3f_goCmd(v___x_3401_);
return v___x_3402_;
}
else
{
lean_object* v___x_3398_; 
v___x_3398_ = lean_box(0);
return v___x_3398_;
}
}
else
{
lean_object* v___x_3393_; 
v___x_3393_ = lean_box(0);
return v___x_3393_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(lean_object* v_f_3403_, lean_object* v_snap_3404_, lean_object* v_acc_3405_){
_start:
{
lean_object* v_nextCmdSnap_x3f_3406_; lean_object* v_acc_3407_; 
v_nextCmdSnap_x3f_3406_ = lean_ctor_get(v_snap_3404_, 4);
lean_inc(v_nextCmdSnap_x3f_3406_);
lean_inc(v_f_3403_);
v_acc_3407_ = lean_apply_2(v_f_3403_, v_acc_3405_, v_snap_3404_);
if (lean_obj_tag(v_nextCmdSnap_x3f_3406_) == 1)
{
lean_object* v_val_3408_; lean_object* v___x_3409_; 
v_val_3408_ = lean_ctor_get(v_nextCmdSnap_x3f_3406_, 0);
lean_inc(v_val_3408_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3406_, 1);
v___x_3409_ = l_Lean_Language_SnapshotTask_get___redArg(v_val_3408_);
v_snap_3404_ = v___x_3409_;
v_acc_3405_ = v_acc_3407_;
goto _start;
}
else
{
lean_dec(v_nextCmdSnap_x3f_3406_);
lean_dec(v_f_3403_);
return v_acc_3407_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go(lean_object* v_00_u03b1_3411_, lean_object* v_f_3412_, lean_object* v_snap_3413_, lean_object* v_acc_3414_){
_start:
{
lean_object* v___x_3415_; 
v___x_3415_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(v_f_3412_, v_snap_3413_, v_acc_3414_);
return v___x_3415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(lean_object* v_snap_3416_, lean_object* v_init_3417_, lean_object* v_f_3418_){
_start:
{
lean_object* v_result_x3f_3419_; 
v_result_x3f_3419_ = lean_ctor_get(v_snap_3416_, 4);
lean_inc(v_result_x3f_3419_);
lean_dec_ref(v_snap_3416_);
if (!lean_is_scalar(v_result_x3f_3419_))
{
lean_object* v_val_3421_; lean_object* v_processedSnap_3422_; lean_object* v___x_3423_; lean_object* v_result_x3f_3424_; 
v_val_3421_ = lean_ctor_get(v_result_x3f_3419_, 0);
lean_inc(v_val_3421_);
lean_dec_ref_known(v_result_x3f_3419_, 1);
v_processedSnap_3422_ = lean_ctor_get(v_val_3421_, 1);
lean_inc_ref(v_processedSnap_3422_);
lean_dec(v_val_3421_);
v___x_3423_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3422_);
v_result_x3f_3424_ = lean_ctor_get(v___x_3423_, 2);
lean_inc(v_result_x3f_3424_);
lean_dec(v___x_3423_);
if (!lean_is_scalar(v_result_x3f_3424_))
{
lean_object* v_val_3426_; lean_object* v___x_3428_; uint8_t v_isShared_3429_; uint8_t v_isSharedCheck_3436_; 
v_val_3426_ = lean_ctor_get(v_result_x3f_3424_, 0);
v_isSharedCheck_3436_ = !lean_is_exclusive(v_result_x3f_3424_);
if (v_isSharedCheck_3436_ == 0)
{
v___x_3428_ = v_result_x3f_3424_;
v_isShared_3429_ = v_isSharedCheck_3436_;
goto v_resetjp_3427_;
}
else
{
lean_inc(v_val_3426_);
lean_dec(v_result_x3f_3424_);
v___x_3428_ = lean_box(0);
v_isShared_3429_ = v_isSharedCheck_3436_;
goto v_resetjp_3427_;
}
v_resetjp_3427_:
{
lean_object* v_firstCmdSnap_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3434_; 
v_firstCmdSnap_3430_ = lean_ctor_get(v_val_3426_, 1);
lean_inc_ref(v_firstCmdSnap_3430_);
lean_dec(v_val_3426_);
v___x_3431_ = l_Lean_Language_SnapshotTask_get___redArg(v_firstCmdSnap_3430_);
v___x_3432_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(v_f_3418_, v___x_3431_, v_init_3417_);
if (v_isShared_3429_ == 0)
{
lean_ctor_set(v___x_3428_, 0, v___x_3432_);
v___x_3434_ = v___x_3428_;
goto v_reusejp_3433_;
}
else
{
lean_object* v_reuseFailAlloc_3435_; 
v_reuseFailAlloc_3435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3435_, 0, v___x_3432_);
v___x_3434_ = v_reuseFailAlloc_3435_;
goto v_reusejp_3433_;
}
v_reusejp_3433_:
{
return v___x_3434_;
}
}
}
else
{
lean_object* v___x_3425_; 
lean_dec(v_f_3418_);
lean_dec(v_init_3417_);
v___x_3425_ = lean_box(0);
return v___x_3425_;
}
}
else
{
lean_object* v___x_3420_; 
lean_dec(v_f_3418_);
lean_dec(v_init_3417_);
v___x_3420_ = lean_box(0);
return v___x_3420_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f(lean_object* v_00_u03b1_3437_, lean_object* v_snap_3438_, lean_object* v_init_3439_, lean_object* v_f_3440_){
_start:
{
lean_object* v___x_3441_; 
v___x_3441_ = l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(v_snap_3438_, v_init_3439_, v_f_3440_);
return v___x_3441_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__2(void){
_start:
{
uint8_t v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; 
v___x_3447_ = 1;
v___x_3448_ = ((lean_object*)(l_Lean_Language_Lean_truncateToHeader___closed__1));
v___x_3449_ = l_Lean_Name_toString(v___x_3448_, v___x_3447_);
return v___x_3449_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__3(void){
_start:
{
uint8_t v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; 
v___x_3450_ = 0;
v___x_3451_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3452_ = lean_box(0);
v___x_3453_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3454_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__2, &l_Lean_Language_Lean_truncateToHeader___closed__2_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__2);
v___x_3455_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3455_, 0, v___x_3454_);
lean_ctor_set(v___x_3455_, 1, v___x_3453_);
lean_ctor_set(v___x_3455_, 2, v___x_3452_);
lean_ctor_set(v___x_3455_, 3, v___x_3451_);
lean_ctor_set_uint8(v___x_3455_, sizeof(void*)*4, v___x_3450_);
return v___x_3455_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__4(void){
_start:
{
lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; 
v___x_3456_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__3, &l_Lean_Language_Lean_truncateToHeader___closed__3_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__3);
v___x_3457_ = lean_box(0);
v___x_3458_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3457_, v___x_3456_);
return v___x_3458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_truncateToHeader(lean_object* v_snap_3459_){
_start:
{
lean_object* v_result_x3f_3460_; 
v_result_x3f_3460_ = lean_ctor_get(v_snap_3459_, 4);
lean_inc(v_result_x3f_3460_);
if (lean_obj_tag(v_result_x3f_3460_) == 1)
{
lean_object* v_val_3461_; lean_object* v___x_3463_; uint8_t v_isShared_3464_; uint8_t v_isSharedCheck_3536_; 
v_val_3461_ = lean_ctor_get(v_result_x3f_3460_, 0);
v_isSharedCheck_3536_ = !lean_is_exclusive(v_result_x3f_3460_);
if (v_isSharedCheck_3536_ == 0)
{
v___x_3463_ = v_result_x3f_3460_;
v_isShared_3464_ = v_isSharedCheck_3536_;
goto v_resetjp_3462_;
}
else
{
lean_inc(v_val_3461_);
lean_dec(v_result_x3f_3460_);
v___x_3463_ = lean_box(0);
v_isShared_3464_ = v_isSharedCheck_3536_;
goto v_resetjp_3462_;
}
v_resetjp_3462_:
{
lean_object* v_toSnapshot_3465_; lean_object* v_metaSnap_3466_; lean_object* v_ictx_3467_; lean_object* v_stx_3468_; lean_object* v_parserState_3469_; lean_object* v_processedSnap_3470_; lean_object* v___x_3472_; uint8_t v_isShared_3473_; uint8_t v_isSharedCheck_3535_; 
v_toSnapshot_3465_ = lean_ctor_get(v_snap_3459_, 0);
v_metaSnap_3466_ = lean_ctor_get(v_snap_3459_, 1);
v_ictx_3467_ = lean_ctor_get(v_snap_3459_, 2);
v_stx_3468_ = lean_ctor_get(v_snap_3459_, 3);
v_parserState_3469_ = lean_ctor_get(v_val_3461_, 0);
v_processedSnap_3470_ = lean_ctor_get(v_val_3461_, 1);
v_isSharedCheck_3535_ = !lean_is_exclusive(v_val_3461_);
if (v_isSharedCheck_3535_ == 0)
{
v___x_3472_ = v_val_3461_;
v_isShared_3473_ = v_isSharedCheck_3535_;
goto v_resetjp_3471_;
}
else
{
lean_inc(v_processedSnap_3470_);
lean_inc(v_parserState_3469_);
lean_dec(v_val_3461_);
v___x_3472_ = lean_box(0);
v_isShared_3473_ = v_isSharedCheck_3535_;
goto v_resetjp_3471_;
}
v_resetjp_3471_:
{
lean_object* v_processed_3474_; lean_object* v_result_x3f_3475_; 
v_processed_3474_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3470_);
v_result_x3f_3475_ = lean_ctor_get(v_processed_3474_, 2);
lean_inc(v_result_x3f_3475_);
if (lean_obj_tag(v_result_x3f_3475_) == 1)
{
lean_object* v___x_3477_; uint8_t v_isShared_3478_; uint8_t v_isSharedCheck_3529_; 
lean_inc(v_stx_3468_);
lean_inc_ref(v_ictx_3467_);
lean_inc_ref(v_metaSnap_3466_);
lean_inc_ref(v_toSnapshot_3465_);
v_isSharedCheck_3529_ = !lean_is_exclusive(v_snap_3459_);
if (v_isSharedCheck_3529_ == 0)
{
lean_object* v_unused_3530_; lean_object* v_unused_3531_; lean_object* v_unused_3532_; lean_object* v_unused_3533_; lean_object* v_unused_3534_; 
v_unused_3530_ = lean_ctor_get(v_snap_3459_, 4);
lean_dec(v_unused_3530_);
v_unused_3531_ = lean_ctor_get(v_snap_3459_, 3);
lean_dec(v_unused_3531_);
v_unused_3532_ = lean_ctor_get(v_snap_3459_, 2);
lean_dec(v_unused_3532_);
v_unused_3533_ = lean_ctor_get(v_snap_3459_, 1);
lean_dec(v_unused_3533_);
v_unused_3534_ = lean_ctor_get(v_snap_3459_, 0);
lean_dec(v_unused_3534_);
v___x_3477_ = v_snap_3459_;
v_isShared_3478_ = v_isSharedCheck_3529_;
goto v_resetjp_3476_;
}
else
{
lean_dec(v_snap_3459_);
v___x_3477_ = lean_box(0);
v_isShared_3478_ = v_isSharedCheck_3529_;
goto v_resetjp_3476_;
}
v_resetjp_3476_:
{
lean_object* v_val_3479_; lean_object* v___x_3481_; uint8_t v_isShared_3482_; uint8_t v_isSharedCheck_3528_; 
v_val_3479_ = lean_ctor_get(v_result_x3f_3475_, 0);
v_isSharedCheck_3528_ = !lean_is_exclusive(v_result_x3f_3475_);
if (v_isSharedCheck_3528_ == 0)
{
v___x_3481_ = v_result_x3f_3475_;
v_isShared_3482_ = v_isSharedCheck_3528_;
goto v_resetjp_3480_;
}
else
{
lean_inc(v_val_3479_);
lean_dec(v_result_x3f_3475_);
v___x_3481_ = lean_box(0);
v_isShared_3482_ = v_isSharedCheck_3528_;
goto v_resetjp_3480_;
}
v_resetjp_3480_:
{
lean_object* v_toSnapshot_3483_; lean_object* v_metaSnap_3484_; lean_object* v___x_3486_; uint8_t v_isShared_3487_; uint8_t v_isSharedCheck_3526_; 
v_toSnapshot_3483_ = lean_ctor_get(v_processed_3474_, 0);
v_metaSnap_3484_ = lean_ctor_get(v_processed_3474_, 1);
v_isSharedCheck_3526_ = !lean_is_exclusive(v_processed_3474_);
if (v_isSharedCheck_3526_ == 0)
{
lean_object* v_unused_3527_; 
v_unused_3527_ = lean_ctor_get(v_processed_3474_, 2);
lean_dec(v_unused_3527_);
v___x_3486_ = v_processed_3474_;
v_isShared_3487_ = v_isSharedCheck_3526_;
goto v_resetjp_3485_;
}
else
{
lean_inc(v_metaSnap_3484_);
lean_inc(v_toSnapshot_3483_);
lean_dec(v_processed_3474_);
v___x_3486_ = lean_box(0);
v_isShared_3487_ = v_isSharedCheck_3526_;
goto v_resetjp_3485_;
}
v_resetjp_3485_:
{
lean_object* v_cmdState_3488_; lean_object* v___x_3490_; uint8_t v_isShared_3491_; uint8_t v_isSharedCheck_3524_; 
v_cmdState_3488_ = lean_ctor_get(v_val_3479_, 0);
v_isSharedCheck_3524_ = !lean_is_exclusive(v_val_3479_);
if (v_isSharedCheck_3524_ == 0)
{
lean_object* v_unused_3525_; 
v_unused_3525_ = lean_ctor_get(v_val_3479_, 1);
lean_dec(v_unused_3525_);
v___x_3490_ = v_val_3479_;
v_isShared_3491_ = v_isSharedCheck_3524_;
goto v_resetjp_3489_;
}
else
{
lean_inc(v_cmdState_3488_);
lean_dec(v_val_3479_);
v___x_3490_ = lean_box(0);
v_isShared_3491_ = v_isSharedCheck_3524_;
goto v_resetjp_3489_;
}
v_resetjp_3489_:
{
lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v_resultSnap_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v_elabSnap_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; lean_object* v_termCmd_3503_; lean_object* v___x_3504_; lean_object* v___x_3506_; 
v___x_3492_ = lean_box(0);
v___x_3493_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__3, &l_Lean_Language_Lean_truncateToHeader___closed__3_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__3);
v___x_3494_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4));
lean_inc_ref(v_cmdState_3488_);
v_resultSnap_3495_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_resultSnap_3495_, 0, v___x_3493_);
lean_ctor_set(v_resultSnap_3495_, 1, v_cmdState_3488_);
lean_ctor_set(v_resultSnap_3495_, 2, v___x_3494_);
v___x_3496_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3);
v___x_3497_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3492_, v_resultSnap_3495_);
v___x_3498_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__4, &l_Lean_Language_Lean_truncateToHeader___closed__4_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__4);
v___x_3499_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5);
v_elabSnap_3500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_elabSnap_3500_, 0, v___x_3493_);
lean_ctor_set(v_elabSnap_3500_, 1, v___x_3496_);
lean_ctor_set(v_elabSnap_3500_, 2, v___x_3497_);
lean_ctor_set(v_elabSnap_3500_, 3, v___x_3498_);
lean_ctor_set(v_elabSnap_3500_, 4, v___x_3499_);
v___x_3501_ = lean_box(0);
v___x_3502_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v_termCmd_3503_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_termCmd_3503_, 0, v___x_3493_);
lean_ctor_set(v_termCmd_3503_, 1, v___x_3501_);
lean_ctor_set(v_termCmd_3503_, 2, v___x_3502_);
lean_ctor_set(v_termCmd_3503_, 3, v_elabSnap_3500_);
lean_ctor_set(v_termCmd_3503_, 4, v___x_3492_);
v___x_3504_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3492_, v_termCmd_3503_);
if (v_isShared_3491_ == 0)
{
lean_ctor_set(v___x_3490_, 1, v___x_3504_);
v___x_3506_ = v___x_3490_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3523_; 
v_reuseFailAlloc_3523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3523_, 0, v_cmdState_3488_);
lean_ctor_set(v_reuseFailAlloc_3523_, 1, v___x_3504_);
v___x_3506_ = v_reuseFailAlloc_3523_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
lean_object* v___x_3508_; 
if (v_isShared_3482_ == 0)
{
lean_ctor_set(v___x_3481_, 0, v___x_3506_);
v___x_3508_ = v___x_3481_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v___x_3506_);
v___x_3508_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
lean_object* v_newProcessed_3510_; 
if (v_isShared_3487_ == 0)
{
lean_ctor_set(v___x_3486_, 2, v___x_3508_);
v_newProcessed_3510_ = v___x_3486_;
goto v_reusejp_3509_;
}
else
{
lean_object* v_reuseFailAlloc_3521_; 
v_reuseFailAlloc_3521_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3521_, 0, v_toSnapshot_3483_);
lean_ctor_set(v_reuseFailAlloc_3521_, 1, v_metaSnap_3484_);
lean_ctor_set(v_reuseFailAlloc_3521_, 2, v___x_3508_);
v_newProcessed_3510_ = v_reuseFailAlloc_3521_;
goto v_reusejp_3509_;
}
v_reusejp_3509_:
{
lean_object* v___x_3511_; lean_object* v___x_3513_; 
v___x_3511_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3492_, v_newProcessed_3510_);
if (v_isShared_3473_ == 0)
{
lean_ctor_set(v___x_3472_, 1, v___x_3511_);
v___x_3513_ = v___x_3472_;
goto v_reusejp_3512_;
}
else
{
lean_object* v_reuseFailAlloc_3520_; 
v_reuseFailAlloc_3520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3520_, 0, v_parserState_3469_);
lean_ctor_set(v_reuseFailAlloc_3520_, 1, v___x_3511_);
v___x_3513_ = v_reuseFailAlloc_3520_;
goto v_reusejp_3512_;
}
v_reusejp_3512_:
{
lean_object* v___x_3515_; 
if (v_isShared_3464_ == 0)
{
lean_ctor_set(v___x_3463_, 0, v___x_3513_);
v___x_3515_ = v___x_3463_;
goto v_reusejp_3514_;
}
else
{
lean_object* v_reuseFailAlloc_3519_; 
v_reuseFailAlloc_3519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3519_, 0, v___x_3513_);
v___x_3515_ = v_reuseFailAlloc_3519_;
goto v_reusejp_3514_;
}
v_reusejp_3514_:
{
lean_object* v___x_3517_; 
if (v_isShared_3478_ == 0)
{
lean_ctor_set(v___x_3477_, 4, v___x_3515_);
v___x_3517_ = v___x_3477_;
goto v_reusejp_3516_;
}
else
{
lean_object* v_reuseFailAlloc_3518_; 
v_reuseFailAlloc_3518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3518_, 0, v_toSnapshot_3465_);
lean_ctor_set(v_reuseFailAlloc_3518_, 1, v_metaSnap_3466_);
lean_ctor_set(v_reuseFailAlloc_3518_, 2, v_ictx_3467_);
lean_ctor_set(v_reuseFailAlloc_3518_, 3, v_stx_3468_);
lean_ctor_set(v_reuseFailAlloc_3518_, 4, v___x_3515_);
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
}
}
}
}
}
}
}
else
{
lean_dec(v_result_x3f_3475_);
lean_dec(v_processed_3474_);
lean_del_object(v___x_3472_);
lean_dec_ref(v_parserState_3469_);
lean_del_object(v___x_3463_);
return v_snap_3459_;
}
}
}
}
else
{
lean_dec(v_result_x3f_3460_);
return v_snap_3459_;
}
}
}
lean_object* runtime_initialize_Lean_Language_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Language_Lean_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Language_Lean_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Import(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Language_Lean(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Language_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Language_Lean_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Language_Lean_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Language_Lean_experimental_module = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Language_Lean_experimental_module);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Language_Lean(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Language_Util(uint8_t builtin);
lean_object* initialize_Lean_Language_Lean_Types(uint8_t builtin);
lean_object* initialize_Lean_Language_Lean_Util(uint8_t builtin);
lean_object* initialize_Lean_Elab_Import(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Language_Lean(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Language_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Language_Lean_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Language_Lean_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Import(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Language_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Language_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Language_Lean(builtin);
}
#ifdef __cplusplus
}
#endif
