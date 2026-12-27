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
lean_object* l_Lean_Language_SnapshotTree_trace(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Elab_Command_elabCommandTopLevel(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Elab_Command_runModuleLintersAsync(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Language_instImpl_00___x40_Lean_Language_Basic_3093936625____hygCtx___hyg_8_;
extern lean_object* l_Lean_internal_cmdlineSnapshots;
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
extern lean_object* l_Lean_Language_Snapshot_Diagnostics_empty;
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
lean_object* l_Lean_Elab_Command_getScope___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
uint8_t l_Lean_Elab_isAbortExceptionId(lean_object*);
lean_object* l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_Lean_Elab_InfoTree_format(lean_object*, lean_object*);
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
lean_object* l_Lean_Parser_parseHeader(lean_object*, lean_object*);
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_Elab_HeaderSyntax_startPos(lean_object*);
lean_object* l_Lean_Elab_processHeaderCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getOptionDecls();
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
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Language_Lean_setOption(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_Lean_reparseOptions(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0 = (const lean_object*)&l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception: "};
static const lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11(lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0(lean_object* v_00_u03b1_1_, lean_object* v_act_2_, lean_object* v_ctx_3_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = lean_apply_2(v_act_2_, v_ctx_3_, lean_box(0));
v___x_6_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0___boxed(lean_object* v_00_u03b1_7_, lean_object* v_act_8_, lean_object* v_ctx_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Language_Lean_instMonadLiftLeanProcessingMLeanProcessingTIO___lam__0(v_00_u03b1_7_, v_act_8_, v_ctx_9_);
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
LEAN_EXPORT lean_object* l_Lean_Language_Lean_setOption(lean_object* v_opts_226_, lean_object* v_decl_227_, lean_object* v_name_228_, lean_object* v_val_229_){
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
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
lean_dec(v_name_228_);
lean_dec_ref(v_opts_226_);
v___x_236_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__2));
v___x_237_ = lean_string_append(v___x_236_, v_val_229_);
lean_dec_ref(v_val_229_);
v___x_238_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__3));
v___x_239_ = lean_string_append(v___x_237_, v___x_238_);
v___x_240_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_240_, 0, v___x_239_);
v___x_241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_241_, 0, v___x_240_);
return v___x_241_;
}
else
{
lean_object* v___x_242_; lean_object* v___x_243_; 
lean_dec_ref(v_val_229_);
v___x_242_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(v_opts_226_, v_name_228_, v___x_233_);
v___x_243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
return v___x_243_;
}
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; 
lean_dec_ref(v_val_229_);
v___x_244_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(v_opts_226_, v_name_228_, v___x_233_);
v___x_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
return v___x_245_;
}
}
case 3:
{
lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_270_; 
v_isSharedCheck_270_ = !lean_is_exclusive(v_defValue_231_);
if (v_isSharedCheck_270_ == 0)
{
lean_object* v_unused_271_; 
v_unused_271_ = lean_ctor_get(v_defValue_231_, 0);
lean_dec(v_unused_271_);
v___x_247_ = v_defValue_231_;
v_isShared_248_ = v_isSharedCheck_270_;
goto v_resetjp_246_;
}
else
{
lean_dec(v_defValue_231_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_270_;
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
lean_object* v_val_253_; lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_261_; 
lean_del_object(v___x_247_);
lean_dec_ref(v_val_229_);
v_val_253_ = lean_ctor_get(v___x_252_, 0);
v_isSharedCheck_261_ = !lean_is_exclusive(v___x_252_);
if (v_isSharedCheck_261_ == 0)
{
v___x_255_ = v___x_252_;
v_isShared_256_ = v_isSharedCheck_261_;
goto v_resetjp_254_;
}
else
{
lean_inc(v_val_253_);
lean_dec(v___x_252_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_261_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
lean_object* v___x_257_; lean_object* v___x_259_; 
v___x_257_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__1(v_opts_226_, v_name_228_, v_val_253_);
if (v_isShared_256_ == 0)
{
lean_ctor_set_tag(v___x_255_, 0);
lean_ctor_set(v___x_255_, 0, v___x_257_);
v___x_259_ = v___x_255_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_257_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
else
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_267_; 
lean_dec(v___x_252_);
lean_dec(v_name_228_);
lean_dec_ref(v_opts_226_);
v___x_262_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__2));
v___x_263_ = lean_string_append(v___x_262_, v_val_229_);
lean_dec_ref(v_val_229_);
v___x_264_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__4));
v___x_265_ = lean_string_append(v___x_263_, v___x_264_);
if (v_isShared_248_ == 0)
{
lean_ctor_set_tag(v___x_247_, 18);
lean_ctor_set(v___x_247_, 0, v___x_265_);
v___x_267_ = v___x_247_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_265_);
v___x_267_ = v_reuseFailAlloc_269_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
lean_object* v___x_268_; 
v___x_268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_268_, 0, v___x_267_);
return v___x_268_;
}
}
}
}
case 0:
{
lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_279_; 
v_isSharedCheck_279_ = !lean_is_exclusive(v_defValue_231_);
if (v_isSharedCheck_279_ == 0)
{
lean_object* v_unused_280_; 
v_unused_280_ = lean_ctor_get(v_defValue_231_, 0);
lean_dec(v_unused_280_);
v___x_273_ = v_defValue_231_;
v_isShared_274_ = v_isSharedCheck_279_;
goto v_resetjp_272_;
}
else
{
lean_dec(v_defValue_231_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_279_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v___x_275_; lean_object* v___x_277_; 
v___x_275_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__2(v_opts_226_, v_name_228_, v_val_229_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 0, v___x_275_);
v___x_277_ = v___x_273_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v___x_275_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
default: 
{
lean_object* v___x_281_; uint8_t v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
lean_dec_ref(v_defValue_231_);
lean_dec_ref(v_val_229_);
lean_dec_ref(v_opts_226_);
v___x_281_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__5));
v___x_282_ = 1;
v___x_283_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_228_, v___x_282_);
v___x_284_ = lean_string_append(v___x_281_, v___x_283_);
lean_dec_ref(v___x_283_);
v___x_285_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__6));
v___x_286_ = lean_string_append(v___x_284_, v___x_285_);
v___x_287_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
v___x_288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
return v___x_288_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_setOption___boxed(lean_object* v_opts_289_, lean_object* v_decl_290_, lean_object* v_name_291_, lean_object* v_val_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_Language_Lean_setOption(v_opts_289_, v_decl_290_, v_name_291_, v_val_292_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_reparseOptions_spec__0(lean_object* v_o_295_, lean_object* v_k_296_, lean_object* v_v_297_){
_start:
{
lean_object* v_map_298_; uint8_t v_hasTrace_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_312_; 
v_map_298_ = lean_ctor_get(v_o_295_, 0);
v_hasTrace_299_ = lean_ctor_get_uint8(v_o_295_, sizeof(void*)*1);
v_isSharedCheck_312_ = !lean_is_exclusive(v_o_295_);
if (v_isSharedCheck_312_ == 0)
{
v___x_301_ = v_o_295_;
v_isShared_302_ = v_isSharedCheck_312_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_map_298_);
lean_dec(v_o_295_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_312_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_303_; 
lean_inc(v_k_296_);
v___x_303_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_296_, v_v_297_, v_map_298_);
if (v_hasTrace_299_ == 0)
{
lean_object* v___x_304_; uint8_t v___x_305_; lean_object* v___x_307_; 
v___x_304_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_305_ = l_Lean_Name_isPrefixOf(v___x_304_, v_k_296_);
lean_dec(v_k_296_);
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 0, v___x_303_);
v___x_307_ = v___x_301_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_303_);
v___x_307_ = v_reuseFailAlloc_308_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_ctor_set_uint8(v___x_307_, sizeof(void*)*1, v___x_305_);
return v___x_307_;
}
}
else
{
lean_object* v___x_310_; 
lean_dec(v_k_296_);
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 0, v___x_303_);
v___x_310_ = v___x_301_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_303_);
lean_ctor_set_uint8(v_reuseFailAlloc_311_, sizeof(void*)*1, v_hasTrace_299_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
return v___x_310_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(lean_object* v_a_319_, lean_object* v_init_320_, lean_object* v_x_321_){
_start:
{
if (!lean_is_scalar(v_x_321_))
{
lean_object* v_k_323_; lean_object* v_v_324_; lean_object* v_l_325_; lean_object* v_r_326_; lean_object* v___x_327_; 
v_k_323_ = lean_ctor_get(v_x_321_, 1);
lean_inc(v_k_323_);
v_v_324_ = lean_ctor_get(v_x_321_, 2);
lean_inc(v_v_324_);
v_l_325_ = lean_ctor_get(v_x_321_, 3);
lean_inc(v_l_325_);
v_r_326_ = lean_ctor_get(v_x_321_, 4);
lean_inc(v_r_326_);
lean_dec_ref_known(v_x_321_, 5);
v___x_327_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(v_a_319_, v_init_320_, v_l_325_);
if (lean_ptr_tag(v___x_327_) == 0)
{
lean_object* v_a_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_376_; 
v_a_328_ = lean_ctor_get(v___x_327_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v___x_327_);
if (v_isSharedCheck_376_ == 0)
{
v___x_330_ = v___x_327_;
v_isShared_331_ = v_isSharedCheck_376_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_a_328_);
lean_dec(v___x_327_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_376_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v_a_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_375_; 
v_a_332_ = lean_ctor_get(v_a_328_, 0);
v_isSharedCheck_375_ = !lean_is_exclusive(v_a_328_);
if (v_isSharedCheck_375_ == 0)
{
v___x_334_ = v_a_328_;
v_isShared_335_ = v_isSharedCheck_375_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_a_332_);
lean_dec(v_a_328_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_375_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_336_ = l_Lean_Name_getRoot(v_k_323_);
v___x_337_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__1));
v___x_338_ = lean_box(0);
v___x_339_ = l_Lean_Name_replacePrefix(v_k_323_, v___x_337_, v___x_338_);
v___x_340_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_319_, v___x_339_);
if (lean_obj_tag(v___x_340_) == 1)
{
lean_dec(v___x_336_);
lean_del_object(v___x_334_);
lean_del_object(v___x_330_);
if (lean_obj_tag(v_v_324_) == 0)
{
lean_object* v_val_341_; lean_object* v_v_342_; lean_object* v___x_343_; 
v_val_341_ = lean_ctor_get(v___x_340_, 0);
lean_inc(v_val_341_);
lean_dec_ref_known(v___x_340_, 1);
v_v_342_ = lean_ctor_get(v_v_324_, 0);
lean_inc_ref(v_v_342_);
lean_dec_ref_known(v_v_324_, 1);
v___x_343_ = l_Lean_Language_Lean_setOption(v_a_332_, v_val_341_, v___x_339_, v_v_342_);
if (lean_ptr_tag(v___x_343_) == 0)
{
lean_object* v_a_344_; 
v_a_344_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_a_344_);
lean_dec_ref_known(v___x_343_, 1);
v_init_320_ = v_a_344_;
v_x_321_ = v_r_326_;
goto _start;
}
else
{
lean_object* v_a_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_353_; 
lean_dec(v_r_326_);
v_a_346_ = lean_ctor_get(v___x_343_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_353_ == 0)
{
v___x_348_ = v___x_343_;
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_a_346_);
lean_dec(v___x_343_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_351_; 
if (v_isShared_349_ == 0)
{
v___x_351_ = v___x_348_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_a_346_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
}
else
{
lean_object* v___x_354_; 
lean_dec_ref_known(v___x_340_, 1);
v___x_354_ = l_Lean_Options_set___at___00Lean_Language_Lean_reparseOptions_spec__0(v_a_332_, v___x_339_, v_v_324_);
v_init_320_ = v___x_354_;
v_x_321_ = v_r_326_;
goto _start;
}
}
else
{
uint8_t v___x_356_; 
lean_dec(v___x_340_);
lean_dec(v_v_324_);
v___x_356_ = lean_name_eq(v___x_336_, v___x_337_);
lean_dec(v___x_336_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; uint8_t v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_369_; 
lean_dec(v_a_332_);
lean_dec(v_r_326_);
v___x_357_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__2));
v___x_358_ = 1;
lean_inc(v___x_339_);
v___x_359_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_339_, v___x_358_);
v___x_360_ = lean_string_append(v___x_357_, v___x_359_);
lean_dec_ref(v___x_359_);
v___x_361_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__3));
v___x_362_ = lean_string_append(v___x_360_, v___x_361_);
v___x_363_ = l_Lean_Name_append(v___x_337_, v___x_339_);
v___x_364_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_363_, v___x_358_);
v___x_365_ = lean_string_append(v___x_362_, v___x_364_);
lean_dec_ref(v___x_364_);
v___x_366_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__4));
v___x_367_ = lean_string_append(v___x_365_, v___x_366_);
if (v_isShared_335_ == 0)
{
lean_ctor_set_tag(v___x_334_, 18);
lean_ctor_set(v___x_334_, 0, v___x_367_);
v___x_369_ = v___x_334_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_367_);
v___x_369_ = v_reuseFailAlloc_373_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
lean_object* v___x_371_; 
if (v_isShared_331_ == 0)
{
lean_ctor_set_tag(v___x_330_, 1);
lean_ctor_set(v___x_330_, 0, v___x_369_);
v___x_371_ = v___x_330_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_369_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
}
else
{
lean_dec(v___x_339_);
lean_del_object(v___x_334_);
lean_del_object(v___x_330_);
v_init_320_ = v_a_332_;
v_x_321_ = v_r_326_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_r_326_);
lean_dec(v_v_324_);
lean_dec(v_k_323_);
return v___x_327_;
}
}
else
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_377_, 0, v_init_320_);
v___x_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
return v___x_378_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___boxed(lean_object* v_a_379_, lean_object* v_init_380_, lean_object* v_x_381_, lean_object* v___y_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(v_a_379_, v_init_380_, v_x_381_);
lean_dec(v_a_379_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_reparseOptions(lean_object* v_opts_384_){
_start:
{
lean_object* v_opts_x27_386_; lean_object* v___x_387_; 
v_opts_x27_386_ = l_Lean_Options_empty;
v___x_387_ = l_Lean_getOptionDecls();
if (lean_ptr_tag(v___x_387_) == 0)
{
lean_object* v_a_388_; lean_object* v_map_389_; lean_object* v___x_390_; 
v_a_388_ = lean_ctor_get(v___x_387_, 0);
lean_inc(v_a_388_);
lean_dec_ref_known(v___x_387_, 1);
v_map_389_ = lean_ctor_get(v_opts_384_, 0);
lean_inc(v_map_389_);
lean_dec_ref(v_opts_384_);
v___x_390_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(v_a_388_, v_opts_x27_386_, v_map_389_);
lean_dec(v_a_388_);
if (lean_ptr_tag(v___x_390_) == 0)
{
lean_object* v_a_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_399_; 
v_a_391_ = lean_ctor_get(v___x_390_, 0);
v_isSharedCheck_399_ = !lean_is_exclusive(v___x_390_);
if (v_isSharedCheck_399_ == 0)
{
v___x_393_ = v___x_390_;
v_isShared_394_ = v_isSharedCheck_399_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_a_391_);
lean_dec(v___x_390_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_399_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v_a_395_; lean_object* v___x_397_; 
v_a_395_ = lean_ctor_get(v_a_391_, 0);
lean_inc(v_a_395_);
lean_dec(v_a_391_);
if (v_isShared_394_ == 0)
{
lean_ctor_set(v___x_393_, 0, v_a_395_);
v___x_397_ = v___x_393_;
goto v_reusejp_396_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_a_395_);
v___x_397_ = v_reuseFailAlloc_398_;
goto v_reusejp_396_;
}
v_reusejp_396_:
{
return v___x_397_;
}
}
}
else
{
lean_object* v_a_400_; lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_407_; 
v_a_400_ = lean_ctor_get(v___x_390_, 0);
v_isSharedCheck_407_ = !lean_is_exclusive(v___x_390_);
if (v_isSharedCheck_407_ == 0)
{
v___x_402_ = v___x_390_;
v_isShared_403_ = v_isSharedCheck_407_;
goto v_resetjp_401_;
}
else
{
lean_inc(v_a_400_);
lean_dec(v___x_390_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_407_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
lean_object* v___x_405_; 
if (v_isShared_403_ == 0)
{
v___x_405_ = v___x_402_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v_a_400_);
v___x_405_ = v_reuseFailAlloc_406_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
return v___x_405_;
}
}
}
}
else
{
lean_object* v_a_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_415_; 
lean_dec_ref(v_opts_384_);
v_a_408_ = lean_ctor_get(v___x_387_, 0);
v_isSharedCheck_415_ = !lean_is_exclusive(v___x_387_);
if (v_isSharedCheck_415_ == 0)
{
v___x_410_ = v___x_387_;
v_isShared_411_ = v_isSharedCheck_415_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_a_408_);
lean_dec(v___x_387_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_415_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v___x_413_; 
if (v_isShared_411_ == 0)
{
v___x_413_ = v___x_410_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_414_; 
v_reuseFailAlloc_414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_414_, 0, v_a_408_);
v___x_413_ = v_reuseFailAlloc_414_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
return v___x_413_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_reparseOptions___boxed(lean_object* v_opts_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l_Lean_Language_Lean_reparseOptions(v_opts_416_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(lean_object* v_stx_427_){
_start:
{
lean_object* v_stx_429_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; uint8_t v___x_435_; 
v___x_432_ = lean_unsigned_to_nat(0u);
v___x_433_ = l_Lean_Syntax_getArg(v_stx_427_, v___x_432_);
v___x_434_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3));
v___x_435_ = l_Lean_Syntax_isOfKind(v___x_433_, v___x_434_);
if (v___x_435_ == 0)
{
v_stx_429_ = v_stx_427_;
goto v___jp_428_;
}
else
{
lean_object* v___x_436_; lean_object* v_stx_437_; 
v___x_436_ = lean_unsigned_to_nat(1u);
v_stx_437_ = l_Lean_Syntax_getArg(v_stx_427_, v___x_436_);
lean_dec(v_stx_427_);
v_stx_429_ = v_stx_437_;
goto v___jp_428_;
}
v___jp_428_:
{
uint8_t v___x_430_; lean_object* v___x_431_; 
v___x_430_ = 0;
v___x_431_ = l_Lean_Syntax_getPos_x3f(v_stx_429_, v___x_430_);
lean_dec(v_stx_429_);
return v___x_431_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(lean_object* v_name_438_, lean_object* v_decl_439_, lean_object* v_ref_440_){
_start:
{
lean_object* v_defValue_442_; lean_object* v_descr_443_; lean_object* v_deprecation_x3f_444_; lean_object* v___x_445_; uint8_t v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v_defValue_442_ = lean_ctor_get(v_decl_439_, 0);
v_descr_443_ = lean_ctor_get(v_decl_439_, 1);
v_deprecation_x3f_444_ = lean_ctor_get(v_decl_439_, 2);
v___x_445_ = lean_alloc_ctor(1, 0, 1);
v___x_446_ = lean_unbox(v_defValue_442_);
lean_ctor_set_uint8(v___x_445_, 0, v___x_446_);
lean_inc(v_deprecation_x3f_444_);
lean_inc_ref(v_descr_443_);
lean_inc_n(v_name_438_, 2);
v___x_447_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_447_, 0, v_name_438_);
lean_ctor_set(v___x_447_, 1, v_ref_440_);
lean_ctor_set(v___x_447_, 2, v___x_445_);
lean_ctor_set(v___x_447_, 3, v_descr_443_);
lean_ctor_set(v___x_447_, 4, v_deprecation_x3f_444_);
v___x_448_ = lean_register_option(v_name_438_, v___x_447_);
if (lean_ptr_tag(v___x_448_) == 0)
{
lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_456_; 
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_448_);
if (v_isSharedCheck_456_ == 0)
{
lean_object* v_unused_457_; 
v_unused_457_ = lean_ctor_get(v___x_448_, 0);
lean_dec(v_unused_457_);
v___x_450_ = v___x_448_;
v_isShared_451_ = v_isSharedCheck_456_;
goto v_resetjp_449_;
}
else
{
lean_dec(v___x_448_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_456_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___x_452_; lean_object* v___x_454_; 
lean_inc(v_defValue_442_);
v___x_452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_452_, 0, v_name_438_);
lean_ctor_set(v___x_452_, 1, v_defValue_442_);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 0, v___x_452_);
v___x_454_ = v___x_450_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_452_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
return v___x_454_;
}
}
}
else
{
lean_object* v_a_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_465_; 
lean_dec(v_name_438_);
v_a_458_ = lean_ctor_get(v___x_448_, 0);
v_isSharedCheck_465_ = !lean_is_exclusive(v___x_448_);
if (v_isSharedCheck_465_ == 0)
{
v___x_460_ = v___x_448_;
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_a_458_);
lean_dec(v___x_448_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_463_; 
if (v_isShared_461_ == 0)
{
v___x_463_ = v___x_460_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_a_458_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_466_, lean_object* v_decl_467_, lean_object* v_ref_468_, lean_object* v_a_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(v_name_466_, v_decl_467_, v_ref_468_);
lean_dec_ref(v_decl_467_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_488_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__2_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_));
v___x_489_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__4_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_));
v___x_490_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_));
v___x_491_ = l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(v___x_488_, v___x_489_, v___x_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4____boxed(lean_object* v_a_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_();
return v_res_493_;
}
}
static lean_object* _init_l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3(void){
_start:
{
lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_499_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__2));
v___x_500_ = l_Lean_Array_toPArray_x27___redArg(v___x_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0(lean_object* v_a_501_, lean_object* v_a_502_){
_start:
{
if (!lean_is_scalar(v_a_501_))
{
lean_object* v_head_504_; lean_object* v_tail_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_518_; 
v_head_504_ = lean_ctor_get(v_a_501_, 0);
v_tail_505_ = lean_ctor_get(v_a_501_, 1);
v_isSharedCheck_518_ = !lean_is_exclusive(v_a_501_);
if (v_isSharedCheck_518_ == 0)
{
v___x_507_ = v_a_501_;
v_isShared_508_ = v_isSharedCheck_518_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_tail_505_);
lean_inc(v_head_504_);
lean_dec(v_a_501_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_518_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_515_; 
v___x_509_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__1));
v___x_510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
lean_ctor_set(v___x_510_, 1, v_head_504_);
v___x_511_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
v___x_512_ = lean_obj_once(&l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3, &l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3_once, _init_l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3);
v___x_513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_513_, 0, v___x_511_);
lean_ctor_set(v___x_513_, 1, v___x_512_);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 1, v_a_502_);
lean_ctor_set(v___x_507_, 0, v___x_513_);
v___x_515_ = v___x_507_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_513_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v_a_502_);
v___x_515_ = v_reuseFailAlloc_517_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
v_a_501_ = v_tail_505_;
v_a_502_ = v___x_515_;
goto _start;
}
}
}
else
{
lean_object* v___x_503_; 
v___x_503_ = l_List_reverse___redArg(v_a_502_);
return v___x_503_;
}
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0(void){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_519_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1(void){
_start:
{
lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_520_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
return v___x_521_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2(void){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_522_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1);
v___x_523_ = lean_unsigned_to_nat(0u);
v___x_524_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
lean_ctor_set(v___x_524_, 2, v___x_523_);
lean_ctor_set(v___x_524_, 3, v___x_523_);
lean_ctor_set(v___x_524_, 4, v___x_522_);
lean_ctor_set(v___x_524_, 5, v___x_522_);
lean_ctor_set(v___x_524_, 6, v___x_522_);
lean_ctor_set(v___x_524_, 7, v___x_522_);
lean_ctor_set(v___x_524_, 8, v___x_522_);
lean_ctor_set(v___x_524_, 9, v___x_522_);
lean_ctor_set(v___x_524_, 10, v___x_522_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(lean_object* v_env_534_, lean_object* v_fileMap_535_, lean_object* v_stx_536_){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_537_ = lean_box(0);
v___x_538_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2);
v___x_539_ = l_Lean_Options_empty;
v___x_540_ = lean_box(0);
v___x_541_ = lean_box(0);
v___x_542_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__5));
v___x_543_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_543_, 0, v_env_534_);
lean_ctor_set(v___x_543_, 1, v___x_537_);
lean_ctor_set(v___x_543_, 2, v_fileMap_535_);
lean_ctor_set(v___x_543_, 3, v___x_538_);
lean_ctor_set(v___x_543_, 4, v___x_539_);
lean_ctor_set(v___x_543_, 5, v___x_540_);
lean_ctor_set(v___x_543_, 6, v___x_541_);
lean_ctor_set(v___x_543_, 7, v___x_542_);
v___x_544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_544_, 0, v___x_543_);
v___x_545_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__7));
lean_inc(v_stx_536_);
v___x_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_546_, 0, v___x_545_);
lean_ctor_set(v___x_546_, 1, v_stx_536_);
v___x_547_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
v___x_548_ = lean_unsigned_to_nat(2u);
v___x_549_ = l_Lean_Syntax_getArg(v_stx_536_, v___x_548_);
lean_dec(v_stx_536_);
v___x_550_ = l_Lean_Syntax_getArgs(v___x_549_);
lean_dec(v___x_549_);
v___x_551_ = lean_array_to_list(v___x_550_);
v___x_552_ = l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0(v___x_551_, v___x_541_);
v___x_553_ = l_Lean_List_toPArray_x27___redArg(v___x_552_);
v___x_554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_554_, 0, v___x_547_);
lean_ctor_set(v___x_554_, 1, v___x_553_);
v___x_555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_555_, 0, v___x_544_);
lean_ctor_set(v___x_555_, 1, v___x_554_);
return v___x_555_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_556_ = lean_unsigned_to_nat(32u);
v___x_557_ = lean_mk_empty_array_with_capacity(v___x_556_);
v___x_558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
return v___x_558_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_559_ = ((size_t)5ULL);
v___x_560_ = lean_unsigned_to_nat(0u);
v___x_561_ = lean_unsigned_to_nat(32u);
v___x_562_ = lean_mk_empty_array_with_capacity(v___x_561_);
v___x_563_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0);
v___x_564_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_564_, 0, v___x_563_);
lean_ctor_set(v___x_564_, 1, v___x_562_);
lean_ctor_set(v___x_564_, 2, v___x_560_);
lean_ctor_set(v___x_564_, 3, v___x_560_);
lean_ctor_set_usize(v___x_564_, 4, v___x_559_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(lean_object* v___y_565_){
_start:
{
lean_object* v___x_567_; lean_object* v_infoState_568_; lean_object* v_trees_569_; lean_object* v___x_570_; lean_object* v_infoState_571_; lean_object* v_env_572_; lean_object* v_messages_573_; lean_object* v_scopes_574_; lean_object* v_usedQuotCtxts_575_; lean_object* v_nextMacroScope_576_; lean_object* v_maxRecDepth_577_; lean_object* v_ngen_578_; lean_object* v_auxDeclNGen_579_; lean_object* v_traceState_580_; lean_object* v_snapshotTasks_581_; lean_object* v_prevLinterStates_582_; lean_object* v_codeQualityEntryTasks_583_; lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_604_; 
v___x_567_ = lean_st_ref_get(v___y_565_);
v_infoState_568_ = lean_ctor_get(v___x_567_, 8);
lean_inc_ref(v_infoState_568_);
lean_dec(v___x_567_);
v_trees_569_ = lean_ctor_get(v_infoState_568_, 2);
lean_inc_ref(v_trees_569_);
lean_dec_ref(v_infoState_568_);
v___x_570_ = lean_st_ref_take(v___y_565_);
v_infoState_571_ = lean_ctor_get(v___x_570_, 8);
v_env_572_ = lean_ctor_get(v___x_570_, 0);
v_messages_573_ = lean_ctor_get(v___x_570_, 1);
v_scopes_574_ = lean_ctor_get(v___x_570_, 2);
v_usedQuotCtxts_575_ = lean_ctor_get(v___x_570_, 3);
v_nextMacroScope_576_ = lean_ctor_get(v___x_570_, 4);
v_maxRecDepth_577_ = lean_ctor_get(v___x_570_, 5);
v_ngen_578_ = lean_ctor_get(v___x_570_, 6);
v_auxDeclNGen_579_ = lean_ctor_get(v___x_570_, 7);
v_traceState_580_ = lean_ctor_get(v___x_570_, 9);
v_snapshotTasks_581_ = lean_ctor_get(v___x_570_, 10);
v_prevLinterStates_582_ = lean_ctor_get(v___x_570_, 11);
v_codeQualityEntryTasks_583_ = lean_ctor_get(v___x_570_, 12);
v_isSharedCheck_604_ = !lean_is_exclusive(v___x_570_);
if (v_isSharedCheck_604_ == 0)
{
v___x_585_ = v___x_570_;
v_isShared_586_ = v_isSharedCheck_604_;
goto v_resetjp_584_;
}
else
{
lean_inc(v_codeQualityEntryTasks_583_);
lean_inc(v_prevLinterStates_582_);
lean_inc(v_snapshotTasks_581_);
lean_inc(v_traceState_580_);
lean_inc(v_infoState_571_);
lean_inc(v_auxDeclNGen_579_);
lean_inc(v_ngen_578_);
lean_inc(v_maxRecDepth_577_);
lean_inc(v_nextMacroScope_576_);
lean_inc(v_usedQuotCtxts_575_);
lean_inc(v_scopes_574_);
lean_inc(v_messages_573_);
lean_inc(v_env_572_);
lean_dec(v___x_570_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_604_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
uint8_t v_enabled_587_; lean_object* v_assignment_588_; lean_object* v_lazyAssignment_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_602_; 
v_enabled_587_ = lean_ctor_get_uint8(v_infoState_571_, sizeof(void*)*3);
v_assignment_588_ = lean_ctor_get(v_infoState_571_, 0);
v_lazyAssignment_589_ = lean_ctor_get(v_infoState_571_, 1);
v_isSharedCheck_602_ = !lean_is_exclusive(v_infoState_571_);
if (v_isSharedCheck_602_ == 0)
{
lean_object* v_unused_603_; 
v_unused_603_ = lean_ctor_get(v_infoState_571_, 2);
lean_dec(v_unused_603_);
v___x_591_ = v_infoState_571_;
v_isShared_592_ = v_isSharedCheck_602_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_lazyAssignment_589_);
lean_inc(v_assignment_588_);
lean_dec(v_infoState_571_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_602_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
lean_object* v___x_593_; lean_object* v___x_595_; 
v___x_593_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1);
if (v_isShared_592_ == 0)
{
lean_ctor_set(v___x_591_, 2, v___x_593_);
v___x_595_ = v___x_591_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v_assignment_588_);
lean_ctor_set(v_reuseFailAlloc_601_, 1, v_lazyAssignment_589_);
lean_ctor_set(v_reuseFailAlloc_601_, 2, v___x_593_);
lean_ctor_set_uint8(v_reuseFailAlloc_601_, sizeof(void*)*3, v_enabled_587_);
v___x_595_ = v_reuseFailAlloc_601_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
lean_object* v___x_597_; 
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 8, v___x_595_);
v___x_597_ = v___x_585_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v_env_572_);
lean_ctor_set(v_reuseFailAlloc_600_, 1, v_messages_573_);
lean_ctor_set(v_reuseFailAlloc_600_, 2, v_scopes_574_);
lean_ctor_set(v_reuseFailAlloc_600_, 3, v_usedQuotCtxts_575_);
lean_ctor_set(v_reuseFailAlloc_600_, 4, v_nextMacroScope_576_);
lean_ctor_set(v_reuseFailAlloc_600_, 5, v_maxRecDepth_577_);
lean_ctor_set(v_reuseFailAlloc_600_, 6, v_ngen_578_);
lean_ctor_set(v_reuseFailAlloc_600_, 7, v_auxDeclNGen_579_);
lean_ctor_set(v_reuseFailAlloc_600_, 8, v___x_595_);
lean_ctor_set(v_reuseFailAlloc_600_, 9, v_traceState_580_);
lean_ctor_set(v_reuseFailAlloc_600_, 10, v_snapshotTasks_581_);
lean_ctor_set(v_reuseFailAlloc_600_, 11, v_prevLinterStates_582_);
lean_ctor_set(v_reuseFailAlloc_600_, 12, v_codeQualityEntryTasks_583_);
v___x_597_ = v_reuseFailAlloc_600_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_598_ = lean_st_ref_put(v___y_565_, v___x_597_);
v___x_599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_599_, 0, v_trees_569_);
return v___x_599_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___boxed(lean_object* v___y_605_, lean_object* v___y_606_){
_start:
{
lean_object* v_res_607_; 
v_res_607_ = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(v___y_605_);
lean_dec(v___y_605_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0(lean_object* v___y_608_, lean_object* v___y_609_){
_start:
{
lean_object* v___x_611_; 
v___x_611_ = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(v___y_609_);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___boxed(lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0(v___y_612_, v___y_613_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
return v_res_615_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(lean_object* v_opts_616_, lean_object* v_opt_617_){
_start:
{
lean_object* v_name_618_; lean_object* v_defValue_619_; lean_object* v_map_620_; lean_object* v___x_621_; 
v_name_618_ = lean_ctor_get(v_opt_617_, 0);
v_defValue_619_ = lean_ctor_get(v_opt_617_, 1);
v_map_620_ = lean_ctor_get(v_opts_616_, 0);
v___x_621_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_620_, v_name_618_);
if (!lean_is_scalar(v___x_621_))
{
lean_object* v_val_623_; 
v_val_623_ = lean_ctor_get(v___x_621_, 0);
lean_inc(v_val_623_);
lean_dec_ref_known(v___x_621_, 1);
if (lean_obj_tag(v_val_623_) == 1)
{
uint8_t v_v_624_; 
v_v_624_ = lean_ctor_get_uint8(v_val_623_, 0);
lean_dec_ref_known(v_val_623_, 0);
return v_v_624_;
}
else
{
uint8_t v___x_625_; 
lean_dec(v_val_623_);
v___x_625_ = lean_unbox(v_defValue_619_);
return v___x_625_;
}
}
else
{
uint8_t v___x_622_; 
v___x_622_ = lean_unbox(v_defValue_619_);
return v___x_622_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1___boxed(lean_object* v_opts_626_, lean_object* v_opt_627_){
_start:
{
uint8_t v_res_628_; lean_object* v_r_629_; 
v_res_628_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_626_, v_opt_627_);
lean_dec_ref(v_opt_627_);
lean_dec_ref(v_opts_626_);
v_r_629_ = lean_box(v_res_628_);
return v_r_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0(lean_object* v_val_632_, lean_object* v___y_633_){
_start:
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_634_ = l_Lean_Language_Snapshot_transform(v_val_632_, v___y_633_);
v___x_635_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
v___x_636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_634_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___boxed(lean_object* v_val_637_, lean_object* v___y_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0(v_val_637_, v___y_638_);
lean_dec_ref(v___y_638_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4(lean_object* v_inst_640_, lean_object* v_val_641_){
_start:
{
lean_object* v___f_642_; lean_object* v___x_643_; lean_object* v___x_644_; 
lean_inc_ref(v_val_641_);
v___f_642_ = lean_alloc_closure((void*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___boxed), 2, 1);
lean_closure_set(v___f_642_, 0, v_val_641_);
v___x_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_643_, 0, v_inst_640_);
lean_ctor_set(v___x_643_, 1, v_val_641_);
v___x_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_644_, 0, v___x_643_);
lean_ctor_set(v___x_644_, 1, v___f_642_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0(lean_object* v_stx_645_, lean_object* v_revCmds_646_, lean_object* v___y_647_, lean_object* v___y_648_){
_start:
{
lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_650_ = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(v___y_648_);
lean_dec_ref(v___x_650_);
lean_inc(v_stx_645_);
v___x_651_ = l_Lean_Elab_Command_elabCommandTopLevel(v_stx_645_, v___y_647_, v___y_648_);
if (lean_ptr_tag(v___x_651_) == 0)
{
lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_663_; 
v_isSharedCheck_663_ = !lean_is_exclusive(v___x_651_);
if (v_isSharedCheck_663_ == 0)
{
lean_object* v_unused_664_; 
v_unused_664_ = lean_ctor_get(v___x_651_, 0);
lean_dec(v_unused_664_);
v___x_653_ = v___x_651_;
v_isShared_654_ = v_isSharedCheck_663_;
goto v_resetjp_652_;
}
else
{
lean_dec(v___x_651_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_663_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
uint8_t v___x_655_; 
v___x_655_ = l_Lean_Parser_isTerminalCommand(v_stx_645_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; lean_object* v___x_658_; 
lean_dec(v_revCmds_646_);
v___x_656_ = lean_box(0);
if (v_isShared_654_ == 0)
{
lean_ctor_set(v___x_653_, 0, v___x_656_);
v___x_658_ = v___x_653_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v___x_656_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
return v___x_658_;
}
}
else
{
lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; 
lean_del_object(v___x_653_);
v___x_660_ = l_List_reverse___redArg(v_revCmds_646_);
v___x_661_ = lean_array_mk(v___x_660_);
v___x_662_ = l_Lean_Elab_Command_runModuleLintersAsync(v___x_661_, v___y_647_, v___y_648_);
return v___x_662_;
}
}
}
else
{
lean_dec(v_revCmds_646_);
lean_dec(v_stx_645_);
return v___x_651_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0___boxed(lean_object* v_stx_665_, lean_object* v_revCmds_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0(v_stx_665_, v_revCmds_666_, v___y_667_, v___y_668_);
lean_dec(v___y_668_);
lean_dec_ref(v___y_667_);
return v_res_670_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_671_ = lean_unsigned_to_nat(32u);
v___x_672_ = lean_mk_empty_array_with_capacity(v___x_671_);
v___x_673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_673_, 0, v___x_672_);
return v___x_673_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1(void){
_start:
{
size_t v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_674_ = ((size_t)5ULL);
v___x_675_ = lean_unsigned_to_nat(0u);
v___x_676_ = lean_unsigned_to_nat(32u);
v___x_677_ = lean_mk_empty_array_with_capacity(v___x_676_);
v___x_678_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0);
v___x_679_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_679_, 0, v___x_678_);
lean_ctor_set(v___x_679_, 1, v___x_677_);
lean_ctor_set(v___x_679_, 2, v___x_675_);
lean_ctor_set(v___x_679_, 3, v___x_675_);
lean_ctor_set_usize(v___x_679_, 4, v___x_674_);
return v___x_679_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_680_ = lean_box(1);
v___x_681_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1);
v___x_682_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1);
v___x_683_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_683_, 0, v___x_682_);
lean_ctor_set(v___x_683_, 1, v___x_681_);
lean_ctor_set(v___x_683_, 2, v___x_680_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(lean_object* v_msgData_684_, lean_object* v___y_685_){
_start:
{
lean_object* v___x_687_; lean_object* v_env_688_; uint8_t v___x_689_; lean_object* v_env_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v_scopes_693_; lean_object* v___x_694_; lean_object* v_opts_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_687_ = lean_st_ref_get(v___y_685_);
v_env_688_ = lean_ctor_get(v___x_687_, 0);
lean_inc_ref(v_env_688_);
lean_dec(v___x_687_);
v___x_689_ = 0;
v_env_690_ = l_Lean_Environment_setRecordingDeps(v_env_688_, v___x_689_);
v___x_691_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_692_ = lean_st_ref_get(v___y_685_);
v_scopes_693_ = lean_ctor_get(v___x_692_, 2);
lean_inc(v_scopes_693_);
lean_dec(v___x_692_);
v___x_694_ = l_List_head_x21___redArg(v___x_691_, v_scopes_693_);
lean_dec(v_scopes_693_);
v_opts_695_ = lean_ctor_get(v___x_694_, 1);
lean_inc_ref(v_opts_695_);
lean_dec(v___x_694_);
v___x_696_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2);
v___x_697_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2);
v___x_698_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_698_, 0, v_env_690_);
lean_ctor_set(v___x_698_, 1, v___x_696_);
lean_ctor_set(v___x_698_, 2, v___x_697_);
lean_ctor_set(v___x_698_, 3, v_opts_695_);
v___x_699_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_699_, 0, v___x_698_);
lean_ctor_set(v___x_699_, 1, v_msgData_684_);
v___x_700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_700_, 0, v___x_699_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___boxed(lean_object* v_msgData_701_, lean_object* v___y_702_, lean_object* v___y_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(v_msgData_701_, v___y_702_);
lean_dec(v___y_702_);
return v_res_704_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0(uint8_t v_suppressElabErrors_705_, lean_object* v_x_706_){
_start:
{
if (lean_obj_tag(v_x_706_) == 1)
{
lean_object* v_pre_707_; 
v_pre_707_ = lean_ctor_get(v_x_706_, 0);
if (lean_obj_tag(v_pre_707_) == 0)
{
lean_object* v_str_708_; lean_object* v___x_709_; uint8_t v___x_710_; 
v_str_708_ = lean_ctor_get(v_x_706_, 1);
v___x_709_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__0));
v___x_710_ = lean_string_dec_eq(v_str_708_, v___x_709_);
if (v___x_710_ == 0)
{
return v___x_710_;
}
else
{
return v_suppressElabErrors_705_;
}
}
else
{
uint8_t v___x_711_; 
v___x_711_ = 0;
return v___x_711_;
}
}
else
{
uint8_t v___x_712_; 
v___x_712_ = 0;
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0___boxed(lean_object* v_suppressElabErrors_713_, lean_object* v_x_714_){
_start:
{
uint8_t v_suppressElabErrors_boxed_715_; uint8_t v_res_716_; lean_object* v_r_717_; 
v_suppressElabErrors_boxed_715_ = lean_unbox(v_suppressElabErrors_713_);
v_res_716_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0(v_suppressElabErrors_boxed_715_, v_x_714_);
lean_dec(v_x_714_);
v_r_717_ = lean_box(v_res_716_);
return v_r_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(lean_object* v_ref_719_, lean_object* v_msgData_720_, uint8_t v_severity_721_, uint8_t v_isSilent_722_, lean_object* v___y_723_, lean_object* v___y_724_){
_start:
{
lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___y_729_; lean_object* v___y_730_; uint8_t v___y_731_; lean_object* v___y_732_; uint8_t v___y_733_; lean_object* v___y_734_; lean_object* v___y_792_; uint8_t v___y_793_; uint8_t v___y_794_; lean_object* v___y_795_; lean_object* v___y_818_; uint8_t v___y_819_; uint8_t v___y_820_; lean_object* v___y_821_; uint8_t v___y_825_; uint8_t v___y_826_; uint8_t v___x_841_; uint8_t v___y_843_; uint8_t v___x_853_; 
v___x_841_ = 2;
v___x_853_ = l_Lean_instBEqMessageSeverity_beq(v_severity_721_, v___x_841_);
if (v___x_853_ == 0)
{
v___y_843_ = v___x_853_;
goto v___jp_842_;
}
else
{
uint8_t v___x_854_; 
lean_inc_ref(v_msgData_720_);
v___x_854_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_720_);
if (v___x_854_ == 0)
{
v___y_843_ = v___x_854_;
goto v___jp_842_;
}
else
{
lean_object* v___x_855_; lean_object* v___x_856_; 
lean_dec_ref(v_msgData_720_);
v___x_855_ = lean_box(0);
v___x_856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_856_, 0, v___x_855_);
return v___x_856_;
}
}
v___jp_726_:
{
lean_object* v___x_735_; 
v___x_735_ = l_Lean_Elab_Command_getScope___redArg(v___y_734_);
if (lean_ptr_tag(v___x_735_) == 0)
{
lean_object* v_a_736_; lean_object* v_currNamespace_737_; lean_object* v___x_738_; 
v_a_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc(v_a_736_);
lean_dec_ref_known(v___x_735_, 1);
v_currNamespace_737_ = lean_ctor_get(v_a_736_, 2);
lean_inc(v_currNamespace_737_);
lean_dec(v_a_736_);
v___x_738_ = l_Lean_Elab_Command_getScope___redArg(v___y_734_);
if (lean_ptr_tag(v___x_738_) == 0)
{
lean_object* v_a_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_774_; 
v_a_739_ = lean_ctor_get(v___x_738_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_738_);
if (v_isSharedCheck_774_ == 0)
{
v___x_741_ = v___x_738_;
v_isShared_742_ = v_isSharedCheck_774_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_a_739_);
lean_dec(v___x_738_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_774_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v_openDecls_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v_env_748_; lean_object* v_messages_749_; lean_object* v_scopes_750_; lean_object* v_usedQuotCtxts_751_; lean_object* v_nextMacroScope_752_; lean_object* v_maxRecDepth_753_; lean_object* v_ngen_754_; lean_object* v_auxDeclNGen_755_; lean_object* v_infoState_756_; lean_object* v_traceState_757_; lean_object* v_snapshotTasks_758_; lean_object* v_prevLinterStates_759_; lean_object* v_codeQualityEntryTasks_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_773_; 
v_openDecls_743_ = lean_ctor_get(v_a_739_, 3);
lean_inc(v_openDecls_743_);
lean_dec(v_a_739_);
v___x_744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_744_, 0, v_currNamespace_737_);
lean_ctor_set(v___x_744_, 1, v_openDecls_743_);
v___x_745_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_744_);
lean_ctor_set(v___x_745_, 1, v___y_729_);
lean_inc_ref(v___y_728_);
lean_inc_ref(v___y_727_);
v___x_746_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_746_, 0, v___y_727_);
lean_ctor_set(v___x_746_, 1, v___y_732_);
lean_ctor_set(v___x_746_, 2, v___y_730_);
lean_ctor_set(v___x_746_, 3, v___y_728_);
lean_ctor_set(v___x_746_, 4, v___x_745_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*5, v___y_731_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*5 + 1, v___y_733_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*5 + 2, v_isSilent_722_);
v___x_747_ = lean_st_ref_take(v___y_734_);
v_env_748_ = lean_ctor_get(v___x_747_, 0);
v_messages_749_ = lean_ctor_get(v___x_747_, 1);
v_scopes_750_ = lean_ctor_get(v___x_747_, 2);
v_usedQuotCtxts_751_ = lean_ctor_get(v___x_747_, 3);
v_nextMacroScope_752_ = lean_ctor_get(v___x_747_, 4);
v_maxRecDepth_753_ = lean_ctor_get(v___x_747_, 5);
v_ngen_754_ = lean_ctor_get(v___x_747_, 6);
v_auxDeclNGen_755_ = lean_ctor_get(v___x_747_, 7);
v_infoState_756_ = lean_ctor_get(v___x_747_, 8);
v_traceState_757_ = lean_ctor_get(v___x_747_, 9);
v_snapshotTasks_758_ = lean_ctor_get(v___x_747_, 10);
v_prevLinterStates_759_ = lean_ctor_get(v___x_747_, 11);
v_codeQualityEntryTasks_760_ = lean_ctor_get(v___x_747_, 12);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_747_);
if (v_isSharedCheck_773_ == 0)
{
v___x_762_ = v___x_747_;
v_isShared_763_ = v_isSharedCheck_773_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_codeQualityEntryTasks_760_);
lean_inc(v_prevLinterStates_759_);
lean_inc(v_snapshotTasks_758_);
lean_inc(v_traceState_757_);
lean_inc(v_infoState_756_);
lean_inc(v_auxDeclNGen_755_);
lean_inc(v_ngen_754_);
lean_inc(v_maxRecDepth_753_);
lean_inc(v_nextMacroScope_752_);
lean_inc(v_usedQuotCtxts_751_);
lean_inc(v_scopes_750_);
lean_inc(v_messages_749_);
lean_inc(v_env_748_);
lean_dec(v___x_747_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_773_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_767_; 
v___x_764_ = lean_box(0);
v___x_765_ = l_Lean_MessageLog_add(v___x_746_, v_messages_749_);
if (v_isShared_763_ == 0)
{
lean_ctor_set(v___x_762_, 1, v___x_765_);
v___x_767_ = v___x_762_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_env_748_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v___x_765_);
lean_ctor_set(v_reuseFailAlloc_772_, 2, v_scopes_750_);
lean_ctor_set(v_reuseFailAlloc_772_, 3, v_usedQuotCtxts_751_);
lean_ctor_set(v_reuseFailAlloc_772_, 4, v_nextMacroScope_752_);
lean_ctor_set(v_reuseFailAlloc_772_, 5, v_maxRecDepth_753_);
lean_ctor_set(v_reuseFailAlloc_772_, 6, v_ngen_754_);
lean_ctor_set(v_reuseFailAlloc_772_, 7, v_auxDeclNGen_755_);
lean_ctor_set(v_reuseFailAlloc_772_, 8, v_infoState_756_);
lean_ctor_set(v_reuseFailAlloc_772_, 9, v_traceState_757_);
lean_ctor_set(v_reuseFailAlloc_772_, 10, v_snapshotTasks_758_);
lean_ctor_set(v_reuseFailAlloc_772_, 11, v_prevLinterStates_759_);
lean_ctor_set(v_reuseFailAlloc_772_, 12, v_codeQualityEntryTasks_760_);
v___x_767_ = v_reuseFailAlloc_772_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
lean_object* v___x_768_; lean_object* v___x_770_; 
v___x_768_ = lean_st_ref_put(v___y_734_, v___x_767_);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 0, v___x_764_);
v___x_770_ = v___x_741_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___x_764_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
}
}
else
{
lean_object* v_a_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_782_; 
lean_dec(v_currNamespace_737_);
lean_dec_ref(v___y_732_);
lean_dec(v___y_730_);
lean_dec_ref(v___y_729_);
v_a_775_ = lean_ctor_get(v___x_738_, 0);
v_isSharedCheck_782_ = !lean_is_exclusive(v___x_738_);
if (v_isSharedCheck_782_ == 0)
{
v___x_777_ = v___x_738_;
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_a_775_);
lean_dec(v___x_738_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_780_; 
if (v_isShared_778_ == 0)
{
v___x_780_ = v___x_777_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_a_775_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
}
}
else
{
lean_object* v_a_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_790_; 
lean_dec_ref(v___y_732_);
lean_dec(v___y_730_);
lean_dec_ref(v___y_729_);
v_a_783_ = lean_ctor_get(v___x_735_, 0);
v_isSharedCheck_790_ = !lean_is_exclusive(v___x_735_);
if (v_isSharedCheck_790_ == 0)
{
v___x_785_ = v___x_735_;
v_isShared_786_ = v_isSharedCheck_790_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_a_783_);
lean_dec(v___x_735_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_790_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___x_788_; 
if (v_isShared_786_ == 0)
{
v___x_788_ = v___x_785_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v_a_783_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
}
}
}
}
v___jp_791_:
{
lean_object* v_fileName_796_; lean_object* v_fileMap_797_; uint8_t v_suppressElabErrors_798_; lean_object* v___x_799_; lean_object* v___f_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v_a_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_816_; 
v_fileName_796_ = lean_ctor_get(v___y_723_, 0);
v_fileMap_797_ = lean_ctor_get(v___y_723_, 1);
v_suppressElabErrors_798_ = lean_ctor_get_uint8(v___y_723_, sizeof(void*)*10);
v___x_799_ = lean_box(v_suppressElabErrors_798_);
v___f_800_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0___boxed), 2, 1);
lean_closure_set(v___f_800_, 0, v___x_799_);
v___x_801_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_720_);
v___x_802_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(v___x_801_, v___y_724_);
v_a_803_ = lean_ctor_get(v___x_802_, 0);
v_isSharedCheck_816_ = !lean_is_exclusive(v___x_802_);
if (v_isSharedCheck_816_ == 0)
{
v___x_805_ = v___x_802_;
v_isShared_806_ = v_isSharedCheck_816_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_a_803_);
lean_dec(v___x_802_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_816_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
lean_inc_ref_n(v_fileMap_797_, 2);
v___x_807_ = l_Lean_FileMap_toPosition(v_fileMap_797_, v___y_792_);
lean_dec(v___y_792_);
v___x_808_ = l_Lean_FileMap_toPosition(v_fileMap_797_, v___y_795_);
lean_dec(v___y_795_);
v___x_809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_809_, 0, v___x_808_);
v___x_810_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
if (v_suppressElabErrors_798_ == 0)
{
lean_del_object(v___x_805_);
lean_dec_ref(v___f_800_);
v___y_727_ = v_fileName_796_;
v___y_728_ = v___x_810_;
v___y_729_ = v_a_803_;
v___y_730_ = v___x_809_;
v___y_731_ = v___y_793_;
v___y_732_ = v___x_807_;
v___y_733_ = v___y_794_;
v___y_734_ = v___y_724_;
goto v___jp_726_;
}
else
{
uint8_t v___x_811_; 
lean_inc(v_a_803_);
v___x_811_ = l_Lean_MessageData_hasTag(v___f_800_, v_a_803_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; lean_object* v___x_814_; 
lean_dec_ref_known(v___x_809_, 1);
lean_dec_ref(v___x_807_);
lean_dec(v_a_803_);
v___x_812_ = lean_box(0);
if (v_isShared_806_ == 0)
{
lean_ctor_set(v___x_805_, 0, v___x_812_);
v___x_814_ = v___x_805_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v___x_812_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
return v___x_814_;
}
}
else
{
lean_del_object(v___x_805_);
v___y_727_ = v_fileName_796_;
v___y_728_ = v___x_810_;
v___y_729_ = v_a_803_;
v___y_730_ = v___x_809_;
v___y_731_ = v___y_793_;
v___y_732_ = v___x_807_;
v___y_733_ = v___y_794_;
v___y_734_ = v___y_724_;
goto v___jp_726_;
}
}
}
}
v___jp_817_:
{
lean_object* v___x_822_; 
v___x_822_ = l_Lean_Syntax_getTailPos_x3f(v___y_818_, v___y_819_);
lean_dec(v___y_818_);
if (!lean_is_scalar(v___x_822_))
{
lean_object* v_val_823_; 
v_val_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_val_823_);
lean_dec_ref_known(v___x_822_, 1);
v___y_792_ = v___y_821_;
v___y_793_ = v___y_819_;
v___y_794_ = v___y_820_;
v___y_795_ = v_val_823_;
goto v___jp_791_;
}
else
{
lean_inc(v___y_821_);
v___y_792_ = v___y_821_;
v___y_793_ = v___y_819_;
v___y_794_ = v___y_820_;
v___y_795_ = v___y_821_;
goto v___jp_791_;
}
}
v___jp_824_:
{
lean_object* v___x_827_; 
v___x_827_ = l_Lean_Elab_Command_getRef___redArg(v___y_723_);
if (lean_ptr_tag(v___x_827_) == 0)
{
lean_object* v_a_828_; lean_object* v_ref_829_; lean_object* v___x_830_; 
v_a_828_ = lean_ctor_get(v___x_827_, 0);
lean_inc(v_a_828_);
lean_dec_ref_known(v___x_827_, 1);
v_ref_829_ = l_Lean_replaceRef(v_ref_719_, v_a_828_);
lean_dec(v_a_828_);
v___x_830_ = l_Lean_Syntax_getPos_x3f(v_ref_829_, v___y_825_);
if (!lean_is_scalar(v___x_830_))
{
lean_object* v_val_832_; 
v_val_832_ = lean_ctor_get(v___x_830_, 0);
lean_inc(v_val_832_);
lean_dec_ref_known(v___x_830_, 1);
v___y_818_ = v_ref_829_;
v___y_819_ = v___y_825_;
v___y_820_ = v___y_826_;
v___y_821_ = v_val_832_;
goto v___jp_817_;
}
else
{
lean_object* v___x_831_; 
v___x_831_ = lean_unsigned_to_nat(0u);
v___y_818_ = v_ref_829_;
v___y_819_ = v___y_825_;
v___y_820_ = v___y_826_;
v___y_821_ = v___x_831_;
goto v___jp_817_;
}
}
else
{
lean_object* v_a_833_; lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_840_; 
lean_dec_ref(v_msgData_720_);
v_a_833_ = lean_ctor_get(v___x_827_, 0);
v_isSharedCheck_840_ = !lean_is_exclusive(v___x_827_);
if (v_isSharedCheck_840_ == 0)
{
v___x_835_ = v___x_827_;
v_isShared_836_ = v_isSharedCheck_840_;
goto v_resetjp_834_;
}
else
{
lean_inc(v_a_833_);
lean_dec(v___x_827_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_840_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
lean_object* v___x_838_; 
if (v_isShared_836_ == 0)
{
v___x_838_ = v___x_835_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v_a_833_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
return v___x_838_;
}
}
}
}
v___jp_842_:
{
lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v_scopes_846_; lean_object* v___x_847_; lean_object* v_opts_848_; uint8_t v___x_849_; uint8_t v___x_850_; 
v___x_844_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_845_ = lean_st_ref_get(v___y_724_);
v_scopes_846_ = lean_ctor_get(v___x_845_, 2);
lean_inc(v_scopes_846_);
lean_dec(v___x_845_);
v___x_847_ = l_List_head_x21___redArg(v___x_844_, v_scopes_846_);
lean_dec(v_scopes_846_);
v_opts_848_ = lean_ctor_get(v___x_847_, 1);
lean_inc_ref(v_opts_848_);
lean_dec(v___x_847_);
v___x_849_ = 1;
v___x_850_ = l_Lean_instBEqMessageSeverity_beq(v_severity_721_, v___x_849_);
if (v___x_850_ == 0)
{
lean_dec_ref(v_opts_848_);
v___y_825_ = v___y_843_;
v___y_826_ = v_severity_721_;
goto v___jp_824_;
}
else
{
lean_object* v___x_851_; uint8_t v___x_852_; 
v___x_851_ = l_Lean_warningAsError;
v___x_852_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_848_, v___x_851_);
lean_dec_ref(v_opts_848_);
if (v___x_852_ == 0)
{
v___y_825_ = v___y_843_;
v___y_826_ = v_severity_721_;
goto v___jp_824_;
}
else
{
v___y_825_ = v___y_843_;
v___y_826_ = v___x_841_;
goto v___jp_824_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___boxed(lean_object* v_ref_857_, lean_object* v_msgData_858_, lean_object* v_severity_859_, lean_object* v_isSilent_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
uint8_t v_severity_boxed_864_; uint8_t v_isSilent_boxed_865_; lean_object* v_res_866_; 
v_severity_boxed_864_ = lean_unbox(v_severity_859_);
v_isSilent_boxed_865_ = lean_unbox(v_isSilent_860_);
v_res_866_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(v_ref_857_, v_msgData_858_, v_severity_boxed_864_, v_isSilent_boxed_865_, v___y_861_, v___y_862_);
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v_ref_857_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(lean_object* v_msgData_867_, uint8_t v_severity_868_, uint8_t v_isSilent_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v___x_873_; 
v___x_873_ = l_Lean_Elab_Command_getRef___redArg(v___y_870_);
if (lean_ptr_tag(v___x_873_) == 0)
{
lean_object* v_a_874_; lean_object* v___x_875_; 
v_a_874_ = lean_ctor_get(v___x_873_, 0);
lean_inc(v_a_874_);
lean_dec_ref_known(v___x_873_, 1);
v___x_875_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(v_a_874_, v_msgData_867_, v_severity_868_, v_isSilent_869_, v___y_870_, v___y_871_);
lean_dec(v_a_874_);
return v___x_875_;
}
else
{
lean_object* v_a_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_883_; 
lean_dec_ref(v_msgData_867_);
v_a_876_ = lean_ctor_get(v___x_873_, 0);
v_isSharedCheck_883_ = !lean_is_exclusive(v___x_873_);
if (v_isSharedCheck_883_ == 0)
{
v___x_878_ = v___x_873_;
v_isShared_879_ = v_isSharedCheck_883_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_a_876_);
lean_dec(v___x_873_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_883_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v___x_881_; 
if (v_isShared_879_ == 0)
{
v___x_881_ = v___x_878_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v_a_876_);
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
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12___boxed(lean_object* v_msgData_884_, lean_object* v_severity_885_, lean_object* v_isSilent_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_){
_start:
{
uint8_t v_severity_boxed_890_; uint8_t v_isSilent_boxed_891_; lean_object* v_res_892_; 
v_severity_boxed_890_ = lean_unbox(v_severity_885_);
v_isSilent_boxed_891_ = lean_unbox(v_isSilent_886_);
v_res_892_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(v_msgData_884_, v_severity_boxed_890_, v_isSilent_boxed_891_, v___y_887_, v___y_888_);
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(lean_object* v_msgData_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
uint8_t v___x_897_; uint8_t v___x_898_; lean_object* v___x_899_; 
v___x_897_ = 2;
v___x_898_ = 0;
v___x_899_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(v_msgData_893_, v___x_897_, v___x_898_, v___y_894_, v___y_895_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5___boxed(lean_object* v_msgData_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
lean_object* v_res_904_; 
v_res_904_ = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(v_msgData_900_, v___y_901_, v___y_902_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
return v_res_904_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(lean_object* v_ref_905_, lean_object* v_msgData_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
uint8_t v___x_910_; uint8_t v___x_911_; lean_object* v___x_912_; 
v___x_910_ = 2;
v___x_911_ = 0;
v___x_912_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(v_ref_905_, v_msgData_906_, v___x_910_, v___x_911_, v___y_907_, v___y_908_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4___boxed(lean_object* v_ref_913_, lean_object* v_msgData_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
lean_object* v_res_918_; 
v_res_918_ = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(v_ref_913_, v_msgData_914_, v___y_915_, v___y_916_);
lean_dec(v___y_916_);
lean_dec_ref(v___y_915_);
lean_dec(v_ref_913_);
return v_res_918_;
}
}
static lean_object* _init_l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1(void){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; 
v___x_920_ = ((lean_object*)(l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__0));
v___x_921_ = l_Lean_stringToMessageData(v___x_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(lean_object* v_ex_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
if (lean_ptr_tag(v_ex_922_) == 0)
{
lean_object* v_ref_929_; lean_object* v_msg_930_; lean_object* v___x_931_; 
v_ref_929_ = lean_ctor_get(v_ex_922_, 0);
lean_inc(v_ref_929_);
v_msg_930_ = lean_ctor_get(v_ex_922_, 1);
lean_inc_ref(v_msg_930_);
lean_dec_ref_known(v_ex_922_, 2);
v___x_931_ = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(v_ref_929_, v_msg_930_, v___y_923_, v___y_924_);
lean_dec(v_ref_929_);
return v___x_931_;
}
else
{
lean_object* v_id_932_; uint8_t v___x_933_; 
v_id_932_ = lean_ctor_get(v_ex_922_, 0);
lean_inc(v_id_932_);
v___x_933_ = l_Lean_Elab_isAbortExceptionId(v_id_932_);
if (v___x_933_ == 0)
{
uint8_t v___x_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_959_; 
v___x_934_ = l_Lean_Exception_isInterrupt(v_ex_922_);
v_isSharedCheck_959_ = !lean_is_exclusive(v_ex_922_);
if (v_isSharedCheck_959_ == 0)
{
lean_object* v_unused_960_; lean_object* v_unused_961_; 
v_unused_960_ = lean_ctor_get(v_ex_922_, 1);
lean_dec(v_unused_960_);
v_unused_961_ = lean_ctor_get(v_ex_922_, 0);
lean_dec(v_unused_961_);
v___x_936_ = v_ex_922_;
v_isShared_937_ = v_isSharedCheck_959_;
goto v_resetjp_935_;
}
else
{
lean_dec(v_ex_922_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_959_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
if (v___x_934_ == 0)
{
lean_object* v___x_938_; 
v___x_938_ = l_Lean_InternalExceptionId_getName(v_id_932_);
lean_dec(v_id_932_);
if (lean_ptr_tag(v___x_938_) == 0)
{
lean_object* v_a_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
lean_del_object(v___x_936_);
v_a_939_ = lean_ctor_get(v___x_938_, 0);
lean_inc(v_a_939_);
lean_dec_ref_known(v___x_938_, 1);
v___x_940_ = lean_obj_once(&l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1, &l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1_once, _init_l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1);
v___x_941_ = l_Lean_MessageData_ofName(v_a_939_);
v___x_942_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_942_, 0, v___x_940_);
lean_ctor_set(v___x_942_, 1, v___x_941_);
v___x_943_ = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(v___x_942_, v___y_923_, v___y_924_);
return v___x_943_;
}
else
{
lean_object* v_a_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_958_; 
v_a_944_ = lean_ctor_get(v___x_938_, 0);
v_isSharedCheck_958_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_958_ == 0)
{
v___x_946_ = v___x_938_;
v_isShared_947_ = v_isSharedCheck_958_;
goto v_resetjp_945_;
}
else
{
lean_inc(v_a_944_);
lean_dec(v___x_938_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_958_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
lean_object* v_ref_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_953_; 
v_ref_948_ = lean_ctor_get(v___y_923_, 7);
v___x_949_ = lean_io_error_to_string(v_a_944_);
v___x_950_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_950_, 0, v___x_949_);
v___x_951_ = l_Lean_MessageData_ofFormat(v___x_950_);
lean_inc(v_ref_948_);
if (v_isShared_937_ == 0)
{
lean_ctor_set_tag(v___x_936_, 0);
lean_ctor_set(v___x_936_, 1, v___x_951_);
lean_ctor_set(v___x_936_, 0, v_ref_948_);
v___x_953_ = v___x_936_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v_ref_948_);
lean_ctor_set(v_reuseFailAlloc_957_, 1, v___x_951_);
v___x_953_ = v_reuseFailAlloc_957_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
lean_object* v___x_955_; 
if (v_isShared_947_ == 0)
{
lean_ctor_set(v___x_946_, 0, v___x_953_);
v___x_955_ = v___x_946_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v___x_953_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
}
}
}
else
{
lean_del_object(v___x_936_);
lean_dec(v_id_932_);
goto v___jp_926_;
}
}
}
else
{
lean_dec_ref_known(v_ex_922_, 2);
lean_dec(v_id_932_);
goto v___jp_926_;
}
}
v___jp_926_:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = lean_box(0);
v___x_928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
return v___x_928_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___boxed(lean_object* v_ex_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(v_ex_962_, v___y_963_, v___y_964_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(lean_object* v_x_967_, lean_object* v___y_968_, lean_object* v___y_969_){
_start:
{
lean_object* v___x_971_; 
lean_inc(v___y_969_);
lean_inc_ref(v___y_968_);
v___x_971_ = lean_apply_3(v_x_967_, v___y_968_, v___y_969_, lean_box(0));
if (lean_ptr_tag(v___x_971_) == 0)
{
return v___x_971_;
}
else
{
lean_object* v_a_972_; uint8_t v___x_973_; 
v_a_972_ = lean_ctor_get(v___x_971_, 0);
lean_inc(v_a_972_);
v___x_973_ = l_Lean_Exception_isInterrupt(v_a_972_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; 
lean_dec_ref_known(v___x_971_, 1);
v___x_974_ = l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(v_a_972_, v___y_968_, v___y_969_);
return v___x_974_;
}
else
{
lean_dec(v_a_972_);
return v___x_971_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2___boxed(lean_object* v_x_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_){
_start:
{
lean_object* v_res_979_; 
v_res_979_ = l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(v_x_975_, v___y_976_, v___y_977_);
lean_dec(v___y_977_);
lean_dec_ref(v___y_976_);
return v_res_979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1(lean_object* v___f_980_, lean_object* v___x_981_, lean_object* v_val_982_, lean_object* v___y_983_){
_start:
{
lean_object* v_a_986_; lean_object* v___x_988_; 
v___x_988_ = l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(v___f_980_, v___x_981_, v_val_982_);
if (lean_ptr_tag(v___x_988_) == 0)
{
lean_object* v_a_989_; 
v_a_989_ = lean_ctor_get(v___x_988_, 0);
lean_inc(v_a_989_);
lean_dec_ref_known(v___x_988_, 1);
v_a_986_ = v_a_989_;
goto v___jp_985_;
}
else
{
lean_object* v___x_990_; 
lean_dec_ref_known(v___x_988_, 1);
v___x_990_ = lean_box(0);
v_a_986_ = v___x_990_;
goto v___jp_985_;
}
v___jp_985_:
{
lean_object* v___x_987_; 
v___x_987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_987_, 0, v_a_986_);
return v___x_987_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1___boxed(lean_object* v___f_991_, lean_object* v___x_992_, lean_object* v_val_993_, lean_object* v___y_994_, lean_object* v___y_995_){
_start:
{
lean_object* v_res_996_; 
v_res_996_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1(v___f_991_, v___x_992_, v_val_993_, v___y_994_);
lean_dec_ref(v___y_994_);
lean_dec(v_val_993_);
lean_dec_ref(v___x_992_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(lean_object* v_h_997_, lean_object* v_x_998_, lean_object* v___y_999_){
_start:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1001_ = lean_get_set_stderr(v_h_997_);
lean_inc_ref(v___y_999_);
v___x_1002_ = lean_apply_2(v_x_998_, v___y_999_, lean_box(0));
v___x_1003_ = lean_get_set_stderr(v___x_1001_);
lean_dec_ref(v___x_1003_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg___boxed(lean_object* v_h_1004_, lean_object* v_x_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(v_h_1004_, v_x_1005_, v___y_1006_);
lean_dec_ref(v___y_1006_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7(lean_object* v_00_u03b1_1009_, lean_object* v_h_1010_, lean_object* v_x_1011_, lean_object* v___y_1012_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(v_h_1010_, v_x_1011_, v___y_1012_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___boxed(lean_object* v_00_u03b1_1015_, lean_object* v_h_1016_, lean_object* v_x_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v_res_1020_; 
v_res_1020_ = l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7(v_00_u03b1_1015_, v_h_1016_, v_x_1017_, v___y_1018_);
lean_dec_ref(v___y_1018_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(lean_object* v_h_1021_, lean_object* v_x_1022_, lean_object* v___y_1023_){
_start:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1025_ = lean_get_set_stdin(v_h_1021_);
lean_inc_ref(v___y_1023_);
v___x_1026_ = lean_apply_2(v_x_1022_, v___y_1023_, lean_box(0));
v___x_1027_ = lean_get_set_stdin(v___x_1025_);
lean_dec_ref(v___x_1027_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg___boxed(lean_object* v_h_1028_, lean_object* v_x_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v_res_1032_; 
v_res_1032_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(v_h_1028_, v_x_1029_, v___y_1030_);
lean_dec_ref(v___y_1030_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__6(lean_object* v_msg_1033_){
_start:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1034_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1035_ = lean_panic_fn_borrowed(v___x_1034_, v_msg_1033_);
return v___x_1035_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(lean_object* v_h_1036_, lean_object* v_x_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1040_ = lean_get_set_stdout(v_h_1036_);
lean_inc_ref(v___y_1038_);
v___x_1041_ = lean_apply_2(v_x_1037_, v___y_1038_, lean_box(0));
v___x_1042_ = lean_get_set_stdout(v___x_1040_);
lean_dec_ref(v___x_1042_);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg___boxed(lean_object* v_h_1043_, lean_object* v_x_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(v_h_1043_, v_x_1044_, v___y_1045_);
lean_dec_ref(v___y_1045_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4(lean_object* v_00_u03b1_1048_, lean_object* v_h_1049_, lean_object* v_x_1050_, lean_object* v___y_1051_){
_start:
{
lean_object* v___x_1053_; 
v___x_1053_ = l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(v_h_1049_, v_x_1050_, v___y_1051_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___boxed(lean_object* v_00_u03b1_1054_, lean_object* v_h_1055_, lean_object* v_x_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_){
_start:
{
lean_object* v_res_1059_; 
v_res_1059_ = l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4(v_00_u03b1_1054_, v_h_1055_, v_x_1056_, v___y_1057_);
lean_dec_ref(v___y_1057_);
return v_res_1059_;
}
}
static lean_object* _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1060_ = lean_unsigned_to_nat(0u);
v___x_1061_ = l_ByteArray_empty;
v___x_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
lean_ctor_set(v___x_1062_, 1, v___x_1060_);
return v___x_1062_;
}
}
static lean_object* _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1066_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__3));
v___x_1067_ = lean_unsigned_to_nat(46u);
v___x_1068_ = lean_unsigned_to_nat(193u);
v___x_1069_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__2));
v___x_1070_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__1));
v___x_1071_ = l_mkPanicMessageWithDecl(v___x_1070_, v___x_1069_, v___x_1068_, v___x_1067_, v___x_1066_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(lean_object* v_x_1072_, uint8_t v_isolateStderr_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v___y_1077_; lean_object* v___y_1078_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___y_1086_; 
v___x_1080_ = lean_obj_once(&l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0, &l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0_once, _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0);
v___x_1081_ = lean_st_mk_ref(v___x_1080_);
v___x_1082_ = lean_st_mk_ref(v___x_1080_);
v___x_1083_ = l_IO_FS_Stream_ofBuffer(v___x_1081_);
lean_inc(v___x_1082_);
v___x_1084_ = l_IO_FS_Stream_ofBuffer(v___x_1082_);
if (v_isolateStderr_1073_ == 0)
{
v___y_1086_ = v_x_1072_;
goto v___jp_1085_;
}
else
{
lean_object* v___x_1095_; 
lean_inc_ref(v___x_1084_);
v___x_1095_ = lean_alloc_closure((void*)(l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___boxed), 5, 3);
lean_closure_set(v___x_1095_, 0, lean_box(0));
lean_closure_set(v___x_1095_, 1, v___x_1084_);
lean_closure_set(v___x_1095_, 2, v_x_1072_);
v___y_1086_ = v___x_1095_;
goto v___jp_1085_;
}
v___jp_1076_:
{
lean_object* v___x_1079_; 
v___x_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___y_1078_);
lean_ctor_set(v___x_1079_, 1, v___y_1077_);
return v___x_1079_;
}
v___jp_1085_:
{
lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v_data_1090_; uint8_t v___x_1091_; 
v___x_1087_ = lean_alloc_closure((void*)(l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___boxed), 5, 3);
lean_closure_set(v___x_1087_, 0, lean_box(0));
lean_closure_set(v___x_1087_, 1, v___x_1084_);
lean_closure_set(v___x_1087_, 2, v___y_1086_);
v___x_1088_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(v___x_1083_, v___x_1087_, v___y_1074_);
v___x_1089_ = lean_st_ref_get(v___x_1082_);
lean_dec(v___x_1082_);
v_data_1090_ = lean_ctor_get(v___x_1089_, 0);
lean_inc_ref(v_data_1090_);
lean_dec(v___x_1089_);
v___x_1091_ = lean_string_validate_utf8(v_data_1090_);
if (v___x_1091_ == 0)
{
lean_object* v___x_1092_; lean_object* v___x_1093_; 
lean_dec_ref(v_data_1090_);
v___x_1092_ = lean_obj_once(&l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4, &l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4_once, _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4);
v___x_1093_ = l_panic___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__6(v___x_1092_);
v___y_1077_ = v___x_1088_;
v___y_1078_ = v___x_1093_;
goto v___jp_1076_;
}
else
{
lean_object* v___x_1094_; 
v___x_1094_ = lean_string_from_utf8_unchecked(v_data_1090_);
v___y_1077_ = v___x_1088_;
v___y_1078_ = v___x_1094_;
goto v___jp_1076_;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___boxed(lean_object* v_x_1096_, lean_object* v_isolateStderr_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
uint8_t v_isolateStderr_boxed_1100_; lean_object* v_res_1101_; 
v_isolateStderr_boxed_1100_ = lean_unbox(v_isolateStderr_1097_);
v_res_1101_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(v_x_1096_, v_isolateStderr_boxed_1100_, v___y_1098_);
lean_dec_ref(v___y_1098_);
return v_res_1101_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4(void){
_start:
{
uint8_t v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1110_ = 1;
v___x_1111_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__3));
v___x_1112_ = l_Lean_Name_toString(v___x_1111_, v___x_1110_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(lean_object* v_stx_1113_, lean_object* v_revCmds_1114_, lean_object* v_cmdState_1115_, lean_object* v_beginPos_1116_, lean_object* v_snap_1117_, lean_object* v_cancelTk_1118_, lean_object* v_a_1119_){
_start:
{
lean_object* v_env_1121_; lean_object* v_scopes_1122_; lean_object* v_usedQuotCtxts_1123_; lean_object* v_nextMacroScope_1124_; lean_object* v_maxRecDepth_1125_; lean_object* v_ngen_1126_; lean_object* v_auxDeclNGen_1127_; lean_object* v_infoState_1128_; lean_object* v_prevLinterStates_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1212_; 
v_env_1121_ = lean_ctor_get(v_cmdState_1115_, 0);
v_scopes_1122_ = lean_ctor_get(v_cmdState_1115_, 2);
v_usedQuotCtxts_1123_ = lean_ctor_get(v_cmdState_1115_, 3);
v_nextMacroScope_1124_ = lean_ctor_get(v_cmdState_1115_, 4);
v_maxRecDepth_1125_ = lean_ctor_get(v_cmdState_1115_, 5);
v_ngen_1126_ = lean_ctor_get(v_cmdState_1115_, 6);
v_auxDeclNGen_1127_ = lean_ctor_get(v_cmdState_1115_, 7);
v_infoState_1128_ = lean_ctor_get(v_cmdState_1115_, 8);
v_prevLinterStates_1129_ = lean_ctor_get(v_cmdState_1115_, 11);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_cmdState_1115_);
if (v_isSharedCheck_1212_ == 0)
{
lean_object* v_unused_1213_; lean_object* v_unused_1214_; lean_object* v_unused_1215_; lean_object* v_unused_1216_; 
v_unused_1213_ = lean_ctor_get(v_cmdState_1115_, 12);
lean_dec(v_unused_1213_);
v_unused_1214_ = lean_ctor_get(v_cmdState_1115_, 10);
lean_dec(v_unused_1214_);
v_unused_1215_ = lean_ctor_get(v_cmdState_1115_, 9);
lean_dec(v_unused_1215_);
v_unused_1216_ = lean_ctor_get(v_cmdState_1115_, 1);
lean_dec(v_unused_1216_);
v___x_1131_ = v_cmdState_1115_;
v_isShared_1132_ = v_isSharedCheck_1212_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_prevLinterStates_1129_);
lean_inc(v_infoState_1128_);
lean_inc(v_auxDeclNGen_1127_);
lean_inc(v_ngen_1126_);
lean_inc(v_maxRecDepth_1125_);
lean_inc(v_nextMacroScope_1124_);
lean_inc(v_usedQuotCtxts_1123_);
lean_inc(v_scopes_1122_);
lean_inc(v_env_1121_);
lean_dec(v_cmdState_1115_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1212_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v___f_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1142_; 
v___f_1133_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1133_, 0, v_stx_1113_);
lean_closure_set(v___f_1133_, 1, v_revCmds_1114_);
v___x_1134_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1135_ = l_Lean_Language_instImpl_00___x40_Lean_Language_Basic_3093936625____hygCtx___hyg_8_;
v___x_1136_ = l_List_head_x21___redArg(v___x_1134_, v_scopes_1122_);
v___x_1137_ = l_Lean_MessageLog_empty;
v___x_1138_ = lean_unsigned_to_nat(0u);
v___x_1139_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_1140_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
if (v_isShared_1132_ == 0)
{
lean_ctor_set(v___x_1131_, 12, v___x_1140_);
lean_ctor_set(v___x_1131_, 10, v___x_1140_);
lean_ctor_set(v___x_1131_, 9, v___x_1139_);
lean_ctor_set(v___x_1131_, 1, v___x_1137_);
v___x_1142_ = v___x_1131_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v_env_1121_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v___x_1137_);
lean_ctor_set(v_reuseFailAlloc_1211_, 2, v_scopes_1122_);
lean_ctor_set(v_reuseFailAlloc_1211_, 3, v_usedQuotCtxts_1123_);
lean_ctor_set(v_reuseFailAlloc_1211_, 4, v_nextMacroScope_1124_);
lean_ctor_set(v_reuseFailAlloc_1211_, 5, v_maxRecDepth_1125_);
lean_ctor_set(v_reuseFailAlloc_1211_, 6, v_ngen_1126_);
lean_ctor_set(v_reuseFailAlloc_1211_, 7, v_auxDeclNGen_1127_);
lean_ctor_set(v_reuseFailAlloc_1211_, 8, v_infoState_1128_);
lean_ctor_set(v_reuseFailAlloc_1211_, 9, v___x_1139_);
lean_ctor_set(v_reuseFailAlloc_1211_, 10, v___x_1140_);
lean_ctor_set(v_reuseFailAlloc_1211_, 11, v_prevLinterStates_1129_);
lean_ctor_set(v_reuseFailAlloc_1211_, 12, v___x_1140_);
v___x_1142_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
lean_object* v___x_1143_; lean_object* v_toProcessingContext_1144_; lean_object* v_fileName_1145_; lean_object* v_fileMap_1146_; lean_object* v_opts_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; lean_object* v_env_1155_; lean_object* v_scopes_1156_; lean_object* v_usedQuotCtxts_1157_; lean_object* v_nextMacroScope_1158_; lean_object* v_maxRecDepth_1159_; lean_object* v_ngen_1160_; lean_object* v_auxDeclNGen_1161_; lean_object* v_infoState_1162_; lean_object* v_traceState_1163_; lean_object* v_snapshotTasks_1164_; lean_object* v_prevLinterStates_1165_; lean_object* v_codeQualityEntryTasks_1166_; uint8_t v___y_1167_; lean_object* v_messages_1168_; lean_object* v___y_1177_; 
v___x_1143_ = lean_st_mk_ref(v___x_1142_);
v_toProcessingContext_1144_ = lean_ctor_get(v_a_1119_, 0);
v_fileName_1145_ = lean_ctor_get(v_toProcessingContext_1144_, 1);
v_fileMap_1146_ = lean_ctor_get(v_toProcessingContext_1144_, 2);
v_opts_1147_ = lean_ctor_get(v___x_1136_, 1);
lean_inc_ref(v_opts_1147_);
lean_dec(v___x_1136_);
v___x_1148_ = lean_box(0);
v___x_1149_ = lean_box(0);
v___x_1150_ = l_Lean_firstFrontendMacroScope;
v___x_1151_ = lean_box(0);
v___x_1152_ = l_Lean_internal_cmdlineSnapshots;
v___x_1153_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1147_, v___x_1152_);
if (v___x_1153_ == 0)
{
lean_object* v___x_1210_; 
lean_inc_ref(v_snap_1117_);
v___x_1210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1210_, 0, v_snap_1117_);
v___y_1177_ = v___x_1210_;
goto v___jp_1176_;
}
else
{
v___y_1177_ = v___x_1149_;
goto v___jp_1176_;
}
v___jp_1154_:
{
lean_object* v_new_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
v_new_1169_ = lean_ctor_get(v_snap_1117_, 1);
lean_inc(v_new_1169_);
lean_dec_ref(v_snap_1117_);
v___x_1170_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_1170_, 0, v_env_1155_);
lean_ctor_set(v___x_1170_, 1, v_messages_1168_);
lean_ctor_set(v___x_1170_, 2, v_scopes_1156_);
lean_ctor_set(v___x_1170_, 3, v_usedQuotCtxts_1157_);
lean_ctor_set(v___x_1170_, 4, v_nextMacroScope_1158_);
lean_ctor_set(v___x_1170_, 5, v_maxRecDepth_1159_);
lean_ctor_set(v___x_1170_, 6, v_ngen_1160_);
lean_ctor_set(v___x_1170_, 7, v_auxDeclNGen_1161_);
lean_ctor_set(v___x_1170_, 8, v_infoState_1162_);
lean_ctor_set(v___x_1170_, 9, v_traceState_1163_);
lean_ctor_set(v___x_1170_, 10, v_snapshotTasks_1164_);
lean_ctor_set(v___x_1170_, 11, v_prevLinterStates_1165_);
lean_ctor_set(v___x_1170_, 12, v_codeQualityEntryTasks_1166_);
v___x_1171_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4);
v___x_1172_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_1173_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1173_, 0, v___x_1171_);
lean_ctor_set(v___x_1173_, 1, v___x_1172_);
lean_ctor_set(v___x_1173_, 2, v___x_1149_);
lean_ctor_set(v___x_1173_, 3, v___x_1139_);
lean_ctor_set_uint8(v___x_1173_, sizeof(void*)*4, v___y_1167_);
v___x_1174_ = l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4(v___x_1135_, v___x_1173_);
v___x_1175_ = lean_io_promise_resolve(v___x_1174_, v_new_1169_);
lean_dec(v_new_1169_);
return v___x_1170_;
}
v___jp_1176_:
{
lean_object* v___x_1178_; uint8_t v___x_1179_; uint8_t v___x_1180_; lean_object* v___x_1181_; lean_object* v___f_1182_; lean_object* v___x_1183_; uint8_t v___x_1184_; lean_object* v___x_1185_; lean_object* v_fst_1186_; lean_object* v___x_1187_; lean_object* v_env_1188_; lean_object* v_messages_1189_; lean_object* v_scopes_1190_; lean_object* v_usedQuotCtxts_1191_; lean_object* v_nextMacroScope_1192_; lean_object* v_maxRecDepth_1193_; lean_object* v_ngen_1194_; lean_object* v_auxDeclNGen_1195_; lean_object* v_infoState_1196_; lean_object* v_traceState_1197_; lean_object* v_snapshotTasks_1198_; lean_object* v_prevLinterStates_1199_; lean_object* v_codeQualityEntryTasks_1200_; lean_object* v___x_1201_; uint8_t v___x_1202_; 
v___x_1178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1178_, 0, v_cancelTk_1118_);
v___x_1179_ = 0;
v___x_1180_ = 0;
lean_inc(v_beginPos_1116_);
lean_inc_ref(v_fileMap_1146_);
lean_inc_ref(v_fileName_1145_);
v___x_1181_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1181_, 0, v_fileName_1145_);
lean_ctor_set(v___x_1181_, 1, v_fileMap_1146_);
lean_ctor_set(v___x_1181_, 2, v___x_1138_);
lean_ctor_set(v___x_1181_, 3, v_beginPos_1116_);
lean_ctor_set(v___x_1181_, 4, v___x_1148_);
lean_ctor_set(v___x_1181_, 5, v___x_1149_);
lean_ctor_set(v___x_1181_, 6, v___x_1150_);
lean_ctor_set(v___x_1181_, 7, v___x_1151_);
lean_ctor_set(v___x_1181_, 8, v___y_1177_);
lean_ctor_set(v___x_1181_, 9, v___x_1178_);
lean_ctor_set_uint8(v___x_1181_, sizeof(void*)*10, v___x_1179_);
lean_ctor_set_uint8(v___x_1181_, sizeof(void*)*10 + 1, v___x_1180_);
lean_inc(v___x_1143_);
v___f_1182_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1___boxed), 5, 3);
lean_closure_set(v___f_1182_, 0, v___f_1133_);
lean_closure_set(v___f_1182_, 1, v___x_1181_);
lean_closure_set(v___f_1182_, 2, v___x_1143_);
v___x_1183_ = l_Lean_Core_stderrAsMessages;
v___x_1184_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1147_, v___x_1183_);
lean_dec_ref(v_opts_1147_);
v___x_1185_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(v___f_1182_, v___x_1184_, v_a_1119_);
v_fst_1186_ = lean_ctor_get(v___x_1185_, 0);
lean_inc(v_fst_1186_);
lean_dec_ref(v___x_1185_);
v___x_1187_ = lean_st_ref_get(v___x_1143_);
lean_dec(v___x_1143_);
v_env_1188_ = lean_ctor_get(v___x_1187_, 0);
lean_inc_ref(v_env_1188_);
v_messages_1189_ = lean_ctor_get(v___x_1187_, 1);
lean_inc_ref(v_messages_1189_);
v_scopes_1190_ = lean_ctor_get(v___x_1187_, 2);
lean_inc(v_scopes_1190_);
v_usedQuotCtxts_1191_ = lean_ctor_get(v___x_1187_, 3);
lean_inc(v_usedQuotCtxts_1191_);
v_nextMacroScope_1192_ = lean_ctor_get(v___x_1187_, 4);
lean_inc(v_nextMacroScope_1192_);
v_maxRecDepth_1193_ = lean_ctor_get(v___x_1187_, 5);
lean_inc(v_maxRecDepth_1193_);
v_ngen_1194_ = lean_ctor_get(v___x_1187_, 6);
lean_inc_ref(v_ngen_1194_);
v_auxDeclNGen_1195_ = lean_ctor_get(v___x_1187_, 7);
lean_inc_ref(v_auxDeclNGen_1195_);
v_infoState_1196_ = lean_ctor_get(v___x_1187_, 8);
lean_inc_ref(v_infoState_1196_);
v_traceState_1197_ = lean_ctor_get(v___x_1187_, 9);
lean_inc_ref(v_traceState_1197_);
v_snapshotTasks_1198_ = lean_ctor_get(v___x_1187_, 10);
lean_inc_ref(v_snapshotTasks_1198_);
v_prevLinterStates_1199_ = lean_ctor_get(v___x_1187_, 11);
lean_inc(v_prevLinterStates_1199_);
v_codeQualityEntryTasks_1200_ = lean_ctor_get(v___x_1187_, 12);
lean_inc_ref(v_codeQualityEntryTasks_1200_);
lean_dec(v___x_1187_);
v___x_1201_ = lean_string_utf8_byte_size(v_fst_1186_);
v___x_1202_ = lean_nat_dec_eq(v___x_1201_, v___x_1138_);
if (v___x_1202_ == 0)
{
lean_object* v___x_1203_; uint8_t v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
lean_inc_ref(v_fileMap_1146_);
v___x_1203_ = l_Lean_FileMap_toPosition(v_fileMap_1146_, v_beginPos_1116_);
lean_dec(v_beginPos_1116_);
v___x_1204_ = 0;
v___x_1205_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1206_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1206_, 0, v_fst_1186_);
v___x_1207_ = l_Lean_MessageData_ofFormat(v___x_1206_);
lean_inc_ref(v_fileName_1145_);
v___x_1208_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1208_, 0, v_fileName_1145_);
lean_ctor_set(v___x_1208_, 1, v___x_1203_);
lean_ctor_set(v___x_1208_, 2, v___x_1149_);
lean_ctor_set(v___x_1208_, 3, v___x_1205_);
lean_ctor_set(v___x_1208_, 4, v___x_1207_);
lean_ctor_set_uint8(v___x_1208_, sizeof(void*)*5, v___x_1179_);
lean_ctor_set_uint8(v___x_1208_, sizeof(void*)*5 + 1, v___x_1204_);
lean_ctor_set_uint8(v___x_1208_, sizeof(void*)*5 + 2, v___x_1179_);
v___x_1209_ = l_Lean_MessageLog_add(v___x_1208_, v_messages_1189_);
v_env_1155_ = v_env_1188_;
v_scopes_1156_ = v_scopes_1190_;
v_usedQuotCtxts_1157_ = v_usedQuotCtxts_1191_;
v_nextMacroScope_1158_ = v_nextMacroScope_1192_;
v_maxRecDepth_1159_ = v_maxRecDepth_1193_;
v_ngen_1160_ = v_ngen_1194_;
v_auxDeclNGen_1161_ = v_auxDeclNGen_1195_;
v_infoState_1162_ = v_infoState_1196_;
v_traceState_1163_ = v_traceState_1197_;
v_snapshotTasks_1164_ = v_snapshotTasks_1198_;
v_prevLinterStates_1165_ = v_prevLinterStates_1199_;
v_codeQualityEntryTasks_1166_ = v_codeQualityEntryTasks_1200_;
v___y_1167_ = v___x_1179_;
v_messages_1168_ = v___x_1209_;
goto v___jp_1154_;
}
else
{
lean_dec(v_fst_1186_);
lean_dec(v_beginPos_1116_);
v_env_1155_ = v_env_1188_;
v_scopes_1156_ = v_scopes_1190_;
v_usedQuotCtxts_1157_ = v_usedQuotCtxts_1191_;
v_nextMacroScope_1158_ = v_nextMacroScope_1192_;
v_maxRecDepth_1159_ = v_maxRecDepth_1193_;
v_ngen_1160_ = v_ngen_1194_;
v_auxDeclNGen_1161_ = v_auxDeclNGen_1195_;
v_infoState_1162_ = v_infoState_1196_;
v_traceState_1163_ = v_traceState_1197_;
v_snapshotTasks_1164_ = v_snapshotTasks_1198_;
v_prevLinterStates_1165_ = v_prevLinterStates_1199_;
v_codeQualityEntryTasks_1166_ = v_codeQualityEntryTasks_1200_;
v___y_1167_ = v___x_1179_;
v_messages_1168_ = v_messages_1189_;
goto v___jp_1154_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___boxed(lean_object* v_stx_1217_, lean_object* v_revCmds_1218_, lean_object* v_cmdState_1219_, lean_object* v_beginPos_1220_, lean_object* v_snap_1221_, lean_object* v_cancelTk_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_){
_start:
{
lean_object* v_res_1225_; 
v_res_1225_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_stx_1217_, v_revCmds_1218_, v_cmdState_1219_, v_beginPos_1220_, v_snap_1221_, v_cancelTk_1222_, v_a_1223_);
lean_dec_ref(v_a_1223_);
return v_res_1225_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5(lean_object* v_00_u03b1_1226_, lean_object* v_h_1227_, lean_object* v_x_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(v_h_1227_, v_x_1228_, v___y_1229_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1232_, lean_object* v_h_1233_, lean_object* v_x_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_){
_start:
{
lean_object* v_res_1237_; 
v_res_1237_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5(v_00_u03b1_1232_, v_h_1233_, v_x_1234_, v___y_1235_);
lean_dec_ref(v___y_1235_);
return v_res_1237_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3(lean_object* v_00_u03b1_1238_, lean_object* v_x_1239_, uint8_t v_isolateStderr_1240_, lean_object* v___y_1241_){
_start:
{
lean_object* v___x_1243_; 
v___x_1243_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(v_x_1239_, v_isolateStderr_1240_, v___y_1241_);
return v___x_1243_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___boxed(lean_object* v_00_u03b1_1244_, lean_object* v_x_1245_, lean_object* v_isolateStderr_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
uint8_t v_isolateStderr_boxed_1249_; lean_object* v_res_1250_; 
v_isolateStderr_boxed_1249_ = lean_unbox(v_isolateStderr_1246_);
v_res_1250_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3(v_00_u03b1_1244_, v_x_1245_, v_isolateStderr_boxed_1249_, v___y_1247_);
lean_dec_ref(v___y_1247_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11(lean_object* v_msgData_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
lean_object* v___x_1255_; 
v___x_1255_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(v_msgData_1251_, v___y_1253_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___boxed(lean_object* v_msgData_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_){
_start:
{
lean_object* v_res_1260_; 
v_res_1260_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11(v_msgData_1256_, v___y_1257_, v___y_1258_);
lean_dec(v___y_1258_);
lean_dec_ref(v___y_1257_);
return v_res_1260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__0(lean_object* v_a_1261_){
_start:
{
lean_object* v_toSnapshotTreeM_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; 
v_toSnapshotTreeM_1262_ = lean_ctor_get(v_a_1261_, 1);
lean_inc_ref(v_toSnapshotTreeM_1262_);
lean_dec_ref(v_a_1261_);
v___x_1263_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1264_ = lean_apply_1(v_toSnapshotTreeM_1262_, v___x_1263_);
return v___x_1264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__1(lean_object* v_a_1265_){
_start:
{
lean_object* v_toSnapshot_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; 
v_toSnapshot_1266_ = lean_ctor_get(v_a_1265_, 0);
lean_inc_ref(v_toSnapshot_1266_);
lean_dec_ref(v_a_1265_);
v___x_1267_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1268_ = l_Lean_Language_Snapshot_transform(v_toSnapshot_1266_, v___x_1267_);
v___x_1269_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
v___x_1270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1268_);
lean_ctor_set(v___x_1270_, 1, v___x_1269_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__2(lean_object* v_a_1271_){
_start:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
v___x_1272_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1273_ = l_Lean_Language_Snapshot_transform(v_a_1271_, v___x_1272_);
v___x_1274_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
v___x_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1275_, 0, v___x_1273_);
lean_ctor_set(v___x_1275_, 1, v___x_1274_);
return v___x_1275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(lean_object* v_opts_1276_, lean_object* v_opt_1277_){
_start:
{
lean_object* v_name_1278_; lean_object* v_defValue_1279_; lean_object* v_map_1280_; lean_object* v___x_1281_; 
v_name_1278_ = lean_ctor_get(v_opt_1277_, 0);
v_defValue_1279_ = lean_ctor_get(v_opt_1277_, 1);
v_map_1280_ = lean_ctor_get(v_opts_1276_, 0);
v___x_1281_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1280_, v_name_1278_);
if (!lean_is_scalar(v___x_1281_))
{
lean_object* v_val_1282_; 
v_val_1282_ = lean_ctor_get(v___x_1281_, 0);
lean_inc(v_val_1282_);
lean_dec_ref_known(v___x_1281_, 1);
if (lean_obj_tag(v_val_1282_) == 3)
{
lean_object* v_v_1283_; 
v_v_1283_ = lean_ctor_get(v_val_1282_, 0);
lean_inc(v_v_1283_);
lean_dec_ref_known(v_val_1282_, 1);
return v_v_1283_;
}
else
{
lean_dec(v_val_1282_);
lean_inc(v_defValue_1279_);
return v_defValue_1279_;
}
}
else
{
lean_inc(v_defValue_1279_);
return v_defValue_1279_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3___boxed(lean_object* v_opts_1284_, lean_object* v_opt_1285_){
_start:
{
lean_object* v_res_1286_; 
v_res_1286_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(v_opts_1284_, v_opt_1285_);
lean_dec_ref(v_opt_1285_);
lean_dec_ref(v_opts_1284_);
return v_res_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__5(lean_object* v_a_1287_){
_start:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1288_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1289_ = l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go(v_a_1287_, v___x_1288_);
return v___x_1289_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3(void){
_start:
{
lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1295_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2));
v___x_1296_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1297_ = l_Lean_Name_append(v___x_1296_, v___x_1295_);
return v___x_1297_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4(lean_object* v___x_1298_, lean_object* v___x_1299_, uint8_t v_val_1300_, lean_object* v_val_1301_, lean_object* v_val_1302_, lean_object* v___x_1303_, uint8_t v___x_1304_, lean_object* v_a_1305_, lean_object* v_pos_1306_, lean_object* v___x_1307_, lean_object* v___x_1308_, lean_object* v_infoSt_1309_){
_start:
{
lean_object* v___y_1312_; lean_object* v_msgLog_1313_; lean_object* v___y_1319_; lean_object* v_trees_1351_; lean_object* v_size_1352_; uint8_t v___x_1353_; 
v_trees_1351_ = lean_ctor_get(v_infoSt_1309_, 2);
v_size_1352_ = lean_ctor_get(v_trees_1351_, 2);
v___x_1353_ = lean_nat_dec_lt(v___x_1307_, v_size_1352_);
if (v___x_1353_ == 0)
{
lean_object* v___x_1354_; 
v___x_1354_ = l_outOfBounds___redArg(v___x_1308_);
v___y_1319_ = v___x_1354_;
goto v___jp_1318_;
}
else
{
lean_object* v___x_1355_; 
v___x_1355_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1308_, v_trees_1351_, v___x_1307_);
v___y_1319_ = v___x_1355_;
goto v___jp_1318_;
}
v___jp_1311_:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; 
v___x_1314_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_msgLog_1313_);
v___x_1315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1315_, 0, v___y_1312_);
v___x_1316_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1316_, 0, v___x_1298_);
lean_ctor_set(v___x_1316_, 1, v___x_1314_);
lean_ctor_set(v___x_1316_, 2, v___x_1315_);
lean_ctor_set(v___x_1316_, 3, v___x_1299_);
lean_ctor_set_uint8(v___x_1316_, sizeof(void*)*4, v_val_1300_);
v___x_1317_ = lean_io_promise_resolve(v___x_1316_, v_val_1301_);
return v___x_1317_;
}
v___jp_1318_:
{
lean_object* v_scopes_1320_; lean_object* v___x_1321_; lean_object* v_opts_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; uint8_t v_hasTrace_1326_; 
v_scopes_1320_ = lean_ctor_get(v_val_1302_, 2);
v___x_1321_ = l_List_head_x21___redArg(v___x_1303_, v_scopes_1320_);
v_opts_1322_ = lean_ctor_get(v___x_1321_, 1);
lean_inc_ref(v_opts_1322_);
lean_dec(v___x_1321_);
v___x_1323_ = l_Lean_MessageLog_empty;
v___x_1324_ = l_Lean_inheritedTraceOptions;
v___x_1325_ = lean_st_ref_get(v___x_1324_);
v_hasTrace_1326_ = lean_ctor_get_uint8(v_opts_1322_, sizeof(void*)*1);
if (v_hasTrace_1326_ == 0)
{
lean_dec(v___x_1325_);
lean_dec_ref(v_opts_1322_);
v___y_1312_ = v___y_1319_;
v_msgLog_1313_ = v___x_1323_;
goto v___jp_1311_;
}
else
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; uint8_t v___x_1330_; 
v___x_1327_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2));
v___x_1328_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1329_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3);
v___x_1330_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1325_, v_opts_1322_, v___x_1329_);
lean_dec_ref(v_opts_1322_);
lean_dec(v___x_1325_);
if (v___x_1330_ == 0)
{
v___y_1312_ = v___y_1319_;
v_msgLog_1313_ = v___x_1323_;
goto v___jp_1311_;
}
else
{
lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1331_ = lean_box(0);
lean_inc_ref(v___y_1319_);
v___x_1332_ = l_Lean_Elab_InfoTree_format(v___y_1319_, v___x_1331_);
if (lean_ptr_tag(v___x_1332_) == 0)
{
lean_object* v_a_1333_; double v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v_toProcessingContext_1337_; lean_object* v_fileName_1338_; lean_object* v_fileMap_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; uint8_t v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v_a_1333_ = lean_ctor_get(v___x_1332_, 0);
lean_inc(v_a_1333_);
lean_dec_ref_known(v___x_1332_, 1);
v___x_1334_ = lean_float_of_bits(0ULL);
v___x_1335_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1336_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1336_, 0, v___x_1327_);
lean_ctor_set(v___x_1336_, 1, v___x_1331_);
lean_ctor_set(v___x_1336_, 2, v___x_1335_);
lean_ctor_set_float(v___x_1336_, sizeof(void*)*3, v___x_1334_);
lean_ctor_set_float(v___x_1336_, sizeof(void*)*3 + 8, v___x_1334_);
lean_ctor_set_uint8(v___x_1336_, sizeof(void*)*3 + 16, v___x_1304_);
v_toProcessingContext_1337_ = lean_ctor_get(v_a_1305_, 0);
v_fileName_1338_ = lean_ctor_get(v_toProcessingContext_1337_, 1);
v_fileMap_1339_ = lean_ctor_get(v_toProcessingContext_1337_, 2);
v___x_1340_ = l_Lean_MessageData_nil;
v___x_1341_ = l_Lean_MessageData_ofFormat(v_a_1333_);
v___x_1342_ = lean_unsigned_to_nat(1u);
v___x_1343_ = lean_mk_empty_array_with_capacity(v___x_1342_);
v___x_1344_ = lean_array_push(v___x_1343_, v___x_1341_);
v___x_1345_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1336_);
lean_ctor_set(v___x_1345_, 1, v___x_1340_);
lean_ctor_set(v___x_1345_, 2, v___x_1344_);
v___x_1346_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1346_, 0, v___x_1328_);
lean_ctor_set(v___x_1346_, 1, v___x_1345_);
lean_inc_ref(v_fileMap_1339_);
v___x_1347_ = l_Lean_FileMap_toPosition(v_fileMap_1339_, v_pos_1306_);
v___x_1348_ = 0;
lean_inc_ref(v_fileName_1338_);
v___x_1349_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1349_, 0, v_fileName_1338_);
lean_ctor_set(v___x_1349_, 1, v___x_1347_);
lean_ctor_set(v___x_1349_, 2, v___x_1331_);
lean_ctor_set(v___x_1349_, 3, v___x_1335_);
lean_ctor_set(v___x_1349_, 4, v___x_1346_);
lean_ctor_set_uint8(v___x_1349_, sizeof(void*)*5, v_val_1300_);
lean_ctor_set_uint8(v___x_1349_, sizeof(void*)*5 + 1, v___x_1348_);
lean_ctor_set_uint8(v___x_1349_, sizeof(void*)*5 + 2, v_val_1300_);
v___x_1350_ = l_Lean_MessageLog_add(v___x_1349_, v___x_1323_);
v___y_1312_ = v___y_1319_;
v_msgLog_1313_ = v___x_1350_;
goto v___jp_1311_;
}
else
{
lean_dec_ref_known(v___x_1332_, 1);
v___y_1312_ = v___y_1319_;
v_msgLog_1313_ = v___x_1323_;
goto v___jp_1311_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed(lean_object* v___x_1356_, lean_object* v___x_1357_, lean_object* v_val_1358_, lean_object* v_val_1359_, lean_object* v_val_1360_, lean_object* v___x_1361_, lean_object* v___x_1362_, lean_object* v_a_1363_, lean_object* v_pos_1364_, lean_object* v___x_1365_, lean_object* v___x_1366_, lean_object* v_infoSt_1367_, lean_object* v___y_1368_){
_start:
{
uint8_t v_val_35814__boxed_1369_; uint8_t v___x_35818__boxed_1370_; lean_object* v_res_1371_; 
v_val_35814__boxed_1369_ = lean_unbox(v_val_1358_);
v___x_35818__boxed_1370_ = lean_unbox(v___x_1362_);
v_res_1371_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4(v___x_1356_, v___x_1357_, v_val_35814__boxed_1369_, v_val_1359_, v_val_1360_, v___x_1361_, v___x_35818__boxed_1370_, v_a_1363_, v_pos_1364_, v___x_1365_, v___x_1366_, v_infoSt_1367_);
lean_dec_ref(v_infoSt_1367_);
lean_dec_ref(v___x_1366_);
lean_dec(v___x_1365_);
lean_dec(v_pos_1364_);
lean_dec_ref(v_a_1363_);
lean_dec_ref(v___x_1361_);
lean_dec_ref(v_val_1360_);
lean_dec(v_val_1359_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(lean_object* v___x_1372_, lean_object* v___x_1373_, lean_object* v___x_1374_, uint8_t v_val_1375_, lean_object* v_as_1376_, size_t v_sz_1377_, size_t v_i_1378_, lean_object* v_b_1379_){
_start:
{
uint8_t v___x_1381_; 
v___x_1381_ = lean_usize_dec_lt(v_i_1378_, v_sz_1377_);
if (v___x_1381_ == 0)
{
lean_dec_ref(v___x_1374_);
lean_dec_ref(v___x_1372_);
return v_b_1379_;
}
else
{
lean_object* v_snd_1382_; lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1400_; 
v_snd_1382_ = lean_ctor_get(v_b_1379_, 1);
v_isSharedCheck_1400_ = !lean_is_exclusive(v_b_1379_);
if (v_isSharedCheck_1400_ == 0)
{
lean_object* v_unused_1401_; 
v_unused_1401_ = lean_ctor_get(v_b_1379_, 0);
lean_dec(v_unused_1401_);
v___x_1384_ = v_b_1379_;
v_isShared_1385_ = v_isSharedCheck_1400_;
goto v_resetjp_1383_;
}
else
{
lean_inc(v_snd_1382_);
lean_dec(v_b_1379_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1400_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v_a_1386_; lean_object* v_msg_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1395_; 
v_a_1386_ = lean_array_uget_borrowed(v_as_1376_, v_i_1378_);
v_msg_1387_ = lean_ctor_get(v_a_1386_, 1);
v___x_1388_ = lean_box(0);
lean_inc_ref(v___x_1372_);
v___x_1389_ = l_Lean_FileMap_toPosition(v___x_1372_, v___x_1373_);
v___x_1390_ = 0;
v___x_1391_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1387_);
lean_inc_ref(v___x_1374_);
v___x_1392_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1392_, 0, v___x_1374_);
lean_ctor_set(v___x_1392_, 1, v___x_1389_);
lean_ctor_set(v___x_1392_, 2, v___x_1388_);
lean_ctor_set(v___x_1392_, 3, v___x_1391_);
lean_ctor_set(v___x_1392_, 4, v_msg_1387_);
lean_ctor_set_uint8(v___x_1392_, sizeof(void*)*5, v_val_1375_);
lean_ctor_set_uint8(v___x_1392_, sizeof(void*)*5 + 1, v___x_1390_);
lean_ctor_set_uint8(v___x_1392_, sizeof(void*)*5 + 2, v_val_1375_);
v___x_1393_ = l_Lean_MessageLog_add(v___x_1392_, v_snd_1382_);
if (v_isShared_1385_ == 0)
{
lean_ctor_set(v___x_1384_, 1, v___x_1393_);
lean_ctor_set(v___x_1384_, 0, v___x_1388_);
v___x_1395_ = v___x_1384_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v___x_1388_);
lean_ctor_set(v_reuseFailAlloc_1399_, 1, v___x_1393_);
v___x_1395_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
size_t v___x_1396_; size_t v___x_1397_; 
v___x_1396_ = ((size_t)1ULL);
v___x_1397_ = lean_usize_add(v_i_1378_, v___x_1396_);
v_i_1378_ = v___x_1397_;
v_b_1379_ = v___x_1395_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9___boxed(lean_object* v___x_1402_, lean_object* v___x_1403_, lean_object* v___x_1404_, lean_object* v_val_1405_, lean_object* v_as_1406_, lean_object* v_sz_1407_, lean_object* v_i_1408_, lean_object* v_b_1409_, lean_object* v___y_1410_){
_start:
{
uint8_t v_val_35927__boxed_1411_; size_t v_sz_boxed_1412_; size_t v_i_boxed_1413_; lean_object* v_res_1414_; 
v_val_35927__boxed_1411_ = lean_unbox(v_val_1405_);
v_sz_boxed_1412_ = lean_unbox_usize(v_sz_1407_);
lean_dec(v_sz_1407_);
v_i_boxed_1413_ = lean_unbox_usize(v_i_1408_);
lean_dec(v_i_1408_);
v_res_1414_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(v___x_1402_, v___x_1403_, v___x_1404_, v_val_35927__boxed_1411_, v_as_1406_, v_sz_boxed_1412_, v_i_boxed_1413_, v_b_1409_);
lean_dec_ref(v_as_1406_);
lean_dec(v___x_1403_);
return v_res_1414_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(lean_object* v___x_1415_, lean_object* v___x_1416_, lean_object* v___x_1417_, uint8_t v_val_1418_, lean_object* v_as_1419_, size_t v_sz_1420_, size_t v_i_1421_, lean_object* v_b_1422_){
_start:
{
uint8_t v___x_1424_; 
v___x_1424_ = lean_usize_dec_lt(v_i_1421_, v_sz_1420_);
if (v___x_1424_ == 0)
{
lean_dec_ref(v___x_1417_);
lean_dec_ref(v___x_1415_);
return v_b_1422_;
}
else
{
lean_object* v_snd_1425_; lean_object* v___x_1427_; uint8_t v_isShared_1428_; uint8_t v_isSharedCheck_1443_; 
v_snd_1425_ = lean_ctor_get(v_b_1422_, 1);
v_isSharedCheck_1443_ = !lean_is_exclusive(v_b_1422_);
if (v_isSharedCheck_1443_ == 0)
{
lean_object* v_unused_1444_; 
v_unused_1444_ = lean_ctor_get(v_b_1422_, 0);
lean_dec(v_unused_1444_);
v___x_1427_ = v_b_1422_;
v_isShared_1428_ = v_isSharedCheck_1443_;
goto v_resetjp_1426_;
}
else
{
lean_inc(v_snd_1425_);
lean_dec(v_b_1422_);
v___x_1427_ = lean_box(0);
v_isShared_1428_ = v_isSharedCheck_1443_;
goto v_resetjp_1426_;
}
v_resetjp_1426_:
{
lean_object* v_a_1429_; lean_object* v_msg_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1438_; 
v_a_1429_ = lean_array_uget_borrowed(v_as_1419_, v_i_1421_);
v_msg_1430_ = lean_ctor_get(v_a_1429_, 1);
v___x_1431_ = lean_box(0);
lean_inc_ref(v___x_1415_);
v___x_1432_ = l_Lean_FileMap_toPosition(v___x_1415_, v___x_1416_);
v___x_1433_ = 0;
v___x_1434_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1430_);
lean_inc_ref(v___x_1417_);
v___x_1435_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1435_, 0, v___x_1417_);
lean_ctor_set(v___x_1435_, 1, v___x_1432_);
lean_ctor_set(v___x_1435_, 2, v___x_1431_);
lean_ctor_set(v___x_1435_, 3, v___x_1434_);
lean_ctor_set(v___x_1435_, 4, v_msg_1430_);
lean_ctor_set_uint8(v___x_1435_, sizeof(void*)*5, v_val_1418_);
lean_ctor_set_uint8(v___x_1435_, sizeof(void*)*5 + 1, v___x_1433_);
lean_ctor_set_uint8(v___x_1435_, sizeof(void*)*5 + 2, v_val_1418_);
v___x_1436_ = l_Lean_MessageLog_add(v___x_1435_, v_snd_1425_);
if (v_isShared_1428_ == 0)
{
lean_ctor_set(v___x_1427_, 1, v___x_1436_);
lean_ctor_set(v___x_1427_, 0, v___x_1431_);
v___x_1438_ = v___x_1427_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v___x_1431_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v___x_1436_);
v___x_1438_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
size_t v___x_1439_; size_t v___x_1440_; lean_object* v___x_1441_; 
v___x_1439_ = ((size_t)1ULL);
v___x_1440_ = lean_usize_add(v_i_1421_, v___x_1439_);
v___x_1441_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(v___x_1415_, v___x_1416_, v___x_1417_, v_val_1418_, v_as_1419_, v_sz_1420_, v___x_1440_, v___x_1438_);
return v___x_1441_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7___boxed(lean_object* v___x_1445_, lean_object* v___x_1446_, lean_object* v___x_1447_, lean_object* v_val_1448_, lean_object* v_as_1449_, lean_object* v_sz_1450_, lean_object* v_i_1451_, lean_object* v_b_1452_, lean_object* v___y_1453_){
_start:
{
uint8_t v_val_35979__boxed_1454_; size_t v_sz_boxed_1455_; size_t v_i_boxed_1456_; lean_object* v_res_1457_; 
v_val_35979__boxed_1454_ = lean_unbox(v_val_1448_);
v_sz_boxed_1455_ = lean_unbox_usize(v_sz_1450_);
lean_dec(v_sz_1450_);
v_i_boxed_1456_ = lean_unbox_usize(v_i_1451_);
lean_dec(v_i_1451_);
v_res_1457_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(v___x_1445_, v___x_1446_, v___x_1447_, v_val_35979__boxed_1454_, v_as_1449_, v_sz_boxed_1455_, v_i_boxed_1456_, v_b_1452_);
lean_dec_ref(v_as_1449_);
lean_dec(v___x_1446_);
return v_res_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(lean_object* v_init_1458_, lean_object* v___x_1459_, lean_object* v___x_1460_, lean_object* v___x_1461_, uint8_t v_val_1462_, lean_object* v_n_1463_, lean_object* v_b_1464_){
_start:
{
if (lean_ptr_tag(v_n_1463_) == 0)
{
lean_object* v_cs_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; size_t v_sz_1469_; size_t v___x_1470_; lean_object* v___x_1471_; lean_object* v_fst_1472_; 
v_cs_1466_ = lean_ctor_get(v_n_1463_, 0);
v___x_1467_ = lean_box(0);
v___x_1468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
lean_ctor_set(v___x_1468_, 1, v_b_1464_);
v_sz_1469_ = lean_array_size(v_cs_1466_);
v___x_1470_ = ((size_t)0ULL);
v___x_1471_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(v_init_1458_, v___x_1459_, v___x_1460_, v___x_1461_, v_val_1462_, v_cs_1466_, v_sz_1469_, v___x_1470_, v___x_1468_);
v_fst_1472_ = lean_ctor_get(v___x_1471_, 0);
if (!lean_is_scalar(v_fst_1472_))
{
lean_object* v_val_1475_; 
lean_inc_ref(v_fst_1472_);
lean_dec_ref(v___x_1471_);
v_val_1475_ = lean_ctor_get(v_fst_1472_, 0);
lean_inc(v_val_1475_);
lean_dec_ref_known(v_fst_1472_, 1);
return v_val_1475_;
}
else
{
lean_object* v_snd_1473_; lean_object* v___x_1474_; 
v_snd_1473_ = lean_ctor_get(v___x_1471_, 1);
lean_inc(v_snd_1473_);
lean_dec_ref(v___x_1471_);
v___x_1474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1474_, 0, v_snd_1473_);
return v___x_1474_;
}
}
else
{
lean_object* v_vs_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; size_t v_sz_1479_; size_t v___x_1480_; lean_object* v___x_1481_; lean_object* v_fst_1482_; 
v_vs_1476_ = lean_ctor_get(v_n_1463_, 0);
v___x_1477_ = lean_box(0);
v___x_1478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
lean_ctor_set(v___x_1478_, 1, v_b_1464_);
v_sz_1479_ = lean_array_size(v_vs_1476_);
v___x_1480_ = ((size_t)0ULL);
v___x_1481_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(v___x_1459_, v___x_1460_, v___x_1461_, v_val_1462_, v_vs_1476_, v_sz_1479_, v___x_1480_, v___x_1478_);
v_fst_1482_ = lean_ctor_get(v___x_1481_, 0);
if (!lean_is_scalar(v_fst_1482_))
{
lean_object* v_val_1485_; 
lean_inc_ref(v_fst_1482_);
lean_dec_ref(v___x_1481_);
v_val_1485_ = lean_ctor_get(v_fst_1482_, 0);
lean_inc(v_val_1485_);
lean_dec_ref_known(v_fst_1482_, 1);
return v_val_1485_;
}
else
{
lean_object* v_snd_1483_; lean_object* v___x_1484_; 
v_snd_1483_ = lean_ctor_get(v___x_1481_, 1);
lean_inc(v_snd_1483_);
lean_dec_ref(v___x_1481_);
v___x_1484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1484_, 0, v_snd_1483_);
return v___x_1484_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(lean_object* v_init_1486_, lean_object* v___x_1487_, lean_object* v___x_1488_, lean_object* v___x_1489_, uint8_t v_val_1490_, lean_object* v_as_1491_, size_t v_sz_1492_, size_t v_i_1493_, lean_object* v_b_1494_){
_start:
{
uint8_t v___x_1496_; 
v___x_1496_ = lean_usize_dec_lt(v_i_1493_, v_sz_1492_);
if (v___x_1496_ == 0)
{
lean_dec_ref(v___x_1489_);
lean_dec_ref(v___x_1487_);
return v_b_1494_;
}
else
{
lean_object* v_snd_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1515_; 
v_snd_1497_ = lean_ctor_get(v_b_1494_, 1);
v_isSharedCheck_1515_ = !lean_is_exclusive(v_b_1494_);
if (v_isSharedCheck_1515_ == 0)
{
lean_object* v_unused_1516_; 
v_unused_1516_ = lean_ctor_get(v_b_1494_, 0);
lean_dec(v_unused_1516_);
v___x_1499_ = v_b_1494_;
v_isShared_1500_ = v_isSharedCheck_1515_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_snd_1497_);
lean_dec(v_b_1494_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1515_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
lean_object* v___x_1501_; lean_object* v_a_1502_; lean_object* v___x_1503_; 
v___x_1501_ = lean_box(0);
v_a_1502_ = lean_array_uget_borrowed(v_as_1491_, v_i_1493_);
lean_inc(v_snd_1497_);
lean_inc_ref(v___x_1489_);
lean_inc_ref(v___x_1487_);
v___x_1503_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1486_, v___x_1487_, v___x_1488_, v___x_1489_, v_val_1490_, v_a_1502_, v_snd_1497_);
if (lean_ptr_tag(v___x_1503_) == 0)
{
lean_object* v___x_1504_; lean_object* v___x_1506_; 
lean_dec_ref(v___x_1489_);
lean_dec_ref(v___x_1487_);
v___x_1504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1503_);
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 0, v___x_1504_);
v___x_1506_ = v___x_1499_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v___x_1504_);
lean_ctor_set(v_reuseFailAlloc_1507_, 1, v_snd_1497_);
v___x_1506_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
return v___x_1506_;
}
}
else
{
lean_object* v_a_1508_; lean_object* v___x_1510_; 
lean_dec(v_snd_1497_);
v_a_1508_ = lean_ctor_get(v___x_1503_, 0);
lean_inc(v_a_1508_);
lean_dec_ref_known(v___x_1503_, 1);
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 1, v_a_1508_);
lean_ctor_set(v___x_1499_, 0, v___x_1501_);
v___x_1510_ = v___x_1499_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1514_; 
v_reuseFailAlloc_1514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1514_, 0, v___x_1501_);
lean_ctor_set(v_reuseFailAlloc_1514_, 1, v_a_1508_);
v___x_1510_ = v_reuseFailAlloc_1514_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
size_t v___x_1511_; size_t v___x_1512_; 
v___x_1511_ = ((size_t)1ULL);
v___x_1512_ = lean_usize_add(v_i_1493_, v___x_1511_);
v_i_1493_ = v___x_1512_;
v_b_1494_ = v___x_1510_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6___boxed(lean_object* v_init_1517_, lean_object* v___x_1518_, lean_object* v___x_1519_, lean_object* v___x_1520_, lean_object* v_val_1521_, lean_object* v_as_1522_, lean_object* v_sz_1523_, lean_object* v_i_1524_, lean_object* v_b_1525_, lean_object* v___y_1526_){
_start:
{
uint8_t v_val_36030__boxed_1527_; size_t v_sz_boxed_1528_; size_t v_i_boxed_1529_; lean_object* v_res_1530_; 
v_val_36030__boxed_1527_ = lean_unbox(v_val_1521_);
v_sz_boxed_1528_ = lean_unbox_usize(v_sz_1523_);
lean_dec(v_sz_1523_);
v_i_boxed_1529_ = lean_unbox_usize(v_i_1524_);
lean_dec(v_i_1524_);
v_res_1530_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(v_init_1517_, v___x_1518_, v___x_1519_, v___x_1520_, v_val_36030__boxed_1527_, v_as_1522_, v_sz_boxed_1528_, v_i_boxed_1529_, v_b_1525_);
lean_dec_ref(v_as_1522_);
lean_dec(v___x_1519_);
lean_dec_ref(v_init_1517_);
return v_res_1530_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4___boxed(lean_object* v_init_1531_, lean_object* v___x_1532_, lean_object* v___x_1533_, lean_object* v___x_1534_, lean_object* v_val_1535_, lean_object* v_n_1536_, lean_object* v_b_1537_, lean_object* v___y_1538_){
_start:
{
uint8_t v_val_36046__boxed_1539_; lean_object* v_res_1540_; 
v_val_36046__boxed_1539_ = lean_unbox(v_val_1535_);
v_res_1540_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1531_, v___x_1532_, v___x_1533_, v___x_1534_, v_val_36046__boxed_1539_, v_n_1536_, v_b_1537_);
lean_dec_ref(v_n_1536_);
lean_dec(v___x_1533_);
lean_dec_ref(v_init_1531_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(lean_object* v___x_1541_, lean_object* v___x_1542_, lean_object* v___x_1543_, uint8_t v_val_1544_, lean_object* v_as_1545_, size_t v_sz_1546_, size_t v_i_1547_, lean_object* v_b_1548_){
_start:
{
uint8_t v___x_1550_; 
v___x_1550_ = lean_usize_dec_lt(v_i_1547_, v_sz_1546_);
if (v___x_1550_ == 0)
{
lean_dec_ref(v___x_1543_);
lean_dec_ref(v___x_1541_);
return v_b_1548_;
}
else
{
lean_object* v_snd_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1569_; 
v_snd_1551_ = lean_ctor_get(v_b_1548_, 1);
v_isSharedCheck_1569_ = !lean_is_exclusive(v_b_1548_);
if (v_isSharedCheck_1569_ == 0)
{
lean_object* v_unused_1570_; 
v_unused_1570_ = lean_ctor_get(v_b_1548_, 0);
lean_dec(v_unused_1570_);
v___x_1553_ = v_b_1548_;
v_isShared_1554_ = v_isSharedCheck_1569_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_snd_1551_);
lean_dec(v_b_1548_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1569_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v_a_1555_; lean_object* v_msg_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; uint8_t v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1564_; 
v_a_1555_ = lean_array_uget_borrowed(v_as_1545_, v_i_1547_);
v_msg_1556_ = lean_ctor_get(v_a_1555_, 1);
v___x_1557_ = lean_box(0);
lean_inc_ref(v___x_1541_);
v___x_1558_ = l_Lean_FileMap_toPosition(v___x_1541_, v___x_1542_);
v___x_1559_ = 0;
v___x_1560_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1556_);
lean_inc_ref(v___x_1543_);
v___x_1561_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1561_, 0, v___x_1543_);
lean_ctor_set(v___x_1561_, 1, v___x_1558_);
lean_ctor_set(v___x_1561_, 2, v___x_1557_);
lean_ctor_set(v___x_1561_, 3, v___x_1560_);
lean_ctor_set(v___x_1561_, 4, v_msg_1556_);
lean_ctor_set_uint8(v___x_1561_, sizeof(void*)*5, v_val_1544_);
lean_ctor_set_uint8(v___x_1561_, sizeof(void*)*5 + 1, v___x_1559_);
lean_ctor_set_uint8(v___x_1561_, sizeof(void*)*5 + 2, v_val_1544_);
v___x_1562_ = l_Lean_MessageLog_add(v___x_1561_, v_snd_1551_);
if (v_isShared_1554_ == 0)
{
lean_ctor_set(v___x_1553_, 1, v___x_1562_);
lean_ctor_set(v___x_1553_, 0, v___x_1557_);
v___x_1564_ = v___x_1553_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v___x_1557_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v___x_1562_);
v___x_1564_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
size_t v___x_1565_; size_t v___x_1566_; 
v___x_1565_ = ((size_t)1ULL);
v___x_1566_ = lean_usize_add(v_i_1547_, v___x_1565_);
v_i_1547_ = v___x_1566_;
v_b_1548_ = v___x_1564_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9___boxed(lean_object* v___x_1571_, lean_object* v___x_1572_, lean_object* v___x_1573_, lean_object* v_val_1574_, lean_object* v_as_1575_, lean_object* v_sz_1576_, lean_object* v_i_1577_, lean_object* v_b_1578_, lean_object* v___y_1579_){
_start:
{
uint8_t v_val_36128__boxed_1580_; size_t v_sz_boxed_1581_; size_t v_i_boxed_1582_; lean_object* v_res_1583_; 
v_val_36128__boxed_1580_ = lean_unbox(v_val_1574_);
v_sz_boxed_1581_ = lean_unbox_usize(v_sz_1576_);
lean_dec(v_sz_1576_);
v_i_boxed_1582_ = lean_unbox_usize(v_i_1577_);
lean_dec(v_i_1577_);
v_res_1583_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(v___x_1571_, v___x_1572_, v___x_1573_, v_val_36128__boxed_1580_, v_as_1575_, v_sz_boxed_1581_, v_i_boxed_1582_, v_b_1578_);
lean_dec_ref(v_as_1575_);
lean_dec(v___x_1572_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(lean_object* v___x_1584_, lean_object* v___x_1585_, lean_object* v___x_1586_, uint8_t v_val_1587_, lean_object* v_as_1588_, size_t v_sz_1589_, size_t v_i_1590_, lean_object* v_b_1591_){
_start:
{
uint8_t v___x_1593_; 
v___x_1593_ = lean_usize_dec_lt(v_i_1590_, v_sz_1589_);
if (v___x_1593_ == 0)
{
lean_dec_ref(v___x_1586_);
lean_dec_ref(v___x_1584_);
return v_b_1591_;
}
else
{
lean_object* v_snd_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1612_; 
v_snd_1594_ = lean_ctor_get(v_b_1591_, 1);
v_isSharedCheck_1612_ = !lean_is_exclusive(v_b_1591_);
if (v_isSharedCheck_1612_ == 0)
{
lean_object* v_unused_1613_; 
v_unused_1613_ = lean_ctor_get(v_b_1591_, 0);
lean_dec(v_unused_1613_);
v___x_1596_ = v_b_1591_;
v_isShared_1597_ = v_isSharedCheck_1612_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_snd_1594_);
lean_dec(v_b_1591_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1612_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v_a_1598_; lean_object* v_msg_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; uint8_t v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1607_; 
v_a_1598_ = lean_array_uget_borrowed(v_as_1588_, v_i_1590_);
v_msg_1599_ = lean_ctor_get(v_a_1598_, 1);
v___x_1600_ = lean_box(0);
lean_inc_ref(v___x_1584_);
v___x_1601_ = l_Lean_FileMap_toPosition(v___x_1584_, v___x_1585_);
v___x_1602_ = 0;
v___x_1603_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1599_);
lean_inc_ref(v___x_1586_);
v___x_1604_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1604_, 0, v___x_1586_);
lean_ctor_set(v___x_1604_, 1, v___x_1601_);
lean_ctor_set(v___x_1604_, 2, v___x_1600_);
lean_ctor_set(v___x_1604_, 3, v___x_1603_);
lean_ctor_set(v___x_1604_, 4, v_msg_1599_);
lean_ctor_set_uint8(v___x_1604_, sizeof(void*)*5, v_val_1587_);
lean_ctor_set_uint8(v___x_1604_, sizeof(void*)*5 + 1, v___x_1602_);
lean_ctor_set_uint8(v___x_1604_, sizeof(void*)*5 + 2, v_val_1587_);
v___x_1605_ = l_Lean_MessageLog_add(v___x_1604_, v_snd_1594_);
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 1, v___x_1605_);
lean_ctor_set(v___x_1596_, 0, v___x_1600_);
v___x_1607_ = v___x_1596_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v___x_1605_);
v___x_1607_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
size_t v___x_1608_; size_t v___x_1609_; lean_object* v___x_1610_; 
v___x_1608_ = ((size_t)1ULL);
v___x_1609_ = lean_usize_add(v_i_1590_, v___x_1608_);
v___x_1610_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(v___x_1584_, v___x_1585_, v___x_1586_, v_val_1587_, v_as_1588_, v_sz_1589_, v___x_1609_, v___x_1607_);
return v___x_1610_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5___boxed(lean_object* v___x_1614_, lean_object* v___x_1615_, lean_object* v___x_1616_, lean_object* v_val_1617_, lean_object* v_as_1618_, lean_object* v_sz_1619_, lean_object* v_i_1620_, lean_object* v_b_1621_, lean_object* v___y_1622_){
_start:
{
uint8_t v_val_36180__boxed_1623_; size_t v_sz_boxed_1624_; size_t v_i_boxed_1625_; lean_object* v_res_1626_; 
v_val_36180__boxed_1623_ = lean_unbox(v_val_1617_);
v_sz_boxed_1624_ = lean_unbox_usize(v_sz_1619_);
lean_dec(v_sz_1619_);
v_i_boxed_1625_ = lean_unbox_usize(v_i_1620_);
lean_dec(v_i_1620_);
v_res_1626_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(v___x_1614_, v___x_1615_, v___x_1616_, v_val_36180__boxed_1623_, v_as_1618_, v_sz_boxed_1624_, v_i_boxed_1625_, v_b_1621_);
lean_dec_ref(v_as_1618_);
lean_dec(v___x_1615_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(lean_object* v___x_1627_, lean_object* v___x_1628_, lean_object* v___x_1629_, uint8_t v_val_1630_, lean_object* v_t_1631_, lean_object* v_init_1632_){
_start:
{
lean_object* v_root_1634_; lean_object* v_tail_1635_; lean_object* v___x_1636_; 
v_root_1634_ = lean_ctor_get(v_t_1631_, 0);
v_tail_1635_ = lean_ctor_get(v_t_1631_, 1);
lean_inc_ref(v___x_1629_);
lean_inc_ref(v___x_1627_);
lean_inc_ref(v_init_1632_);
v___x_1636_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1632_, v___x_1627_, v___x_1628_, v___x_1629_, v_val_1630_, v_root_1634_, v_init_1632_);
lean_dec_ref(v_init_1632_);
if (lean_ptr_tag(v___x_1636_) == 0)
{
lean_object* v_a_1637_; 
lean_dec_ref(v___x_1629_);
lean_dec_ref(v___x_1627_);
v_a_1637_ = lean_ctor_get(v___x_1636_, 0);
lean_inc(v_a_1637_);
lean_dec_ref_known(v___x_1636_, 1);
return v_a_1637_;
}
else
{
lean_object* v_a_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; size_t v_sz_1641_; size_t v___x_1642_; lean_object* v___x_1643_; lean_object* v_fst_1644_; 
v_a_1638_ = lean_ctor_get(v___x_1636_, 0);
lean_inc(v_a_1638_);
lean_dec_ref_known(v___x_1636_, 1);
v___x_1639_ = lean_box(0);
v___x_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1639_);
lean_ctor_set(v___x_1640_, 1, v_a_1638_);
v_sz_1641_ = lean_array_size(v_tail_1635_);
v___x_1642_ = ((size_t)0ULL);
v___x_1643_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(v___x_1627_, v___x_1628_, v___x_1629_, v_val_1630_, v_tail_1635_, v_sz_1641_, v___x_1642_, v___x_1640_);
v_fst_1644_ = lean_ctor_get(v___x_1643_, 0);
if (!lean_is_scalar(v_fst_1644_))
{
lean_object* v_val_1646_; 
lean_inc_ref(v_fst_1644_);
lean_dec_ref(v___x_1643_);
v_val_1646_ = lean_ctor_get(v_fst_1644_, 0);
lean_inc(v_val_1646_);
lean_dec_ref_known(v_fst_1644_, 1);
return v_val_1646_;
}
else
{
lean_object* v_snd_1645_; 
v_snd_1645_ = lean_ctor_get(v___x_1643_, 1);
lean_inc(v_snd_1645_);
lean_dec_ref(v___x_1643_);
return v_snd_1645_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4___boxed(lean_object* v___x_1647_, lean_object* v___x_1648_, lean_object* v___x_1649_, lean_object* v_val_1650_, lean_object* v_t_1651_, lean_object* v_init_1652_, lean_object* v___y_1653_){
_start:
{
uint8_t v_val_36231__boxed_1654_; lean_object* v_res_1655_; 
v_val_36231__boxed_1654_ = lean_unbox(v_val_1650_);
v_res_1655_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(v___x_1647_, v___x_1648_, v___x_1649_, v_val_36231__boxed_1654_, v_t_1651_, v_init_1652_);
lean_dec_ref(v_t_1651_);
lean_dec(v___x_1648_);
return v_res_1655_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0(void){
_start:
{
lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; 
v___x_1656_ = lean_unsigned_to_nat(1u);
v___x_1657_ = l_Lean_firstFrontendMacroScope;
v___x_1658_ = lean_nat_add(v___x_1657_, v___x_1656_);
return v___x_1658_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4(void){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1665_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_1666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1665_);
return v___x_1666_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5(void){
_start:
{
lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1667_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4);
v___x_1668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1667_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3(lean_object* v_a_1669_, lean_object* v_opts_1670_, lean_object* v___x_1671_, lean_object* v___x_1672_, lean_object* v___x_1673_, size_t v___x_1674_, uint8_t v___x_1675_, lean_object* v_env_1676_, lean_object* v___x_1677_, lean_object* v___x_1678_, lean_object* v_pos_1679_, uint8_t v_val_1680_, lean_object* v___x_1681_, lean_object* v___x_1682_, lean_object* v___x_1683_, lean_object* v___x_1684_, lean_object* v___x_1685_, uint8_t v___x_1686_, lean_object* v_x_1687_){
_start:
{
lean_object* v_toProcessingContext_1689_; lean_object* v_fileName_1690_; lean_object* v_fileMap_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; uint16_t v___x_1696_; uint8_t v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v_fileName_1716_; lean_object* v_fileMap_1717_; lean_object* v_currNamespace_1718_; lean_object* v_openDecls_1719_; lean_object* v_initHeartbeats_1720_; lean_object* v_maxHeartbeats_1721_; lean_object* v_quotContext_1722_; lean_object* v_currMacroScope_1723_; lean_object* v_cancelTk_x3f_1724_; lean_object* v_inheritedTraceOptions_1725_; lean_object* v_currRecDepth_1726_; lean_object* v_ref_1727_; uint8_t v_suppressElabErrors_1728_; uint8_t v_checkDeprecated_1729_; uint8_t v_isRecordingDeps_1730_; lean_object* v___x_1747_; lean_object* v___x_1748_; uint8_t v___y_1750_; lean_object* v_env_1771_; uint8_t v___x_1772_; uint16_t v___x_1773_; uint16_t v___x_1774_; uint16_t v___x_1775_; uint8_t v___x_1776_; 
v_toProcessingContext_1689_ = lean_ctor_get(v_a_1669_, 0);
v_fileName_1690_ = lean_ctor_get(v_toProcessingContext_1689_, 1);
v_fileMap_1691_ = lean_ctor_get(v_toProcessingContext_1689_, 2);
v___x_1692_ = lean_box(0);
v___x_1693_ = l_Lean_Core_getMaxHeartbeats(v_opts_1670_);
v___x_1694_ = l_Lean_firstFrontendMacroScope;
v___x_1695_ = lean_box(0);
v___x_1696_ = l_Lean_OptionFlags_ofOptions(v_opts_1670_);
v___x_1697_ = 0;
v___x_1698_ = lean_unsigned_to_nat(1u);
v___x_1699_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_1700_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
lean_inc(v___x_1671_);
v___x_1701_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1701_, 0, v___x_1671_);
lean_ctor_set(v___x_1701_, 1, v___x_1698_);
lean_ctor_set(v___x_1701_, 2, v___x_1692_);
v___x_1702_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4);
v___x_1703_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5);
v___x_1704_ = lean_mk_empty_array_with_capacity(v___x_1672_);
v___x_1705_ = l_Lean_Options_empty;
lean_inc_n(v___x_1672_, 5);
lean_inc_ref_n(v___x_1704_, 5);
v___x_1706_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1706_, 0, v___x_1704_);
lean_ctor_set(v___x_1706_, 1, v___x_1705_);
lean_ctor_set(v___x_1706_, 2, v___x_1704_);
lean_ctor_set(v___x_1706_, 3, v___x_1672_);
lean_ctor_set(v___x_1706_, 4, v___x_1672_);
lean_ctor_set(v___x_1706_, 5, v___x_1672_);
lean_ctor_set(v___x_1706_, 6, v___x_1704_);
lean_ctor_set(v___x_1706_, 7, v___x_1704_);
v___x_1707_ = lean_mk_empty_array_with_capacity(v___x_1673_);
lean_inc_ref(v___x_1707_);
v___x_1708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1707_);
v___x_1709_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1709_, 0, v___x_1708_);
lean_ctor_set(v___x_1709_, 1, v___x_1707_);
lean_ctor_set(v___x_1709_, 2, v___x_1672_);
lean_ctor_set(v___x_1709_, 3, v___x_1672_);
lean_ctor_set_usize(v___x_1709_, 4, v___x_1674_);
v___x_1710_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_1709_, 2);
v___x_1711_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1711_, 0, v___x_1709_);
lean_ctor_set(v___x_1711_, 1, v___x_1709_);
lean_ctor_set(v___x_1711_, 2, v___x_1710_);
v___x_1712_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1712_, 0, v___x_1702_);
lean_ctor_set(v___x_1712_, 1, v___x_1702_);
lean_ctor_set(v___x_1712_, 2, v___x_1709_);
lean_ctor_set_uint8(v___x_1712_, sizeof(void*)*3, v___x_1675_);
lean_inc_ref(v___x_1677_);
v___x_1713_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1713_, 0, v_env_1676_);
lean_ctor_set(v___x_1713_, 1, v___x_1699_);
lean_ctor_set(v___x_1713_, 2, v___x_1700_);
lean_ctor_set(v___x_1713_, 3, v___x_1701_);
lean_ctor_set(v___x_1713_, 4, v___x_1677_);
lean_ctor_set(v___x_1713_, 5, v___x_1703_);
lean_ctor_set(v___x_1713_, 6, v___x_1706_);
lean_ctor_set(v___x_1713_, 7, v___x_1711_);
lean_ctor_set(v___x_1713_, 8, v___x_1712_);
lean_ctor_set(v___x_1713_, 9, v___x_1704_);
v___x_1714_ = lean_st_mk_ref(v___x_1713_);
v___x_1747_ = lean_st_ref_get(v___x_1684_);
v___x_1748_ = lean_st_ref_get(v___x_1714_);
v_env_1771_ = lean_ctor_get(v___x_1748_, 0);
lean_inc_ref(v_env_1771_);
lean_dec(v___x_1748_);
v___x_1772_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1771_);
lean_dec_ref(v_env_1771_);
v___x_1773_ = 512;
v___x_1774_ = lean_uint16_land(v___x_1696_, v___x_1773_);
v___x_1775_ = 0;
v___x_1776_ = lean_uint16_dec_eq(v___x_1774_, v___x_1775_);
if (v___x_1776_ == 0)
{
if (v___x_1772_ == 0)
{
v___y_1750_ = v___x_1686_;
goto v___jp_1749_;
}
else
{
lean_inc(v___x_1672_);
lean_inc(v___x_1671_);
lean_inc_ref(v_fileMap_1691_);
lean_inc_ref(v_fileName_1690_);
v_fileName_1716_ = v_fileName_1690_;
v_fileMap_1717_ = v_fileMap_1691_;
v_currNamespace_1718_ = v___x_1671_;
v_openDecls_1719_ = v___x_1692_;
v_initHeartbeats_1720_ = v___x_1672_;
v_maxHeartbeats_1721_ = v___x_1693_;
v_quotContext_1722_ = v___x_1671_;
v_currMacroScope_1723_ = v___x_1694_;
v_cancelTk_x3f_1724_ = v___x_1685_;
v_inheritedTraceOptions_1725_ = v___x_1747_;
v_currRecDepth_1726_ = v___x_1672_;
v_ref_1727_ = v___x_1695_;
v_suppressElabErrors_1728_ = v_val_1680_;
v_checkDeprecated_1729_ = v___x_1697_;
v_isRecordingDeps_1730_ = v_val_1680_;
goto v___jp_1715_;
}
}
else
{
if (v___x_1772_ == 0)
{
lean_inc(v___x_1672_);
lean_inc(v___x_1671_);
lean_inc_ref(v_fileMap_1691_);
lean_inc_ref(v_fileName_1690_);
v_fileName_1716_ = v_fileName_1690_;
v_fileMap_1717_ = v_fileMap_1691_;
v_currNamespace_1718_ = v___x_1671_;
v_openDecls_1719_ = v___x_1692_;
v_initHeartbeats_1720_ = v___x_1672_;
v_maxHeartbeats_1721_ = v___x_1693_;
v_quotContext_1722_ = v___x_1671_;
v_currMacroScope_1723_ = v___x_1694_;
v_cancelTk_x3f_1724_ = v___x_1685_;
v_inheritedTraceOptions_1725_ = v___x_1747_;
v_currRecDepth_1726_ = v___x_1672_;
v_ref_1727_ = v___x_1695_;
v_suppressElabErrors_1728_ = v_val_1680_;
v_checkDeprecated_1729_ = v___x_1697_;
v_isRecordingDeps_1730_ = v_val_1680_;
goto v___jp_1715_;
}
else
{
v___y_1750_ = v_val_1680_;
goto v___jp_1749_;
}
}
v___jp_1715_:
{
lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
v___x_1731_ = l_Lean_maxRecDepth;
v___x_1732_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(v_opts_1670_, v___x_1731_);
lean_inc(v_currMacroScope_1723_);
lean_inc(v_openDecls_1719_);
v___x_1733_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1733_, 0, v_fileName_1716_);
lean_ctor_set(v___x_1733_, 1, v_fileMap_1717_);
lean_ctor_set(v___x_1733_, 2, v_opts_1670_);
lean_ctor_set(v___x_1733_, 3, v___x_1732_);
lean_ctor_set(v___x_1733_, 4, v_currNamespace_1718_);
lean_ctor_set(v___x_1733_, 5, v_openDecls_1719_);
lean_ctor_set(v___x_1733_, 6, v_initHeartbeats_1720_);
lean_ctor_set(v___x_1733_, 7, v_maxHeartbeats_1721_);
lean_ctor_set(v___x_1733_, 8, v_quotContext_1722_);
lean_ctor_set(v___x_1733_, 9, v_currMacroScope_1723_);
lean_ctor_set(v___x_1733_, 10, v_cancelTk_x3f_1724_);
lean_ctor_set(v___x_1733_, 11, v_inheritedTraceOptions_1725_);
lean_inc(v_ref_1727_);
v___x_1734_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
lean_ctor_set(v___x_1734_, 1, v_currRecDepth_1726_);
lean_ctor_set(v___x_1734_, 2, v_ref_1727_);
lean_ctor_set_uint16(v___x_1734_, sizeof(void*)*3, v___x_1696_);
lean_ctor_set_uint8(v___x_1734_, sizeof(void*)*3 + 2, v_suppressElabErrors_1728_);
lean_ctor_set_uint8(v___x_1734_, sizeof(void*)*3 + 3, v_checkDeprecated_1729_);
lean_ctor_set_uint8(v___x_1734_, sizeof(void*)*3 + 4, v_isRecordingDeps_1730_);
v___x_1735_ = l_Lean_Language_SnapshotTree_trace(v___x_1678_, v___x_1734_, v___x_1714_);
lean_dec_ref_known(v___x_1734_, 3);
if (lean_ptr_tag(v___x_1735_) == 0)
{
lean_object* v___x_1736_; lean_object* v_traceState_1737_; lean_object* v_traces_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
lean_dec_ref_known(v___x_1735_, 1);
lean_dec_ref(v___x_1683_);
v___x_1736_ = lean_st_ref_get(v___x_1714_);
lean_dec(v___x_1714_);
v_traceState_1737_ = lean_ctor_get(v___x_1736_, 4);
lean_inc_ref(v_traceState_1737_);
lean_dec(v___x_1736_);
v_traces_1738_ = lean_ctor_get(v_traceState_1737_, 0);
lean_inc_ref(v_traces_1738_);
lean_dec_ref(v_traceState_1737_);
v___x_1739_ = l_Lean_MessageLog_empty;
lean_inc_ref(v_fileName_1690_);
lean_inc_ref(v_fileMap_1691_);
v___x_1740_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(v_fileMap_1691_, v_pos_1679_, v_fileName_1690_, v_val_1680_, v_traces_1738_, v___x_1739_);
lean_dec_ref(v_traces_1738_);
v___x_1741_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v___x_1740_);
v___x_1742_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1742_, 0, v___x_1681_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
lean_ctor_set(v___x_1742_, 2, v___x_1682_);
lean_ctor_set(v___x_1742_, 3, v___x_1677_);
lean_ctor_set_uint8(v___x_1742_, sizeof(void*)*4, v_val_1680_);
v___x_1743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1742_);
lean_ctor_set(v___x_1743_, 1, v___x_1704_);
v___x_1744_ = lean_task_pure(v___x_1743_);
return v___x_1744_;
}
else
{
lean_object* v___x_1745_; lean_object* v___x_1746_; 
lean_dec_ref_known(v___x_1735_, 1);
lean_dec(v___x_1714_);
lean_dec(v___x_1682_);
lean_dec_ref(v___x_1681_);
lean_dec_ref(v___x_1677_);
v___x_1745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1683_);
lean_ctor_set(v___x_1745_, 1, v___x_1704_);
v___x_1746_ = lean_task_pure(v___x_1745_);
return v___x_1746_;
}
}
v___jp_1749_:
{
lean_object* v___x_1751_; lean_object* v_env_1752_; lean_object* v_nextMacroScope_1753_; lean_object* v_ngen_1754_; lean_object* v_auxDeclNGen_1755_; lean_object* v_traceState_1756_; lean_object* v_recordedDeps_1757_; lean_object* v_messages_1758_; lean_object* v_infoState_1759_; lean_object* v_snapshotTasks_1760_; lean_object* v___x_1762_; uint8_t v_isShared_1763_; uint8_t v_isSharedCheck_1769_; 
v___x_1751_ = lean_st_ref_take(v___x_1714_);
v_env_1752_ = lean_ctor_get(v___x_1751_, 0);
v_nextMacroScope_1753_ = lean_ctor_get(v___x_1751_, 1);
v_ngen_1754_ = lean_ctor_get(v___x_1751_, 2);
v_auxDeclNGen_1755_ = lean_ctor_get(v___x_1751_, 3);
v_traceState_1756_ = lean_ctor_get(v___x_1751_, 4);
v_recordedDeps_1757_ = lean_ctor_get(v___x_1751_, 6);
v_messages_1758_ = lean_ctor_get(v___x_1751_, 7);
v_infoState_1759_ = lean_ctor_get(v___x_1751_, 8);
v_snapshotTasks_1760_ = lean_ctor_get(v___x_1751_, 9);
v_isSharedCheck_1769_ = !lean_is_exclusive(v___x_1751_);
if (v_isSharedCheck_1769_ == 0)
{
lean_object* v_unused_1770_; 
v_unused_1770_ = lean_ctor_get(v___x_1751_, 5);
lean_dec(v_unused_1770_);
v___x_1762_ = v___x_1751_;
v_isShared_1763_ = v_isSharedCheck_1769_;
goto v_resetjp_1761_;
}
else
{
lean_inc(v_snapshotTasks_1760_);
lean_inc(v_infoState_1759_);
lean_inc(v_messages_1758_);
lean_inc(v_recordedDeps_1757_);
lean_inc(v_traceState_1756_);
lean_inc(v_auxDeclNGen_1755_);
lean_inc(v_ngen_1754_);
lean_inc(v_nextMacroScope_1753_);
lean_inc(v_env_1752_);
lean_dec(v___x_1751_);
v___x_1762_ = lean_box(0);
v_isShared_1763_ = v_isSharedCheck_1769_;
goto v_resetjp_1761_;
}
v_resetjp_1761_:
{
lean_object* v___x_1764_; lean_object* v___x_1766_; 
v___x_1764_ = l_Lean_Kernel_enableDiag(v_env_1752_, v___y_1750_);
if (v_isShared_1763_ == 0)
{
lean_ctor_set(v___x_1762_, 5, v___x_1703_);
lean_ctor_set(v___x_1762_, 0, v___x_1764_);
v___x_1766_ = v___x_1762_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v___x_1764_);
lean_ctor_set(v_reuseFailAlloc_1768_, 1, v_nextMacroScope_1753_);
lean_ctor_set(v_reuseFailAlloc_1768_, 2, v_ngen_1754_);
lean_ctor_set(v_reuseFailAlloc_1768_, 3, v_auxDeclNGen_1755_);
lean_ctor_set(v_reuseFailAlloc_1768_, 4, v_traceState_1756_);
lean_ctor_set(v_reuseFailAlloc_1768_, 5, v___x_1703_);
lean_ctor_set(v_reuseFailAlloc_1768_, 6, v_recordedDeps_1757_);
lean_ctor_set(v_reuseFailAlloc_1768_, 7, v_messages_1758_);
lean_ctor_set(v_reuseFailAlloc_1768_, 8, v_infoState_1759_);
lean_ctor_set(v_reuseFailAlloc_1768_, 9, v_snapshotTasks_1760_);
v___x_1766_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
lean_object* v___x_1767_; 
v___x_1767_ = lean_st_ref_put(v___x_1714_, v___x_1766_);
lean_inc(v___x_1672_);
lean_inc(v___x_1671_);
lean_inc_ref(v_fileMap_1691_);
lean_inc_ref(v_fileName_1690_);
v_fileName_1716_ = v_fileName_1690_;
v_fileMap_1717_ = v_fileMap_1691_;
v_currNamespace_1718_ = v___x_1671_;
v_openDecls_1719_ = v___x_1692_;
v_initHeartbeats_1720_ = v___x_1672_;
v_maxHeartbeats_1721_ = v___x_1693_;
v_quotContext_1722_ = v___x_1671_;
v_currMacroScope_1723_ = v___x_1694_;
v_cancelTk_x3f_1724_ = v___x_1685_;
v_inheritedTraceOptions_1725_ = v___x_1747_;
v_currRecDepth_1726_ = v___x_1672_;
v_ref_1727_ = v___x_1695_;
v_suppressElabErrors_1728_ = v_val_1680_;
v_checkDeprecated_1729_ = v___x_1697_;
v_isRecordingDeps_1730_ = v_val_1680_;
goto v___jp_1715_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed(lean_object** _args){
lean_object* v_a_1777_ = _args[0];
lean_object* v_opts_1778_ = _args[1];
lean_object* v___x_1779_ = _args[2];
lean_object* v___x_1780_ = _args[3];
lean_object* v___x_1781_ = _args[4];
lean_object* v___x_1782_ = _args[5];
lean_object* v___x_1783_ = _args[6];
lean_object* v_env_1784_ = _args[7];
lean_object* v___x_1785_ = _args[8];
lean_object* v___x_1786_ = _args[9];
lean_object* v_pos_1787_ = _args[10];
lean_object* v_val_1788_ = _args[11];
lean_object* v___x_1789_ = _args[12];
lean_object* v___x_1790_ = _args[13];
lean_object* v___x_1791_ = _args[14];
lean_object* v___x_1792_ = _args[15];
lean_object* v___x_1793_ = _args[16];
lean_object* v___x_1794_ = _args[17];
lean_object* v_x_1795_ = _args[18];
lean_object* v___y_1796_ = _args[19];
_start:
{
size_t v___x_36291__boxed_1797_; uint8_t v___x_36292__boxed_1798_; uint8_t v_val_36295__boxed_1799_; uint8_t v___x_36301__boxed_1800_; lean_object* v_res_1801_; 
v___x_36291__boxed_1797_ = lean_unbox_usize(v___x_1782_);
lean_dec(v___x_1782_);
v___x_36292__boxed_1798_ = lean_unbox(v___x_1783_);
v_val_36295__boxed_1799_ = lean_unbox(v_val_1788_);
v___x_36301__boxed_1800_ = lean_unbox(v___x_1794_);
v_res_1801_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3(v_a_1777_, v_opts_1778_, v___x_1779_, v___x_1780_, v___x_1781_, v___x_36291__boxed_1797_, v___x_36292__boxed_1798_, v_env_1784_, v___x_1785_, v___x_1786_, v_pos_1787_, v_val_36295__boxed_1799_, v___x_1789_, v___x_1790_, v___x_1791_, v___x_1792_, v___x_1793_, v___x_36301__boxed_1800_, v_x_1795_);
lean_dec(v___x_1792_);
lean_dec(v_pos_1787_);
lean_dec(v___x_1781_);
lean_dec_ref(v_a_1777_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2(lean_object* v_a_1802_, lean_object* v___x_1803_, lean_object* v_parserState_1804_, lean_object* v_x_1805_){
_start:
{
lean_object* v_toProcessingContext_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; 
v_toProcessingContext_1806_ = lean_ctor_get(v_a_1802_, 0);
v___x_1807_ = l_Lean_MessageLog_empty;
lean_inc_ref(v_toProcessingContext_1806_);
v___x_1808_ = l_Lean_Parser_parseCommand(v_toProcessingContext_1806_, v___x_1803_, v_parserState_1804_, v___x_1807_);
return v___x_1808_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2___boxed(lean_object* v_a_1809_, lean_object* v___x_1810_, lean_object* v_parserState_1811_, lean_object* v_x_1812_){
_start:
{
lean_object* v_res_1813_; 
v_res_1813_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2(v_a_1809_, v___x_1810_, v_parserState_1811_, v_x_1812_);
lean_dec_ref(v_a_1809_);
return v_res_1813_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(lean_object* v_as_1815_, size_t v_i_1816_, size_t v_stop_1817_, lean_object* v_b_1818_){
_start:
{
uint8_t v___x_1820_; 
v___x_1820_ = lean_usize_dec_eq(v_i_1816_, v_stop_1817_);
if (v___x_1820_ == 0)
{
lean_object* v___f_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; size_t v___x_1824_; size_t v___x_1825_; 
v___f_1821_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___closed__0));
v___x_1822_ = lean_array_uget_borrowed(v_as_1815_, v_i_1816_);
lean_inc(v___x_1822_);
v___x_1823_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___f_1821_, v___x_1822_);
v___x_1824_ = ((size_t)1ULL);
v___x_1825_ = lean_usize_add(v_i_1816_, v___x_1824_);
v_i_1816_ = v___x_1825_;
v_b_1818_ = v___x_1823_;
goto _start;
}
else
{
return v_b_1818_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___boxed(lean_object* v_as_1827_, lean_object* v_i_1828_, lean_object* v_stop_1829_, lean_object* v_b_1830_, lean_object* v___y_1831_){
_start:
{
size_t v_i_boxed_1832_; size_t v_stop_boxed_1833_; lean_object* v_res_1834_; 
v_i_boxed_1832_ = lean_unbox_usize(v_i_1828_);
lean_dec(v_i_1828_);
v_stop_boxed_1833_ = lean_unbox_usize(v_stop_1829_);
lean_dec(v_stop_1829_);
v_res_1834_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_as_1827_, v_i_boxed_1832_, v_stop_boxed_1833_, v_b_1830_);
lean_dec_ref(v_as_1827_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0___boxed(lean_object* v_oldResult_1835_, lean_object* v_stx_1836_, lean_object* v_revCmds_1837_, lean_object* v_newParserState_1838_, lean_object* v_val_1839_, lean_object* v_sync_1840_, lean_object* v_val_1841_, lean_object* v_a_1842_, lean_object* v_oldNext_1843_, lean_object* v___y_1844_){
_start:
{
uint8_t v_sync_boxed_1845_; lean_object* v_res_1846_; 
v_sync_boxed_1845_ = lean_unbox(v_sync_1840_);
v_res_1846_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0(v_oldResult_1835_, v_stx_1836_, v_revCmds_1837_, v_newParserState_1838_, v_val_1839_, v_sync_boxed_1845_, v_val_1841_, v_a_1842_, v_oldNext_1843_);
lean_dec_ref(v_a_1842_);
return v_res_1846_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1(lean_object* v_val_1847_, lean_object* v_stx_1848_, lean_object* v_revCmds_1849_, lean_object* v_newParserState_1850_, lean_object* v_val_1851_, uint8_t v_sync_1852_, lean_object* v_val_1853_, lean_object* v_a_1854_, lean_object* v_oldResult_1855_){
_start:
{
lean_object* v_task_1857_; lean_object* v___x_1858_; lean_object* v___f_1859_; lean_object* v___x_1860_; uint8_t v___x_1861_; lean_object* v___x_1862_; 
v_task_1857_ = lean_ctor_get(v_val_1847_, 3);
lean_inc_ref(v_task_1857_);
lean_dec_ref(v_val_1847_);
v___x_1858_ = lean_box(v_sync_1852_);
lean_inc_ref(v_a_1854_);
v___f_1859_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0___boxed), 10, 8);
lean_closure_set(v___f_1859_, 0, v_oldResult_1855_);
lean_closure_set(v___f_1859_, 1, v_stx_1848_);
lean_closure_set(v___f_1859_, 2, v_revCmds_1849_);
lean_closure_set(v___f_1859_, 3, v_newParserState_1850_);
lean_closure_set(v___f_1859_, 4, v_val_1851_);
lean_closure_set(v___f_1859_, 5, v___x_1858_);
lean_closure_set(v___f_1859_, 6, v_val_1853_);
lean_closure_set(v___f_1859_, 7, v_a_1854_);
v___x_1860_ = lean_unsigned_to_nat(0u);
v___x_1861_ = 1;
v___x_1862_ = l_BaseIO_chainTask___redArg(v_task_1857_, v___f_1859_, v___x_1860_, v___x_1861_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1___boxed(lean_object* v_val_1863_, lean_object* v_stx_1864_, lean_object* v_revCmds_1865_, lean_object* v_newParserState_1866_, lean_object* v_val_1867_, lean_object* v_sync_1868_, lean_object* v_val_1869_, lean_object* v_a_1870_, lean_object* v_oldResult_1871_, lean_object* v___y_1872_){
_start:
{
uint8_t v_sync_boxed_1873_; lean_object* v_res_1874_; 
v_sync_boxed_1873_ = lean_unbox(v_sync_1868_);
v_res_1874_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1(v_val_1863_, v_stx_1864_, v_revCmds_1865_, v_newParserState_1866_, v_val_1867_, v_sync_boxed_1873_, v_val_1869_, v_a_1870_, v_oldResult_1871_);
lean_dec_ref(v_a_1870_);
return v_res_1874_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2(void){
_start:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; 
v___x_1882_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__1));
v___x_1883_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1884_ = l_Lean_Name_append(v___x_1883_, v___x_1882_);
return v___x_1884_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3(void){
_start:
{
lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1885_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_1886_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1886_, 0, v___x_1885_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(lean_object* v___x_1888_, lean_object* v_val_1889_, lean_object* v_fst_1890_, lean_object* v_revCmds_1891_, lean_object* v_fst_1892_, uint8_t v_val_1893_, lean_object* v_a_1894_, lean_object* v_snd_1895_, lean_object* v___x_1896_, uint8_t v___x_1897_, lean_object* v_fst_1898_, lean_object* v_val_1899_, lean_object* v_val_1900_, lean_object* v___x_1901_, lean_object* v___f_1902_, lean_object* v___f_1903_, lean_object* v___f_1904_, lean_object* v_pos_1905_, lean_object* v_cmdState_1906_, lean_object* v_val_1907_, lean_object* v___x_1908_, lean_object* v_opts_1909_, lean_object* v___x_1910_, lean_object* v_snd_1911_, lean_object* v_prom_1912_, lean_object* v_old_x3f_1913_, lean_object* v_parseCancelTk_1914_, lean_object* v_next_x3f_1915_){
_start:
{
lean_object* v___y_1918_; lean_object* v___y_1919_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v_snapshotTasks_1923_; lean_object* v_traceTask_1924_; lean_object* v___y_1935_; lean_object* v___y_1936_; lean_object* v___y_1937_; lean_object* v___y_1938_; lean_object* v___y_1939_; lean_object* v___y_1940_; size_t v___y_1946_; lean_object* v___y_1947_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v___y_1951_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v_env_1963_; lean_object* v_messages_1964_; lean_object* v_scopes_1965_; lean_object* v_infoState_1966_; lean_object* v_traceState_1967_; lean_object* v_snapshotTasks_1968_; lean_object* v_codeQualityEntryTasks_1969_; lean_object* v___y_1970_; lean_object* v___y_1971_; lean_object* v___y_1972_; lean_object* v___y_1973_; lean_object* v___y_1974_; lean_object* v_reportedCmdState_1975_; size_t v___y_2010_; lean_object* v___y_2011_; lean_object* v___y_2012_; lean_object* v___y_2013_; lean_object* v___y_2014_; lean_object* v___y_2015_; lean_object* v___y_2016_; lean_object* v___y_2017_; lean_object* v___y_2018_; lean_object* v___y_2019_; lean_object* v___y_2020_; lean_object* v___y_2021_; lean_object* v___y_2022_; lean_object* v___y_2023_; lean_object* v___y_2024_; lean_object* v___y_2025_; lean_object* v___y_2026_; lean_object* v___y_2027_; lean_object* v___y_2028_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2031_; lean_object* v_reportedCmdState_2032_; size_t v___y_2041_; lean_object* v___y_2042_; lean_object* v___y_2043_; lean_object* v___y_2044_; lean_object* v___y_2045_; lean_object* v___y_2046_; lean_object* v___y_2047_; lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v___y_2050_; lean_object* v___y_2051_; lean_object* v___y_2052_; lean_object* v___y_2053_; lean_object* v___y_2054_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2090_; 
if (!lean_is_scalar(v_next_x3f_1915_))
{
lean_object* v_toProcessingContext_2144_; lean_object* v_val_2145_; lean_object* v_pos_2146_; lean_object* v_endPos_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; 
v_toProcessingContext_2144_ = lean_ctor_get(v_a_1894_, 0);
v_val_2145_ = lean_ctor_get(v_next_x3f_1915_, 0);
v_pos_2146_ = lean_ctor_get(v_fst_1892_, 0);
v_endPos_2147_ = lean_ctor_get(v_toProcessingContext_2144_, 3);
v___x_2148_ = lean_box(0);
lean_inc(v_endPos_2147_);
lean_inc(v_pos_2146_);
v___x_2149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2149_, 0, v_pos_2146_);
lean_ctor_set(v___x_2149_, 1, v_endPos_2147_);
v___x_2150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2150_, 0, v___x_2149_);
v___x_2151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2151_, 0, v_parseCancelTk_1914_);
v___x_2152_ = l_IO_Promise_result_x21___redArg(v_val_2145_);
v___x_2153_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2153_, 0, v___x_2148_);
lean_ctor_set(v___x_2153_, 1, v___x_2150_);
lean_ctor_set(v___x_2153_, 2, v___x_2151_);
lean_ctor_set(v___x_2153_, 3, v___x_2152_);
v___x_2154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2153_);
v___y_2090_ = v___x_2154_;
goto v___jp_2089_;
}
else
{
lean_object* v___x_2143_; 
lean_dec_ref(v_parseCancelTk_1914_);
v___x_2143_ = lean_box(0);
v___y_2090_ = v___x_2143_;
goto v___jp_2089_;
}
v___jp_1917_:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; 
v___x_1925_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1925_, 0, v___y_1918_);
lean_ctor_set(v___x_1925_, 1, v___x_1888_);
lean_ctor_set(v___x_1925_, 2, v___y_1920_);
lean_ctor_set(v___x_1925_, 3, v_traceTask_1924_);
v___x_1926_ = lean_array_push(v_snapshotTasks_1923_, v___x_1925_);
v___x_1927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1927_, 0, v___y_1921_);
lean_ctor_set(v___x_1927_, 1, v___x_1926_);
v___x_1928_ = lean_io_promise_resolve(v___x_1927_, v_val_1889_);
if (lean_obj_tag(v_next_x3f_1915_) == 1)
{
lean_object* v_val_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; 
v_val_1929_ = lean_ctor_get(v_next_x3f_1915_, 0);
lean_inc(v_val_1929_);
lean_dec_ref_known(v_next_x3f_1915_, 1);
v___x_1930_ = lean_box(0);
v___x_1931_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1931_, 0, v_fst_1890_);
lean_ctor_set(v___x_1931_, 1, v_revCmds_1891_);
v___x_1932_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_1930_, v_fst_1892_, v___y_1922_, v_val_1929_, v_val_1893_, v___y_1919_, v___x_1931_, v_a_1894_);
return v___x_1932_;
}
else
{
lean_object* v___x_1933_; 
lean_dec_ref(v___y_1922_);
lean_dec_ref(v___y_1919_);
lean_dec(v_next_x3f_1915_);
lean_dec_ref(v_fst_1892_);
lean_dec(v_revCmds_1891_);
lean_dec(v_fst_1890_);
v___x_1933_ = lean_box(0);
return v___x_1933_;
}
}
v___jp_1934_:
{
lean_object* v_snapshotTasks_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; 
v_snapshotTasks_1941_ = lean_ctor_get(v___y_1940_, 10);
lean_inc_ref(v_snapshotTasks_1941_);
v___x_1942_ = lean_mk_empty_array_with_capacity(v___y_1936_);
lean_dec(v___y_1936_);
lean_inc_ref(v___y_1939_);
v___x_1943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1943_, 0, v___y_1939_);
lean_ctor_set(v___x_1943_, 1, v___x_1942_);
v___x_1944_ = lean_task_pure(v___x_1943_);
v___y_1918_ = v___y_1935_;
v___y_1919_ = v___y_1937_;
v___y_1920_ = v___y_1938_;
v___y_1921_ = v___y_1939_;
v___y_1922_ = v___y_1940_;
v_snapshotTasks_1923_ = v_snapshotTasks_1941_;
v_traceTask_1924_ = v___x_1944_;
goto v___jp_1917_;
}
v___jp_1945_:
{
lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v_opts_1985_; uint8_t v_hasTrace_1986_; 
v___x_1976_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_messages_1964_);
v___x_1977_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1977_, 0, v___y_1960_);
lean_ctor_set(v___x_1977_, 1, v___x_1976_);
lean_ctor_set(v___x_1977_, 2, v___y_1970_);
lean_ctor_set(v___x_1977_, 3, v_traceState_1967_);
lean_ctor_set_uint8(v___x_1977_, sizeof(void*)*4, v_val_1893_);
v___x_1978_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1978_, 0, v___x_1977_);
lean_ctor_set(v___x_1978_, 1, v_reportedCmdState_1975_);
lean_ctor_set(v___x_1978_, 2, v_codeQualityEntryTasks_1969_);
v___x_1979_ = lean_io_promise_resolve(v___x_1978_, v_val_1900_);
v___x_1980_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_1966_);
lean_inc(v___y_1973_);
v___x_1981_ = l_BaseIO_chainTask___redArg(v___x_1980_, v___y_1956_, v___y_1973_, v___x_1897_);
v___x_1982_ = l_Lean_inheritedTraceOptions;
v___x_1983_ = lean_st_ref_get(v___x_1982_);
v___x_1984_ = l_List_head_x21___redArg(v___x_1901_, v_scopes_1965_);
lean_dec(v_scopes_1965_);
lean_dec_ref(v___x_1901_);
v_opts_1985_ = lean_ctor_get(v___x_1984_, 1);
lean_inc_ref(v_opts_1985_);
lean_dec(v___x_1984_);
v_hasTrace_1986_ = lean_ctor_get_uint8(v_opts_1985_, sizeof(void*)*1);
if (v_hasTrace_1986_ == 0)
{
lean_dec_ref(v_opts_1985_);
lean_dec(v___x_1983_);
lean_dec(v___y_1974_);
lean_dec_ref(v___y_1972_);
lean_dec_ref(v___y_1971_);
lean_dec_ref(v_snapshotTasks_1968_);
lean_dec_ref(v_env_1963_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1955_);
lean_dec(v___y_1953_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1947_);
lean_dec(v_pos_1905_);
lean_dec_ref(v___f_1904_);
lean_dec_ref(v___f_1903_);
lean_dec_ref(v___f_1902_);
lean_dec(v___x_1896_);
v___y_1935_ = v___y_1954_;
v___y_1936_ = v___y_1973_;
v___y_1937_ = v___y_1958_;
v___y_1938_ = v___y_1959_;
v___y_1939_ = v___y_1961_;
v___y_1940_ = v___y_1962_;
goto v___jp_1934_;
}
else
{
lean_object* v___x_1987_; uint8_t v___x_1988_; 
v___x_1987_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2);
v___x_1988_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1983_, v_opts_1985_, v___x_1987_);
lean_dec(v___x_1983_);
if (v___x_1988_ == 0)
{
lean_dec_ref(v_opts_1985_);
lean_dec(v___y_1974_);
lean_dec_ref(v___y_1972_);
lean_dec_ref(v___y_1971_);
lean_dec_ref(v_snapshotTasks_1968_);
lean_dec_ref(v_env_1963_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1955_);
lean_dec(v___y_1953_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1947_);
lean_dec(v_pos_1905_);
lean_dec_ref(v___f_1904_);
lean_dec_ref(v___f_1903_);
lean_dec_ref(v___f_1902_);
lean_dec(v___x_1896_);
v___y_1935_ = v___y_1954_;
v___y_1936_ = v___y_1973_;
v___y_1937_ = v___y_1958_;
v___y_1938_ = v___y_1959_;
v___y_1939_ = v___y_1961_;
v___y_1940_ = v___y_1962_;
goto v___jp_1934_;
}
else
{
lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___f_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; 
lean_inc_n(v___y_1973_, 3);
v___x_1989_ = lean_task_map(v___f_1902_, v___y_1971_, v___y_1973_, v___x_1897_);
lean_inc_n(v___y_1959_, 3);
lean_inc_n(v___y_1955_, 2);
lean_inc_n(v___y_1974_, 2);
v___x_1990_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1990_, 0, v___y_1974_);
lean_ctor_set(v___x_1990_, 1, v___y_1955_);
lean_ctor_set(v___x_1990_, 2, v___y_1959_);
lean_ctor_set(v___x_1990_, 3, v___x_1989_);
v___x_1991_ = lean_task_map(v___f_1903_, v___y_1957_, v___y_1973_, v___x_1897_);
v___x_1992_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1992_, 0, v___y_1974_);
lean_ctor_set(v___x_1992_, 1, v___y_1955_);
lean_ctor_set(v___x_1992_, 2, v___y_1959_);
lean_ctor_set(v___x_1992_, 3, v___x_1991_);
v___x_1993_ = lean_task_map(v___f_1904_, v___y_1972_, v___y_1973_, v___x_1897_);
v___x_1994_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1994_, 0, v___y_1974_);
lean_ctor_set(v___x_1994_, 1, v___y_1955_);
lean_ctor_set(v___x_1994_, 2, v___y_1959_);
lean_ctor_set(v___x_1994_, 3, v___x_1993_);
v___x_1995_ = lean_unsigned_to_nat(3u);
v___x_1996_ = lean_mk_empty_array_with_capacity(v___x_1995_);
v___x_1997_ = lean_array_push(v___x_1996_, v___x_1990_);
v___x_1998_ = lean_array_push(v___x_1997_, v___x_1992_);
v___x_1999_ = lean_array_push(v___x_1998_, v___x_1994_);
v___x_2000_ = l_Array_append___redArg(v___x_1999_, v_snapshotTasks_1968_);
lean_inc_ref(v___y_1961_);
v___x_2001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2001_, 0, v___y_1961_);
lean_ctor_set(v___x_2001_, 1, v___x_2000_);
v___x_2002_ = lean_box_usize(v___y_1946_);
v___x_2003_ = lean_box(v___x_1897_);
v___x_2004_ = lean_box(v_val_1893_);
v___x_2005_ = lean_box(v___x_1988_);
lean_inc_ref(v___x_2001_);
lean_inc_ref(v___y_1948_);
lean_inc_ref(v_a_1894_);
v___f_2006_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed), 20, 18);
lean_closure_set(v___f_2006_, 0, v_a_1894_);
lean_closure_set(v___f_2006_, 1, v_opts_1985_);
lean_closure_set(v___f_2006_, 2, v___x_1896_);
lean_closure_set(v___f_2006_, 3, v___y_1947_);
lean_closure_set(v___f_2006_, 4, v___y_1953_);
lean_closure_set(v___f_2006_, 5, v___x_2002_);
lean_closure_set(v___f_2006_, 6, v___x_2003_);
lean_closure_set(v___f_2006_, 7, v_env_1963_);
lean_closure_set(v___f_2006_, 8, v___y_1948_);
lean_closure_set(v___f_2006_, 9, v___x_2001_);
lean_closure_set(v___f_2006_, 10, v_pos_1905_);
lean_closure_set(v___f_2006_, 11, v___x_2004_);
lean_closure_set(v___f_2006_, 12, v___y_1949_);
lean_closure_set(v___f_2006_, 13, v___y_1952_);
lean_closure_set(v___f_2006_, 14, v___y_1951_);
lean_closure_set(v___f_2006_, 15, v___x_1982_);
lean_closure_set(v___f_2006_, 16, v___y_1950_);
lean_closure_set(v___f_2006_, 17, v___x_2005_);
v___x_2007_ = l_Lean_Language_SnapshotTree_waitAll(v___x_2001_);
v___x_2008_ = lean_io_bind_task(v___x_2007_, v___f_2006_, v___y_1973_, v_val_1893_);
v___y_1918_ = v___y_1954_;
v___y_1919_ = v___y_1958_;
v___y_1920_ = v___y_1959_;
v___y_1921_ = v___y_1961_;
v___y_1922_ = v___y_1962_;
v_snapshotTasks_1923_ = v_snapshotTasks_1968_;
v_traceTask_1924_ = v___x_2008_;
goto v___jp_1917_;
}
}
}
v___jp_2009_:
{
lean_object* v_env_2033_; lean_object* v_messages_2034_; lean_object* v_scopes_2035_; lean_object* v_infoState_2036_; lean_object* v_traceState_2037_; lean_object* v_snapshotTasks_2038_; lean_object* v_codeQualityEntryTasks_2039_; 
v_env_2033_ = lean_ctor_get(v___y_2026_, 0);
lean_inc_ref(v_env_2033_);
v_messages_2034_ = lean_ctor_get(v___y_2026_, 1);
lean_inc_ref(v_messages_2034_);
v_scopes_2035_ = lean_ctor_get(v___y_2026_, 2);
lean_inc(v_scopes_2035_);
v_infoState_2036_ = lean_ctor_get(v___y_2026_, 8);
lean_inc_ref(v_infoState_2036_);
v_traceState_2037_ = lean_ctor_get(v___y_2026_, 9);
lean_inc_ref(v_traceState_2037_);
v_snapshotTasks_2038_ = lean_ctor_get(v___y_2026_, 10);
lean_inc_ref(v_snapshotTasks_2038_);
v_codeQualityEntryTasks_2039_ = lean_ctor_get(v___y_2026_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2039_);
v___y_1946_ = v___y_2010_;
v___y_1947_ = v___y_2011_;
v___y_1948_ = v___y_2012_;
v___y_1949_ = v___y_2013_;
v___y_1950_ = v___y_2015_;
v___y_1951_ = v___y_2014_;
v___y_1952_ = v___y_2016_;
v___y_1953_ = v___y_2017_;
v___y_1954_ = v___y_2018_;
v___y_1955_ = v___y_2019_;
v___y_1956_ = v___y_2020_;
v___y_1957_ = v___y_2021_;
v___y_1958_ = v___y_2022_;
v___y_1959_ = v___y_2023_;
v___y_1960_ = v___y_2024_;
v___y_1961_ = v___y_2025_;
v___y_1962_ = v___y_2026_;
v_env_1963_ = v_env_2033_;
v_messages_1964_ = v_messages_2034_;
v_scopes_1965_ = v_scopes_2035_;
v_infoState_1966_ = v_infoState_2036_;
v_traceState_1967_ = v_traceState_2037_;
v_snapshotTasks_1968_ = v_snapshotTasks_2038_;
v_codeQualityEntryTasks_1969_ = v_codeQualityEntryTasks_2039_;
v___y_1970_ = v___y_2027_;
v___y_1971_ = v___y_2028_;
v___y_1972_ = v___y_2029_;
v___y_1973_ = v___y_2030_;
v___y_1974_ = v___y_2031_;
v_reportedCmdState_1975_ = v_reportedCmdState_2032_;
goto v___jp_1945_;
}
v___jp_2040_:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___f_2061_; uint8_t v___x_2062_; 
v___x_2057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2057_, 0, v___y_2056_);
lean_ctor_set(v___x_2057_, 1, v_val_1899_);
lean_inc_ref(v___y_2044_);
lean_inc_n(v_pos_1905_, 2);
lean_inc(v_revCmds_1891_);
lean_inc(v_fst_1890_);
v___x_2058_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_fst_1890_, v_revCmds_1891_, v_cmdState_1906_, v_pos_1905_, v___x_2057_, v___y_2044_, v_a_1894_);
v___x_2059_ = lean_box(v_val_1893_);
v___x_2060_ = lean_box(v___x_1897_);
lean_inc(v___y_2043_);
lean_inc_ref(v_a_1894_);
lean_inc_ref(v___x_1901_);
lean_inc_ref(v___x_2058_);
lean_inc_ref(v___y_2046_);
lean_inc_ref(v___y_2047_);
v___f_2061_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed), 13, 11);
lean_closure_set(v___f_2061_, 0, v___y_2047_);
lean_closure_set(v___f_2061_, 1, v___y_2046_);
lean_closure_set(v___f_2061_, 2, v___x_2059_);
lean_closure_set(v___f_2061_, 3, v_val_1907_);
lean_closure_set(v___f_2061_, 4, v___x_2058_);
lean_closure_set(v___f_2061_, 5, v___x_1901_);
lean_closure_set(v___f_2061_, 6, v___x_2060_);
lean_closure_set(v___f_2061_, 7, v_a_1894_);
lean_closure_set(v___f_2061_, 8, v_pos_1905_);
lean_closure_set(v___f_2061_, 9, v___y_2043_);
lean_closure_set(v___f_2061_, 10, v___x_1908_);
v___x_2062_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1909_, v___x_1910_);
if (v___x_2062_ == 0)
{
lean_inc_ref(v___x_2058_);
lean_inc(v___y_2050_);
lean_inc(v___y_2049_);
lean_inc_ref(v___y_2048_);
lean_inc_ref(v___y_2047_);
lean_inc(v___y_2043_);
v___y_2010_ = v___y_2041_;
v___y_2011_ = v___y_2043_;
v___y_2012_ = v___y_2046_;
v___y_2013_ = v___y_2047_;
v___y_2014_ = v___y_2048_;
v___y_2015_ = v___y_2049_;
v___y_2016_ = v___y_2050_;
v___y_2017_ = v___y_2051_;
v___y_2018_ = v___y_2053_;
v___y_2019_ = v___y_2052_;
v___y_2020_ = v___f_2061_;
v___y_2021_ = v___y_2054_;
v___y_2022_ = v___y_2044_;
v___y_2023_ = v___y_2049_;
v___y_2024_ = v___y_2047_;
v___y_2025_ = v___y_2048_;
v___y_2026_ = v___x_2058_;
v___y_2027_ = v___y_2050_;
v___y_2028_ = v___y_2045_;
v___y_2029_ = v___y_2055_;
v___y_2030_ = v___y_2043_;
v___y_2031_ = v___y_2042_;
v_reportedCmdState_2032_ = v___x_2058_;
goto v___jp_2009_;
}
else
{
uint8_t v___x_2063_; 
lean_inc(v_fst_1890_);
v___x_2063_ = l_Lean_Parser_isTerminalCommand(v_fst_1890_);
if (v___x_2063_ == 0)
{
lean_object* v_env_2064_; lean_object* v_messages_2065_; lean_object* v_scopes_2066_; lean_object* v_infoState_2067_; lean_object* v_traceState_2068_; lean_object* v_snapshotTasks_2069_; lean_object* v_codeQualityEntryTasks_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; 
v_env_2064_ = lean_ctor_get(v___x_2058_, 0);
lean_inc_ref_n(v_env_2064_, 2);
v_messages_2065_ = lean_ctor_get(v___x_2058_, 1);
lean_inc_ref(v_messages_2065_);
v_scopes_2066_ = lean_ctor_get(v___x_2058_, 2);
lean_inc(v_scopes_2066_);
v_infoState_2067_ = lean_ctor_get(v___x_2058_, 8);
lean_inc_ref(v_infoState_2067_);
v_traceState_2068_ = lean_ctor_get(v___x_2058_, 9);
lean_inc_ref(v_traceState_2068_);
v_snapshotTasks_2069_ = lean_ctor_get(v___x_2058_, 10);
lean_inc_ref(v_snapshotTasks_2069_);
v_codeQualityEntryTasks_2070_ = lean_ctor_get(v___x_2058_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2070_);
v___x_2071_ = lean_mk_empty_array_with_capacity(v___y_2051_);
lean_inc_ref(v___x_2071_);
v___x_2072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2072_, 0, v___x_2071_);
lean_inc_n(v___y_2043_, 4);
v___x_2073_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2073_, 0, v___x_2072_);
lean_ctor_set(v___x_2073_, 1, v___x_2071_);
lean_ctor_set(v___x_2073_, 2, v___y_2043_);
lean_ctor_set(v___x_2073_, 3, v___y_2043_);
lean_ctor_set_usize(v___x_2073_, 4, v___y_2041_);
v___x_2074_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_2073_, 2);
v___x_2075_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2073_);
lean_ctor_set(v___x_2075_, 1, v___x_2073_);
lean_ctor_set(v___x_2075_, 2, v___x_2074_);
v___x_2076_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2077_ = l_Lean_Options_empty;
v___x_2078_ = lean_box(0);
v___x_2079_ = lean_mk_empty_array_with_capacity(v___y_2043_);
lean_inc_ref_n(v___x_2079_, 3);
lean_inc_n(v___x_1896_, 2);
v___x_2080_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v___x_2080_, 0, v___x_2076_);
lean_ctor_set(v___x_2080_, 1, v___x_2077_);
lean_ctor_set(v___x_2080_, 2, v___x_1896_);
lean_ctor_set(v___x_2080_, 3, v___x_2078_);
lean_ctor_set(v___x_2080_, 4, v___x_2078_);
lean_ctor_set(v___x_2080_, 5, v___x_2079_);
lean_ctor_set(v___x_2080_, 6, v___x_2079_);
lean_ctor_set(v___x_2080_, 7, v___x_2078_);
lean_ctor_set(v___x_2080_, 8, v___x_2078_);
lean_ctor_set(v___x_2080_, 9, v___x_2078_);
lean_ctor_set_uint8(v___x_2080_, sizeof(void*)*10, v_val_1893_);
lean_ctor_set_uint8(v___x_2080_, sizeof(void*)*10 + 1, v_val_1893_);
lean_ctor_set_uint8(v___x_2080_, sizeof(void*)*10 + 2, v_val_1893_);
v___x_2081_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2081_, 0, v___x_2080_);
lean_ctor_set(v___x_2081_, 1, v___x_2078_);
v___x_2082_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_2083_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
v___x_2084_ = l_Lean_DeclNameGenerator_ofPrefix(v___x_1896_);
v___x_2085_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2086_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2086_, 0, v___x_2085_);
lean_ctor_set(v___x_2086_, 1, v___x_2085_);
lean_ctor_set(v___x_2086_, 2, v___x_2073_);
lean_ctor_set_uint8(v___x_2086_, sizeof(void*)*3, v___x_1897_);
v___x_2087_ = lean_box(0);
lean_inc_ref(v___y_2046_);
v___x_2088_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2088_, 0, v_env_2064_);
lean_ctor_set(v___x_2088_, 1, v___x_2075_);
lean_ctor_set(v___x_2088_, 2, v___x_2081_);
lean_ctor_set(v___x_2088_, 3, v___x_2074_);
lean_ctor_set(v___x_2088_, 4, v___x_2082_);
lean_ctor_set(v___x_2088_, 5, v___y_2043_);
lean_ctor_set(v___x_2088_, 6, v___x_2083_);
lean_ctor_set(v___x_2088_, 7, v___x_2084_);
lean_ctor_set(v___x_2088_, 8, v___x_2086_);
lean_ctor_set(v___x_2088_, 9, v___y_2046_);
lean_ctor_set(v___x_2088_, 10, v___x_2079_);
lean_ctor_set(v___x_2088_, 11, v___x_2087_);
lean_ctor_set(v___x_2088_, 12, v___x_2079_);
lean_inc(v___y_2050_);
lean_inc_ref(v___y_2048_);
lean_inc(v___y_2049_);
lean_inc_ref(v___y_2047_);
v___y_1946_ = v___y_2041_;
v___y_1947_ = v___y_2043_;
v___y_1948_ = v___y_2046_;
v___y_1949_ = v___y_2047_;
v___y_1950_ = v___y_2049_;
v___y_1951_ = v___y_2048_;
v___y_1952_ = v___y_2050_;
v___y_1953_ = v___y_2051_;
v___y_1954_ = v___y_2053_;
v___y_1955_ = v___y_2052_;
v___y_1956_ = v___f_2061_;
v___y_1957_ = v___y_2054_;
v___y_1958_ = v___y_2044_;
v___y_1959_ = v___y_2049_;
v___y_1960_ = v___y_2047_;
v___y_1961_ = v___y_2048_;
v___y_1962_ = v___x_2058_;
v_env_1963_ = v_env_2064_;
v_messages_1964_ = v_messages_2065_;
v_scopes_1965_ = v_scopes_2066_;
v_infoState_1966_ = v_infoState_2067_;
v_traceState_1967_ = v_traceState_2068_;
v_snapshotTasks_1968_ = v_snapshotTasks_2069_;
v_codeQualityEntryTasks_1969_ = v_codeQualityEntryTasks_2070_;
v___y_1970_ = v___y_2050_;
v___y_1971_ = v___y_2045_;
v___y_1972_ = v___y_2055_;
v___y_1973_ = v___y_2043_;
v___y_1974_ = v___y_2042_;
v_reportedCmdState_1975_ = v___x_2088_;
goto v___jp_1945_;
}
else
{
lean_inc_ref(v___x_2058_);
lean_inc(v___y_2050_);
lean_inc(v___y_2049_);
lean_inc_ref(v___y_2048_);
lean_inc_ref(v___y_2047_);
lean_inc(v___y_2043_);
v___y_2010_ = v___y_2041_;
v___y_2011_ = v___y_2043_;
v___y_2012_ = v___y_2046_;
v___y_2013_ = v___y_2047_;
v___y_2014_ = v___y_2048_;
v___y_2015_ = v___y_2049_;
v___y_2016_ = v___y_2050_;
v___y_2017_ = v___y_2051_;
v___y_2018_ = v___y_2053_;
v___y_2019_ = v___y_2052_;
v___y_2020_ = v___f_2061_;
v___y_2021_ = v___y_2054_;
v___y_2022_ = v___y_2044_;
v___y_2023_ = v___y_2049_;
v___y_2024_ = v___y_2047_;
v___y_2025_ = v___y_2048_;
v___y_2026_ = v___x_2058_;
v___y_2027_ = v___y_2050_;
v___y_2028_ = v___y_2045_;
v___y_2029_ = v___y_2055_;
v___y_2030_ = v___y_2043_;
v___y_2031_ = v___y_2042_;
v_reportedCmdState_2032_ = v___x_2058_;
goto v___jp_2009_;
}
}
}
v___jp_2089_:
{
lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; size_t v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; 
v___x_2091_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_1895_);
v___x_2092_ = l_IO_CancelToken_new();
v___x_2093_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
lean_inc(v___x_1896_);
v___x_2094_ = l_Lean_Name_str___override(v___x_1896_, v___x_2093_);
v___x_2095_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2096_ = l_Lean_Name_str___override(v___x_2094_, v___x_2095_);
v___x_2097_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2098_ = l_Lean_Name_str___override(v___x_2096_, v___x_2097_);
v___x_2099_ = l_Lean_Name_str___override(v___x_2098_, v___x_2095_);
v___x_2100_ = lean_unsigned_to_nat(0u);
v___x_2101_ = l_Lean_Name_num___override(v___x_2099_, v___x_2100_);
v___x_2102_ = l_Lean_Name_str___override(v___x_2101_, v___x_2095_);
v___x_2103_ = l_Lean_Name_str___override(v___x_2102_, v___x_2097_);
v___x_2104_ = l_Lean_Name_str___override(v___x_2103_, v___x_2095_);
v___x_2105_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2106_ = l_Lean_Name_str___override(v___x_2104_, v___x_2105_);
v___x_2107_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2108_ = l_Lean_Name_str___override(v___x_2106_, v___x_2107_);
v___x_2109_ = l_Lean_Name_toString(v___x_2108_, v___x_1897_);
v___x_2110_ = lean_box(0);
v___x_2111_ = lean_unsigned_to_nat(32u);
v___x_2112_ = ((size_t)5ULL);
v___x_2113_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
lean_inc_ref_n(v___x_2109_, 2);
v___x_2114_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2114_, 0, v___x_2109_);
lean_ctor_set(v___x_2114_, 1, v___x_2091_);
lean_ctor_set(v___x_2114_, 2, v___x_2110_);
lean_ctor_set(v___x_2114_, 3, v___x_2113_);
lean_ctor_set_uint8(v___x_2114_, sizeof(void*)*4, v_val_1893_);
v___x_2115_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2116_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2116_, 0, v___x_2109_);
lean_ctor_set(v___x_2116_, 1, v___x_2115_);
lean_ctor_set(v___x_2116_, 2, v___x_2110_);
lean_ctor_set(v___x_2116_, 3, v___x_2113_);
lean_ctor_set_uint8(v___x_2116_, sizeof(void*)*4, v_val_1893_);
lean_inc(v_fst_1898_);
v___x_2117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2117_, 0, v_fst_1898_);
v___x_2118_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2117_);
lean_inc_ref(v___x_2092_);
v___x_2119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2092_);
v___x_2120_ = l_IO_Promise_result_x21___redArg(v_val_1899_);
lean_inc_ref(v___x_2120_);
lean_inc(v___x_2118_);
lean_inc_ref_n(v___x_2117_, 3);
v___x_2121_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2117_);
lean_ctor_set(v___x_2121_, 1, v___x_2118_);
lean_ctor_set(v___x_2121_, 2, v___x_2119_);
lean_ctor_set(v___x_2121_, 3, v___x_2120_);
v___x_2122_ = l_IO_Promise_result_x21___redArg(v_val_1900_);
lean_inc_ref(v___x_2122_);
lean_inc_n(v___x_1888_, 3);
v___x_2123_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2117_);
lean_ctor_set(v___x_2123_, 1, v___x_1888_);
lean_ctor_set(v___x_2123_, 2, v___x_2110_);
lean_ctor_set(v___x_2123_, 3, v___x_2122_);
v___x_2124_ = l_IO_Promise_result_x21___redArg(v_val_1907_);
lean_inc_ref(v___x_2124_);
v___x_2125_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2117_);
lean_ctor_set(v___x_2125_, 1, v___x_1888_);
lean_ctor_set(v___x_2125_, 2, v___x_2110_);
lean_ctor_set(v___x_2125_, 3, v___x_2124_);
v___x_2126_ = l_IO_Promise_result_x21___redArg(v_val_1889_);
v___x_2127_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2110_);
lean_ctor_set(v___x_2127_, 1, v___x_1888_);
lean_ctor_set(v___x_2127_, 2, v___x_2110_);
lean_ctor_set(v___x_2127_, 3, v___x_2126_);
lean_inc_ref(v___x_2116_);
v___x_2128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2128_, 0, v___x_2116_);
lean_ctor_set(v___x_2128_, 1, v___x_2121_);
lean_ctor_set(v___x_2128_, 2, v___x_2123_);
lean_ctor_set(v___x_2128_, 3, v___x_2125_);
lean_ctor_set(v___x_2128_, 4, v___x_2127_);
v___x_2129_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2114_);
lean_ctor_set(v___x_2129_, 1, v_fst_1898_);
lean_ctor_set(v___x_2129_, 2, v_snd_1911_);
lean_ctor_set(v___x_2129_, 3, v___x_2128_);
lean_ctor_set(v___x_2129_, 4, v___y_2090_);
v___x_2130_ = lean_io_promise_resolve(v___x_2129_, v_prom_1912_);
if (!lean_is_scalar(v_old_x3f_1913_))
{
lean_object* v_val_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2142_; 
v_val_2131_ = lean_ctor_get(v_old_x3f_1913_, 0);
v_isSharedCheck_2142_ = !lean_is_exclusive(v_old_x3f_1913_);
if (v_isSharedCheck_2142_ == 0)
{
v___x_2133_ = v_old_x3f_1913_;
v_isShared_2134_ = v_isSharedCheck_2142_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_val_2131_);
lean_dec(v_old_x3f_1913_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2142_;
goto v_resetjp_2132_;
}
v_resetjp_2132_:
{
lean_object* v_elabSnap_2135_; lean_object* v_stx_2136_; lean_object* v_elabSnap_2137_; lean_object* v___x_2138_; lean_object* v___x_2140_; 
v_elabSnap_2135_ = lean_ctor_get(v_val_2131_, 3);
lean_inc_ref(v_elabSnap_2135_);
v_stx_2136_ = lean_ctor_get(v_val_2131_, 1);
lean_inc(v_stx_2136_);
lean_dec(v_val_2131_);
v_elabSnap_2137_ = lean_ctor_get(v_elabSnap_2135_, 1);
lean_inc_ref(v_elabSnap_2137_);
lean_dec_ref(v_elabSnap_2135_);
v___x_2138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2138_, 0, v_stx_2136_);
lean_ctor_set(v___x_2138_, 1, v_elabSnap_2137_);
if (v_isShared_2134_ == 0)
{
lean_ctor_set(v___x_2133_, 0, v___x_2138_);
v___x_2140_ = v___x_2133_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2138_);
v___x_2140_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
v___y_2041_ = v___x_2112_;
v___y_2042_ = v___x_2117_;
v___y_2043_ = v___x_2100_;
v___y_2044_ = v___x_2092_;
v___y_2045_ = v___x_2120_;
v___y_2046_ = v___x_2113_;
v___y_2047_ = v___x_2109_;
v___y_2048_ = v___x_2116_;
v___y_2049_ = v___x_2110_;
v___y_2050_ = v___x_2110_;
v___y_2051_ = v___x_2111_;
v___y_2052_ = v___x_2118_;
v___y_2053_ = v___x_2110_;
v___y_2054_ = v___x_2122_;
v___y_2055_ = v___x_2124_;
v___y_2056_ = v___x_2140_;
goto v___jp_2040_;
}
}
}
else
{
v___y_2041_ = v___x_2112_;
v___y_2042_ = v___x_2117_;
v___y_2043_ = v___x_2100_;
v___y_2044_ = v___x_2092_;
v___y_2045_ = v___x_2120_;
v___y_2046_ = v___x_2113_;
v___y_2047_ = v___x_2109_;
v___y_2048_ = v___x_2116_;
v___y_2049_ = v___x_2110_;
v___y_2050_ = v___x_2110_;
v___y_2051_ = v___x_2111_;
v___y_2052_ = v___x_2118_;
v___y_2053_ = v___x_2110_;
v___y_2054_ = v___x_2122_;
v___y_2055_ = v___x_2124_;
v___y_2056_ = v___x_2110_;
goto v___jp_2040_;
}
}
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3(void){
_start:
{
lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2155_ = l_Lean_Language_instInhabitedDynamicSnapshot;
v___x_2156_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2155_);
return v___x_2156_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5(void){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = l_Lean_Language_instInhabitedSnapshotTree_default;
v___x_2160_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2159_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8(lean_object* v_fst_2161_, lean_object* v_revCmds_2162_, lean_object* v_fst_2163_, uint8_t v_val_2164_, lean_object* v_a_2165_, lean_object* v_snd_2166_, lean_object* v___x_2167_, uint8_t v___x_2168_, lean_object* v___x_2169_, lean_object* v___f_2170_, lean_object* v___f_2171_, lean_object* v___f_2172_, lean_object* v_pos_2173_, lean_object* v_cmdState_2174_, lean_object* v___x_2175_, lean_object* v_opts_2176_, lean_object* v_prom_2177_, lean_object* v_old_x3f_2178_, lean_object* v_parseCancelTk_2179_){
_start:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___y_2186_; lean_object* v___y_2187_; lean_object* v___y_2188_; lean_object* v___y_2189_; lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v___y_2192_; lean_object* v_snapshotTasks_2193_; lean_object* v_traceTask_2194_; lean_object* v___y_2205_; lean_object* v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2218_; size_t v___y_2219_; lean_object* v___y_2220_; lean_object* v___y_2221_; lean_object* v___y_2222_; lean_object* v___y_2223_; lean_object* v___y_2224_; lean_object* v___y_2225_; lean_object* v___y_2226_; lean_object* v___y_2227_; lean_object* v___y_2228_; lean_object* v___y_2229_; lean_object* v___y_2230_; lean_object* v___y_2231_; lean_object* v_env_2232_; lean_object* v_messages_2233_; lean_object* v_scopes_2234_; lean_object* v_infoState_2235_; lean_object* v_traceState_2236_; lean_object* v_snapshotTasks_2237_; lean_object* v_codeQualityEntryTasks_2238_; lean_object* v___y_2239_; lean_object* v___y_2240_; lean_object* v___y_2241_; lean_object* v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2244_; lean_object* v___y_2245_; lean_object* v___y_2246_; lean_object* v___y_2247_; lean_object* v___y_2248_; lean_object* v_reportedCmdState_2249_; size_t v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2294_; lean_object* v___y_2295_; lean_object* v___y_2296_; lean_object* v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v_reportedCmdState_2308_; lean_object* v___x_2316_; size_t v___y_2318_; lean_object* v___y_2319_; lean_object* v___y_2320_; lean_object* v___y_2321_; lean_object* v___y_2322_; lean_object* v___y_2323_; lean_object* v___y_2324_; lean_object* v___y_2325_; lean_object* v___y_2326_; lean_object* v___y_2327_; lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v___y_2369_; lean_object* v___y_2370_; lean_object* v___y_2371_; lean_object* v___y_2372_; lean_object* v___y_2373_; lean_object* v___y_2428_; lean_object* v___y_2429_; lean_object* v___y_2430_; lean_object* v_fst_2447_; lean_object* v_snd_2448_; uint8_t v___x_2460_; 
v___x_2181_ = lean_io_promise_new();
v___x_2182_ = lean_io_promise_new();
v___x_2183_ = lean_io_promise_new();
v___x_2184_ = lean_io_promise_new();
v___x_2316_ = l_Lean_internal_cmdlineSnapshots;
v___x_2460_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2176_, v___x_2316_);
if (v___x_2460_ == 0)
{
lean_inc_ref(v_fst_2163_);
lean_inc(v_fst_2161_);
v_fst_2447_ = v_fst_2161_;
v_snd_2448_ = v_fst_2163_;
goto v___jp_2446_;
}
else
{
uint8_t v___x_2461_; 
lean_inc(v_fst_2161_);
v___x_2461_ = l_Lean_Parser_isTerminalCommand(v_fst_2161_);
if (v___x_2461_ == 0)
{
lean_object* v___x_2462_; lean_object* v___x_2463_; 
v___x_2462_ = lean_box(0);
v___x_2463_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v_fst_2447_ = v___x_2462_;
v_snd_2448_ = v___x_2463_;
goto v___jp_2446_;
}
else
{
lean_inc_ref(v_fst_2163_);
lean_inc(v_fst_2161_);
v_fst_2447_ = v_fst_2161_;
v_snd_2448_ = v_fst_2163_;
goto v___jp_2446_;
}
}
v___jp_2185_:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; 
v___x_2195_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2195_, 0, v___y_2186_);
lean_ctor_set(v___x_2195_, 1, v___y_2187_);
lean_ctor_set(v___x_2195_, 2, v___y_2190_);
lean_ctor_set(v___x_2195_, 3, v_traceTask_2194_);
v___x_2196_ = lean_array_push(v_snapshotTasks_2193_, v___x_2195_);
v___x_2197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2197_, 0, v___y_2188_);
lean_ctor_set(v___x_2197_, 1, v___x_2196_);
v___x_2198_ = lean_io_promise_resolve(v___x_2197_, v___x_2184_);
lean_dec(v___x_2184_);
if (lean_obj_tag(v___y_2189_) == 1)
{
lean_object* v_val_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; 
v_val_2199_ = lean_ctor_get(v___y_2189_, 0);
lean_inc(v_val_2199_);
lean_dec_ref_known(v___y_2189_, 1);
v___x_2200_ = lean_box(0);
v___x_2201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2201_, 0, v_fst_2161_);
lean_ctor_set(v___x_2201_, 1, v_revCmds_2162_);
v___x_2202_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2200_, v_fst_2163_, v___y_2192_, v_val_2199_, v_val_2164_, v___y_2191_, v___x_2201_, v_a_2165_);
return v___x_2202_;
}
else
{
lean_object* v___x_2203_; 
lean_dec_ref(v___y_2192_);
lean_dec_ref(v___y_2191_);
lean_dec(v___y_2189_);
lean_dec_ref(v_fst_2163_);
lean_dec(v_revCmds_2162_);
lean_dec(v_fst_2161_);
v___x_2203_ = lean_box(0);
return v___x_2203_;
}
}
v___jp_2204_:
{
lean_object* v_snapshotTasks_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; 
v_snapshotTasks_2213_ = lean_ctor_get(v___y_2211_, 10);
lean_inc_ref(v_snapshotTasks_2213_);
v___x_2214_ = lean_mk_empty_array_with_capacity(v___y_2205_);
lean_dec(v___y_2205_);
lean_inc_ref(v___y_2208_);
v___x_2215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2215_, 0, v___y_2208_);
lean_ctor_set(v___x_2215_, 1, v___x_2214_);
v___x_2216_ = lean_task_pure(v___x_2215_);
v___y_2186_ = v___y_2206_;
v___y_2187_ = v___y_2207_;
v___y_2188_ = v___y_2208_;
v___y_2189_ = v___y_2210_;
v___y_2190_ = v___y_2209_;
v___y_2191_ = v___y_2212_;
v___y_2192_ = v___y_2211_;
v_snapshotTasks_2193_ = v_snapshotTasks_2213_;
v_traceTask_2194_ = v___x_2216_;
goto v___jp_2185_;
}
v___jp_2217_:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v_opts_2259_; uint8_t v_hasTrace_2260_; 
v___x_2250_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_messages_2233_);
v___x_2251_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2251_, 0, v___y_2243_);
lean_ctor_set(v___x_2251_, 1, v___x_2250_);
lean_ctor_set(v___x_2251_, 2, v___y_2230_);
lean_ctor_set(v___x_2251_, 3, v_traceState_2236_);
lean_ctor_set_uint8(v___x_2251_, sizeof(void*)*4, v_val_2164_);
v___x_2252_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2252_, 0, v___x_2251_);
lean_ctor_set(v___x_2252_, 1, v_reportedCmdState_2249_);
lean_ctor_set(v___x_2252_, 2, v_codeQualityEntryTasks_2238_);
v___x_2253_ = lean_io_promise_resolve(v___x_2252_, v___x_2182_);
lean_dec(v___x_2182_);
v___x_2254_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_2235_);
lean_inc(v___y_2241_);
v___x_2255_ = l_BaseIO_chainTask___redArg(v___x_2254_, v___y_2246_, v___y_2241_, v___x_2168_);
v___x_2256_ = l_Lean_inheritedTraceOptions;
v___x_2257_ = lean_st_ref_get(v___x_2256_);
v___x_2258_ = l_List_head_x21___redArg(v___x_2169_, v_scopes_2234_);
lean_dec(v_scopes_2234_);
lean_dec_ref(v___x_2169_);
v_opts_2259_ = lean_ctor_get(v___x_2258_, 1);
lean_inc_ref(v_opts_2259_);
lean_dec(v___x_2258_);
v_hasTrace_2260_ = lean_ctor_get_uint8(v_opts_2259_, sizeof(void*)*1);
if (v_hasTrace_2260_ == 0)
{
lean_dec_ref(v_opts_2259_);
lean_dec(v___x_2257_);
lean_dec_ref(v___y_2242_);
lean_dec_ref(v___y_2240_);
lean_dec_ref(v_snapshotTasks_2237_);
lean_dec_ref(v_env_2232_);
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec(v___y_2222_);
lean_dec(v___y_2221_);
lean_dec_ref(v___y_2220_);
lean_dec(v___y_2218_);
lean_dec(v_pos_2173_);
lean_dec_ref(v___f_2172_);
lean_dec_ref(v___f_2171_);
lean_dec_ref(v___f_2170_);
lean_dec(v___x_2167_);
v___y_2205_ = v___y_2241_;
v___y_2206_ = v___y_2226_;
v___y_2207_ = v___y_2244_;
v___y_2208_ = v___y_2245_;
v___y_2209_ = v___y_2247_;
v___y_2210_ = v___y_2248_;
v___y_2211_ = v___y_2231_;
v___y_2212_ = v___y_2239_;
goto v___jp_2204_;
}
else
{
lean_object* v___x_2261_; uint8_t v___x_2262_; 
v___x_2261_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2);
v___x_2262_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_2257_, v_opts_2259_, v___x_2261_);
lean_dec(v___x_2257_);
if (v___x_2262_ == 0)
{
lean_dec_ref(v_opts_2259_);
lean_dec_ref(v___y_2242_);
lean_dec_ref(v___y_2240_);
lean_dec_ref(v_snapshotTasks_2237_);
lean_dec_ref(v_env_2232_);
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec(v___y_2222_);
lean_dec(v___y_2221_);
lean_dec_ref(v___y_2220_);
lean_dec(v___y_2218_);
lean_dec(v_pos_2173_);
lean_dec_ref(v___f_2172_);
lean_dec_ref(v___f_2171_);
lean_dec_ref(v___f_2170_);
lean_dec(v___x_2167_);
v___y_2205_ = v___y_2241_;
v___y_2206_ = v___y_2226_;
v___y_2207_ = v___y_2244_;
v___y_2208_ = v___y_2245_;
v___y_2209_ = v___y_2247_;
v___y_2210_ = v___y_2248_;
v___y_2211_ = v___y_2231_;
v___y_2212_ = v___y_2239_;
goto v___jp_2204_;
}
else
{
lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___f_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
lean_inc_n(v___y_2241_, 3);
v___x_2263_ = lean_task_map(v___f_2170_, v___y_2242_, v___y_2241_, v___x_2168_);
lean_inc_n(v___y_2247_, 3);
lean_inc_n(v___y_2229_, 2);
lean_inc_n(v___y_2227_, 2);
v___x_2264_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2264_, 0, v___y_2227_);
lean_ctor_set(v___x_2264_, 1, v___y_2229_);
lean_ctor_set(v___x_2264_, 2, v___y_2247_);
lean_ctor_set(v___x_2264_, 3, v___x_2263_);
v___x_2265_ = lean_task_map(v___f_2171_, v___y_2228_, v___y_2241_, v___x_2168_);
v___x_2266_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2266_, 0, v___y_2227_);
lean_ctor_set(v___x_2266_, 1, v___y_2229_);
lean_ctor_set(v___x_2266_, 2, v___y_2247_);
lean_ctor_set(v___x_2266_, 3, v___x_2265_);
v___x_2267_ = lean_task_map(v___f_2172_, v___y_2240_, v___y_2241_, v___x_2168_);
v___x_2268_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2268_, 0, v___y_2227_);
lean_ctor_set(v___x_2268_, 1, v___y_2229_);
lean_ctor_set(v___x_2268_, 2, v___y_2247_);
lean_ctor_set(v___x_2268_, 3, v___x_2267_);
v___x_2269_ = lean_unsigned_to_nat(3u);
v___x_2270_ = lean_mk_empty_array_with_capacity(v___x_2269_);
v___x_2271_ = lean_array_push(v___x_2270_, v___x_2264_);
v___x_2272_ = lean_array_push(v___x_2271_, v___x_2266_);
v___x_2273_ = lean_array_push(v___x_2272_, v___x_2268_);
v___x_2274_ = l_Array_append___redArg(v___x_2273_, v_snapshotTasks_2237_);
lean_inc_ref(v___y_2245_);
v___x_2275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2275_, 0, v___y_2245_);
lean_ctor_set(v___x_2275_, 1, v___x_2274_);
v___x_2276_ = lean_box_usize(v___y_2219_);
v___x_2277_ = lean_box(v___x_2168_);
v___x_2278_ = lean_box(v_val_2164_);
v___x_2279_ = lean_box(v___x_2262_);
lean_inc_ref(v___x_2275_);
lean_inc_ref(v___y_2225_);
lean_inc_ref(v_a_2165_);
v___f_2280_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed), 20, 18);
lean_closure_set(v___f_2280_, 0, v_a_2165_);
lean_closure_set(v___f_2280_, 1, v_opts_2259_);
lean_closure_set(v___f_2280_, 2, v___x_2167_);
lean_closure_set(v___f_2280_, 3, v___y_2222_);
lean_closure_set(v___f_2280_, 4, v___y_2224_);
lean_closure_set(v___f_2280_, 5, v___x_2276_);
lean_closure_set(v___f_2280_, 6, v___x_2277_);
lean_closure_set(v___f_2280_, 7, v_env_2232_);
lean_closure_set(v___f_2280_, 8, v___y_2225_);
lean_closure_set(v___f_2280_, 9, v___x_2275_);
lean_closure_set(v___f_2280_, 10, v_pos_2173_);
lean_closure_set(v___f_2280_, 11, v___x_2278_);
lean_closure_set(v___f_2280_, 12, v___y_2223_);
lean_closure_set(v___f_2280_, 13, v___y_2221_);
lean_closure_set(v___f_2280_, 14, v___y_2220_);
lean_closure_set(v___f_2280_, 15, v___x_2256_);
lean_closure_set(v___f_2280_, 16, v___y_2218_);
lean_closure_set(v___f_2280_, 17, v___x_2279_);
v___x_2281_ = l_Lean_Language_SnapshotTree_waitAll(v___x_2275_);
v___x_2282_ = lean_io_bind_task(v___x_2281_, v___f_2280_, v___y_2241_, v_val_2164_);
v___y_2186_ = v___y_2226_;
v___y_2187_ = v___y_2244_;
v___y_2188_ = v___y_2245_;
v___y_2189_ = v___y_2248_;
v___y_2190_ = v___y_2247_;
v___y_2191_ = v___y_2239_;
v___y_2192_ = v___y_2231_;
v_snapshotTasks_2193_ = v_snapshotTasks_2237_;
v_traceTask_2194_ = v___x_2282_;
goto v___jp_2185_;
}
}
}
v___jp_2283_:
{
lean_object* v_env_2309_; lean_object* v_messages_2310_; lean_object* v_scopes_2311_; lean_object* v_infoState_2312_; lean_object* v_traceState_2313_; lean_object* v_snapshotTasks_2314_; lean_object* v_codeQualityEntryTasks_2315_; 
v_env_2309_ = lean_ctor_get(v___y_2297_, 0);
lean_inc_ref(v_env_2309_);
v_messages_2310_ = lean_ctor_get(v___y_2297_, 1);
lean_inc_ref(v_messages_2310_);
v_scopes_2311_ = lean_ctor_get(v___y_2297_, 2);
lean_inc(v_scopes_2311_);
v_infoState_2312_ = lean_ctor_get(v___y_2297_, 8);
lean_inc_ref(v_infoState_2312_);
v_traceState_2313_ = lean_ctor_get(v___y_2297_, 9);
lean_inc_ref(v_traceState_2313_);
v_snapshotTasks_2314_ = lean_ctor_get(v___y_2297_, 10);
lean_inc_ref(v_snapshotTasks_2314_);
v_codeQualityEntryTasks_2315_ = lean_ctor_get(v___y_2297_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2315_);
v___y_2218_ = v___y_2285_;
v___y_2219_ = v___y_2284_;
v___y_2220_ = v___y_2286_;
v___y_2221_ = v___y_2287_;
v___y_2222_ = v___y_2288_;
v___y_2223_ = v___y_2290_;
v___y_2224_ = v___y_2289_;
v___y_2225_ = v___y_2291_;
v___y_2226_ = v___y_2292_;
v___y_2227_ = v___y_2293_;
v___y_2228_ = v___y_2294_;
v___y_2229_ = v___y_2295_;
v___y_2230_ = v___y_2296_;
v___y_2231_ = v___y_2297_;
v_env_2232_ = v_env_2309_;
v_messages_2233_ = v_messages_2310_;
v_scopes_2234_ = v_scopes_2311_;
v_infoState_2235_ = v_infoState_2312_;
v_traceState_2236_ = v_traceState_2313_;
v_snapshotTasks_2237_ = v_snapshotTasks_2314_;
v_codeQualityEntryTasks_2238_ = v_codeQualityEntryTasks_2315_;
v___y_2239_ = v___y_2298_;
v___y_2240_ = v___y_2299_;
v___y_2241_ = v___y_2300_;
v___y_2242_ = v___y_2301_;
v___y_2243_ = v___y_2302_;
v___y_2244_ = v___y_2303_;
v___y_2245_ = v___y_2304_;
v___y_2246_ = v___y_2305_;
v___y_2247_ = v___y_2306_;
v___y_2248_ = v___y_2307_;
v_reportedCmdState_2249_ = v_reportedCmdState_2308_;
goto v___jp_2217_;
}
v___jp_2317_:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___f_2340_; uint8_t v___x_2341_; 
v___x_2336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2336_, 0, v___y_2335_);
lean_ctor_set(v___x_2336_, 1, v___x_2181_);
lean_inc_ref(v___y_2323_);
lean_inc_n(v_pos_2173_, 2);
lean_inc(v_revCmds_2162_);
lean_inc(v_fst_2161_);
v___x_2337_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_fst_2161_, v_revCmds_2162_, v_cmdState_2174_, v_pos_2173_, v___x_2336_, v___y_2323_, v_a_2165_);
v___x_2338_ = lean_box(v_val_2164_);
v___x_2339_ = lean_box(v___x_2168_);
lean_inc(v___y_2324_);
lean_inc_ref(v_a_2165_);
lean_inc_ref(v___x_2169_);
lean_inc_ref(v___x_2337_);
lean_inc_ref(v___y_2329_);
lean_inc_ref(v___y_2328_);
v___f_2340_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed), 13, 11);
lean_closure_set(v___f_2340_, 0, v___y_2328_);
lean_closure_set(v___f_2340_, 1, v___y_2329_);
lean_closure_set(v___f_2340_, 2, v___x_2338_);
lean_closure_set(v___f_2340_, 3, v___x_2183_);
lean_closure_set(v___f_2340_, 4, v___x_2337_);
lean_closure_set(v___f_2340_, 5, v___x_2169_);
lean_closure_set(v___f_2340_, 6, v___x_2339_);
lean_closure_set(v___f_2340_, 7, v_a_2165_);
lean_closure_set(v___f_2340_, 8, v_pos_2173_);
lean_closure_set(v___f_2340_, 9, v___y_2324_);
lean_closure_set(v___f_2340_, 10, v___x_2175_);
v___x_2341_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2176_, v___x_2316_);
if (v___x_2341_ == 0)
{
lean_inc_ref(v___x_2337_);
lean_inc_ref(v___y_2328_);
lean_inc(v___y_2324_);
lean_inc(v___y_2322_);
lean_inc_ref(v___y_2321_);
lean_inc(v___y_2319_);
v___y_2284_ = v___y_2318_;
v___y_2285_ = v___y_2319_;
v___y_2286_ = v___y_2321_;
v___y_2287_ = v___y_2322_;
v___y_2288_ = v___y_2324_;
v___y_2289_ = v___y_2327_;
v___y_2290_ = v___y_2328_;
v___y_2291_ = v___y_2329_;
v___y_2292_ = v___y_2330_;
v___y_2293_ = v___y_2325_;
v___y_2294_ = v___y_2331_;
v___y_2295_ = v___y_2326_;
v___y_2296_ = v___y_2322_;
v___y_2297_ = v___x_2337_;
v___y_2298_ = v___y_2323_;
v___y_2299_ = v___y_2332_;
v___y_2300_ = v___y_2324_;
v___y_2301_ = v___y_2320_;
v___y_2302_ = v___y_2328_;
v___y_2303_ = v___y_2333_;
v___y_2304_ = v___y_2321_;
v___y_2305_ = v___f_2340_;
v___y_2306_ = v___y_2319_;
v___y_2307_ = v___y_2334_;
v_reportedCmdState_2308_ = v___x_2337_;
goto v___jp_2283_;
}
else
{
uint8_t v___x_2342_; 
lean_inc(v_fst_2161_);
v___x_2342_ = l_Lean_Parser_isTerminalCommand(v_fst_2161_);
if (v___x_2342_ == 0)
{
lean_object* v_env_2343_; lean_object* v_messages_2344_; lean_object* v_scopes_2345_; lean_object* v_infoState_2346_; lean_object* v_traceState_2347_; lean_object* v_snapshotTasks_2348_; lean_object* v_codeQualityEntryTasks_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; 
v_env_2343_ = lean_ctor_get(v___x_2337_, 0);
lean_inc_ref_n(v_env_2343_, 2);
v_messages_2344_ = lean_ctor_get(v___x_2337_, 1);
lean_inc_ref(v_messages_2344_);
v_scopes_2345_ = lean_ctor_get(v___x_2337_, 2);
lean_inc(v_scopes_2345_);
v_infoState_2346_ = lean_ctor_get(v___x_2337_, 8);
lean_inc_ref(v_infoState_2346_);
v_traceState_2347_ = lean_ctor_get(v___x_2337_, 9);
lean_inc_ref(v_traceState_2347_);
v_snapshotTasks_2348_ = lean_ctor_get(v___x_2337_, 10);
lean_inc_ref(v_snapshotTasks_2348_);
v_codeQualityEntryTasks_2349_ = lean_ctor_get(v___x_2337_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2349_);
v___x_2350_ = lean_mk_empty_array_with_capacity(v___y_2327_);
lean_inc_ref(v___x_2350_);
v___x_2351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2351_, 0, v___x_2350_);
lean_inc_n(v___y_2324_, 4);
v___x_2352_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2352_, 0, v___x_2351_);
lean_ctor_set(v___x_2352_, 1, v___x_2350_);
lean_ctor_set(v___x_2352_, 2, v___y_2324_);
lean_ctor_set(v___x_2352_, 3, v___y_2324_);
lean_ctor_set_usize(v___x_2352_, 4, v___y_2318_);
v___x_2353_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_2352_, 2);
v___x_2354_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2354_, 0, v___x_2352_);
lean_ctor_set(v___x_2354_, 1, v___x_2352_);
lean_ctor_set(v___x_2354_, 2, v___x_2353_);
v___x_2355_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2356_ = l_Lean_Options_empty;
v___x_2357_ = lean_box(0);
v___x_2358_ = lean_mk_empty_array_with_capacity(v___y_2324_);
lean_inc_ref_n(v___x_2358_, 3);
lean_inc_n(v___x_2167_, 2);
v___x_2359_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v___x_2359_, 0, v___x_2355_);
lean_ctor_set(v___x_2359_, 1, v___x_2356_);
lean_ctor_set(v___x_2359_, 2, v___x_2167_);
lean_ctor_set(v___x_2359_, 3, v___x_2357_);
lean_ctor_set(v___x_2359_, 4, v___x_2357_);
lean_ctor_set(v___x_2359_, 5, v___x_2358_);
lean_ctor_set(v___x_2359_, 6, v___x_2358_);
lean_ctor_set(v___x_2359_, 7, v___x_2357_);
lean_ctor_set(v___x_2359_, 8, v___x_2357_);
lean_ctor_set(v___x_2359_, 9, v___x_2357_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*10, v_val_2164_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*10 + 1, v_val_2164_);
lean_ctor_set_uint8(v___x_2359_, sizeof(void*)*10 + 2, v_val_2164_);
v___x_2360_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2360_, 0, v___x_2359_);
lean_ctor_set(v___x_2360_, 1, v___x_2357_);
v___x_2361_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_2362_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
v___x_2363_ = l_Lean_DeclNameGenerator_ofPrefix(v___x_2167_);
v___x_2364_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2365_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2365_, 0, v___x_2364_);
lean_ctor_set(v___x_2365_, 1, v___x_2364_);
lean_ctor_set(v___x_2365_, 2, v___x_2352_);
lean_ctor_set_uint8(v___x_2365_, sizeof(void*)*3, v___x_2168_);
v___x_2366_ = lean_box(0);
lean_inc_ref(v___y_2329_);
v___x_2367_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2367_, 0, v_env_2343_);
lean_ctor_set(v___x_2367_, 1, v___x_2354_);
lean_ctor_set(v___x_2367_, 2, v___x_2360_);
lean_ctor_set(v___x_2367_, 3, v___x_2353_);
lean_ctor_set(v___x_2367_, 4, v___x_2361_);
lean_ctor_set(v___x_2367_, 5, v___y_2324_);
lean_ctor_set(v___x_2367_, 6, v___x_2362_);
lean_ctor_set(v___x_2367_, 7, v___x_2363_);
lean_ctor_set(v___x_2367_, 8, v___x_2365_);
lean_ctor_set(v___x_2367_, 9, v___y_2329_);
lean_ctor_set(v___x_2367_, 10, v___x_2358_);
lean_ctor_set(v___x_2367_, 11, v___x_2366_);
lean_ctor_set(v___x_2367_, 12, v___x_2358_);
lean_inc_ref(v___y_2328_);
lean_inc(v___y_2322_);
lean_inc_ref(v___y_2321_);
lean_inc(v___y_2319_);
v___y_2218_ = v___y_2319_;
v___y_2219_ = v___y_2318_;
v___y_2220_ = v___y_2321_;
v___y_2221_ = v___y_2322_;
v___y_2222_ = v___y_2324_;
v___y_2223_ = v___y_2328_;
v___y_2224_ = v___y_2327_;
v___y_2225_ = v___y_2329_;
v___y_2226_ = v___y_2330_;
v___y_2227_ = v___y_2325_;
v___y_2228_ = v___y_2331_;
v___y_2229_ = v___y_2326_;
v___y_2230_ = v___y_2322_;
v___y_2231_ = v___x_2337_;
v_env_2232_ = v_env_2343_;
v_messages_2233_ = v_messages_2344_;
v_scopes_2234_ = v_scopes_2345_;
v_infoState_2235_ = v_infoState_2346_;
v_traceState_2236_ = v_traceState_2347_;
v_snapshotTasks_2237_ = v_snapshotTasks_2348_;
v_codeQualityEntryTasks_2238_ = v_codeQualityEntryTasks_2349_;
v___y_2239_ = v___y_2323_;
v___y_2240_ = v___y_2332_;
v___y_2241_ = v___y_2324_;
v___y_2242_ = v___y_2320_;
v___y_2243_ = v___y_2328_;
v___y_2244_ = v___y_2333_;
v___y_2245_ = v___y_2321_;
v___y_2246_ = v___f_2340_;
v___y_2247_ = v___y_2319_;
v___y_2248_ = v___y_2334_;
v_reportedCmdState_2249_ = v___x_2367_;
goto v___jp_2217_;
}
else
{
lean_inc_ref(v___x_2337_);
lean_inc_ref(v___y_2328_);
lean_inc(v___y_2324_);
lean_inc(v___y_2322_);
lean_inc_ref(v___y_2321_);
lean_inc(v___y_2319_);
v___y_2284_ = v___y_2318_;
v___y_2285_ = v___y_2319_;
v___y_2286_ = v___y_2321_;
v___y_2287_ = v___y_2322_;
v___y_2288_ = v___y_2324_;
v___y_2289_ = v___y_2327_;
v___y_2290_ = v___y_2328_;
v___y_2291_ = v___y_2329_;
v___y_2292_ = v___y_2330_;
v___y_2293_ = v___y_2325_;
v___y_2294_ = v___y_2331_;
v___y_2295_ = v___y_2326_;
v___y_2296_ = v___y_2322_;
v___y_2297_ = v___x_2337_;
v___y_2298_ = v___y_2323_;
v___y_2299_ = v___y_2332_;
v___y_2300_ = v___y_2324_;
v___y_2301_ = v___y_2320_;
v___y_2302_ = v___y_2328_;
v___y_2303_ = v___y_2333_;
v___y_2304_ = v___y_2321_;
v___y_2305_ = v___f_2340_;
v___y_2306_ = v___y_2319_;
v___y_2307_ = v___y_2334_;
v_reportedCmdState_2308_ = v___x_2337_;
goto v___jp_2283_;
}
}
}
v___jp_2368_:
{
lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; size_t v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; 
v___x_2374_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_2166_);
v___x_2375_ = l_IO_CancelToken_new();
v___x_2376_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
lean_inc(v___x_2167_);
v___x_2377_ = l_Lean_Name_str___override(v___x_2167_, v___x_2376_);
v___x_2378_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2379_ = l_Lean_Name_str___override(v___x_2377_, v___x_2378_);
v___x_2380_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2381_ = l_Lean_Name_str___override(v___x_2379_, v___x_2380_);
v___x_2382_ = l_Lean_Name_str___override(v___x_2381_, v___x_2378_);
v___x_2383_ = lean_unsigned_to_nat(0u);
v___x_2384_ = l_Lean_Name_num___override(v___x_2382_, v___x_2383_);
v___x_2385_ = l_Lean_Name_str___override(v___x_2384_, v___x_2378_);
v___x_2386_ = l_Lean_Name_str___override(v___x_2385_, v___x_2380_);
v___x_2387_ = l_Lean_Name_str___override(v___x_2386_, v___x_2378_);
v___x_2388_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2389_ = l_Lean_Name_str___override(v___x_2387_, v___x_2388_);
v___x_2390_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2391_ = l_Lean_Name_str___override(v___x_2389_, v___x_2390_);
v___x_2392_ = l_Lean_Name_toString(v___x_2391_, v___x_2168_);
v___x_2393_ = lean_box(0);
v___x_2394_ = lean_unsigned_to_nat(32u);
v___x_2395_ = lean_mk_empty_array_with_capacity(v___x_2394_);
lean_dec_ref(v___x_2395_);
v___x_2396_ = ((size_t)5ULL);
v___x_2397_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
lean_inc_ref_n(v___x_2392_, 2);
v___x_2398_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2398_, 0, v___x_2392_);
lean_ctor_set(v___x_2398_, 1, v___x_2374_);
lean_ctor_set(v___x_2398_, 2, v___x_2393_);
lean_ctor_set(v___x_2398_, 3, v___x_2397_);
lean_ctor_set_uint8(v___x_2398_, sizeof(void*)*4, v_val_2164_);
v___x_2399_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2400_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2400_, 0, v___x_2392_);
lean_ctor_set(v___x_2400_, 1, v___x_2399_);
lean_ctor_set(v___x_2400_, 2, v___x_2393_);
lean_ctor_set(v___x_2400_, 3, v___x_2397_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*4, v_val_2164_);
lean_inc(v___y_2370_);
v___x_2401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2401_, 0, v___y_2370_);
v___x_2402_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2401_);
lean_inc_ref(v___x_2375_);
v___x_2403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2403_, 0, v___x_2375_);
v___x_2404_ = l_IO_Promise_result_x21___redArg(v___x_2181_);
lean_inc_ref(v___x_2404_);
lean_inc(v___x_2402_);
lean_inc_ref_n(v___x_2401_, 3);
v___x_2405_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2405_, 0, v___x_2401_);
lean_ctor_set(v___x_2405_, 1, v___x_2402_);
lean_ctor_set(v___x_2405_, 2, v___x_2403_);
lean_ctor_set(v___x_2405_, 3, v___x_2404_);
v___x_2406_ = l_IO_Promise_result_x21___redArg(v___x_2182_);
lean_inc_ref(v___x_2406_);
lean_inc_n(v___y_2369_, 3);
v___x_2407_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2407_, 0, v___x_2401_);
lean_ctor_set(v___x_2407_, 1, v___y_2369_);
lean_ctor_set(v___x_2407_, 2, v___x_2393_);
lean_ctor_set(v___x_2407_, 3, v___x_2406_);
v___x_2408_ = l_IO_Promise_result_x21___redArg(v___x_2183_);
lean_inc_ref(v___x_2408_);
v___x_2409_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2409_, 0, v___x_2401_);
lean_ctor_set(v___x_2409_, 1, v___y_2369_);
lean_ctor_set(v___x_2409_, 2, v___x_2393_);
lean_ctor_set(v___x_2409_, 3, v___x_2408_);
v___x_2410_ = l_IO_Promise_result_x21___redArg(v___x_2184_);
v___x_2411_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2393_);
lean_ctor_set(v___x_2411_, 1, v___y_2369_);
lean_ctor_set(v___x_2411_, 2, v___x_2393_);
lean_ctor_set(v___x_2411_, 3, v___x_2410_);
lean_inc_ref(v___x_2400_);
v___x_2412_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2400_);
lean_ctor_set(v___x_2412_, 1, v___x_2405_);
lean_ctor_set(v___x_2412_, 2, v___x_2407_);
lean_ctor_set(v___x_2412_, 3, v___x_2409_);
lean_ctor_set(v___x_2412_, 4, v___x_2411_);
v___x_2413_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2398_);
lean_ctor_set(v___x_2413_, 1, v___y_2370_);
lean_ctor_set(v___x_2413_, 2, v___y_2371_);
lean_ctor_set(v___x_2413_, 3, v___x_2412_);
lean_ctor_set(v___x_2413_, 4, v___y_2373_);
v___x_2414_ = lean_io_promise_resolve(v___x_2413_, v_prom_2177_);
if (!lean_is_scalar(v_old_x3f_2178_))
{
lean_object* v_val_2415_; lean_object* v___x_2417_; uint8_t v_isShared_2418_; uint8_t v_isSharedCheck_2426_; 
v_val_2415_ = lean_ctor_get(v_old_x3f_2178_, 0);
v_isSharedCheck_2426_ = !lean_is_exclusive(v_old_x3f_2178_);
if (v_isSharedCheck_2426_ == 0)
{
v___x_2417_ = v_old_x3f_2178_;
v_isShared_2418_ = v_isSharedCheck_2426_;
goto v_resetjp_2416_;
}
else
{
lean_inc(v_val_2415_);
lean_dec(v_old_x3f_2178_);
v___x_2417_ = lean_box(0);
v_isShared_2418_ = v_isSharedCheck_2426_;
goto v_resetjp_2416_;
}
v_resetjp_2416_:
{
lean_object* v_elabSnap_2419_; lean_object* v_stx_2420_; lean_object* v_elabSnap_2421_; lean_object* v___x_2422_; lean_object* v___x_2424_; 
v_elabSnap_2419_ = lean_ctor_get(v_val_2415_, 3);
lean_inc_ref(v_elabSnap_2419_);
v_stx_2420_ = lean_ctor_get(v_val_2415_, 1);
lean_inc(v_stx_2420_);
lean_dec(v_val_2415_);
v_elabSnap_2421_ = lean_ctor_get(v_elabSnap_2419_, 1);
lean_inc_ref(v_elabSnap_2421_);
lean_dec_ref(v_elabSnap_2419_);
v___x_2422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2422_, 0, v_stx_2420_);
lean_ctor_set(v___x_2422_, 1, v_elabSnap_2421_);
if (v_isShared_2418_ == 0)
{
lean_ctor_set(v___x_2417_, 0, v___x_2422_);
v___x_2424_ = v___x_2417_;
goto v_reusejp_2423_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v___x_2422_);
v___x_2424_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2423_;
}
v_reusejp_2423_:
{
v___y_2318_ = v___x_2396_;
v___y_2319_ = v___x_2393_;
v___y_2320_ = v___x_2404_;
v___y_2321_ = v___x_2400_;
v___y_2322_ = v___x_2393_;
v___y_2323_ = v___x_2375_;
v___y_2324_ = v___x_2383_;
v___y_2325_ = v___x_2401_;
v___y_2326_ = v___x_2402_;
v___y_2327_ = v___x_2394_;
v___y_2328_ = v___x_2392_;
v___y_2329_ = v___x_2397_;
v___y_2330_ = v___x_2393_;
v___y_2331_ = v___x_2406_;
v___y_2332_ = v___x_2408_;
v___y_2333_ = v___y_2369_;
v___y_2334_ = v___y_2372_;
v___y_2335_ = v___x_2424_;
goto v___jp_2317_;
}
}
}
else
{
v___y_2318_ = v___x_2396_;
v___y_2319_ = v___x_2393_;
v___y_2320_ = v___x_2404_;
v___y_2321_ = v___x_2400_;
v___y_2322_ = v___x_2393_;
v___y_2323_ = v___x_2375_;
v___y_2324_ = v___x_2383_;
v___y_2325_ = v___x_2401_;
v___y_2326_ = v___x_2402_;
v___y_2327_ = v___x_2394_;
v___y_2328_ = v___x_2392_;
v___y_2329_ = v___x_2397_;
v___y_2330_ = v___x_2393_;
v___y_2331_ = v___x_2406_;
v___y_2332_ = v___x_2408_;
v___y_2333_ = v___y_2369_;
v___y_2334_ = v___y_2372_;
v___y_2335_ = v___x_2393_;
goto v___jp_2317_;
}
}
v___jp_2427_:
{
lean_object* v___x_2431_; uint8_t v___x_2432_; 
v___x_2431_ = l_Lean_Language_SnapshotTask_ReportingRange_ofOptionInheriting(v___y_2430_);
lean_inc(v_fst_2161_);
v___x_2432_ = l_Lean_Parser_isTerminalCommand(v_fst_2161_);
if (v___x_2432_ == 0)
{
lean_object* v___x_2433_; lean_object* v_toProcessingContext_2434_; lean_object* v_pos_2435_; lean_object* v_endPos_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; 
v___x_2433_ = lean_io_promise_new();
v_toProcessingContext_2434_ = lean_ctor_get(v_a_2165_, 0);
v_pos_2435_ = lean_ctor_get(v_fst_2163_, 0);
v_endPos_2436_ = lean_ctor_get(v_toProcessingContext_2434_, 3);
lean_inc(v___x_2433_);
v___x_2437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2433_);
v___x_2438_ = lean_box(0);
lean_inc(v_endPos_2436_);
lean_inc(v_pos_2435_);
v___x_2439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2439_, 0, v_pos_2435_);
lean_ctor_set(v___x_2439_, 1, v_endPos_2436_);
v___x_2440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2440_, 0, v___x_2439_);
v___x_2441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2441_, 0, v_parseCancelTk_2179_);
v___x_2442_ = l_IO_Promise_result_x21___redArg(v___x_2433_);
lean_dec(v___x_2433_);
v___x_2443_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2438_);
lean_ctor_set(v___x_2443_, 1, v___x_2440_);
lean_ctor_set(v___x_2443_, 2, v___x_2441_);
lean_ctor_set(v___x_2443_, 3, v___x_2442_);
v___x_2444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2444_, 0, v___x_2443_);
v___y_2369_ = v___x_2431_;
v___y_2370_ = v___y_2428_;
v___y_2371_ = v___y_2429_;
v___y_2372_ = v___x_2437_;
v___y_2373_ = v___x_2444_;
goto v___jp_2368_;
}
else
{
lean_object* v___x_2445_; 
lean_dec_ref(v_parseCancelTk_2179_);
v___x_2445_ = lean_box(0);
v___y_2369_ = v___x_2431_;
v___y_2370_ = v___y_2428_;
v___y_2371_ = v___y_2429_;
v___y_2372_ = v___x_2445_;
v___y_2373_ = v___x_2445_;
goto v___jp_2368_;
}
}
v___jp_2446_:
{
lean_object* v___x_2449_; 
lean_inc(v_fst_2161_);
v___x_2449_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(v_fst_2161_);
if (!lean_is_scalar(v___x_2449_))
{
lean_object* v_val_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2459_; 
v_val_2451_ = lean_ctor_get(v___x_2449_, 0);
v_isSharedCheck_2459_ = !lean_is_exclusive(v___x_2449_);
if (v_isSharedCheck_2459_ == 0)
{
v___x_2453_ = v___x_2449_;
v_isShared_2454_ = v_isSharedCheck_2459_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_val_2451_);
lean_dec(v___x_2449_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2459_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
lean_object* v___x_2455_; lean_object* v___x_2457_; 
lean_inc(v_val_2451_);
v___x_2455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2455_, 0, v_val_2451_);
lean_ctor_set(v___x_2455_, 1, v_val_2451_);
if (v_isShared_2454_ == 0)
{
lean_ctor_set(v___x_2453_, 0, v___x_2455_);
v___x_2457_ = v___x_2453_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2458_; 
v_reuseFailAlloc_2458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2458_, 0, v___x_2455_);
v___x_2457_ = v_reuseFailAlloc_2458_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
v___y_2428_ = v_fst_2447_;
v___y_2429_ = v_snd_2448_;
v___y_2430_ = v___x_2457_;
goto v___jp_2427_;
}
}
}
else
{
lean_object* v___x_2450_; 
v___x_2450_ = lean_box(0);
v___y_2428_ = v_fst_2447_;
v___y_2429_ = v_snd_2448_;
v___y_2430_ = v___x_2450_;
goto v___jp_2427_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8___boxed(lean_object** _args){
lean_object* v_fst_2464_ = _args[0];
lean_object* v_revCmds_2465_ = _args[1];
lean_object* v_fst_2466_ = _args[2];
lean_object* v_val_2467_ = _args[3];
lean_object* v_a_2468_ = _args[4];
lean_object* v_snd_2469_ = _args[5];
lean_object* v___x_2470_ = _args[6];
lean_object* v___x_2471_ = _args[7];
lean_object* v___x_2472_ = _args[8];
lean_object* v___f_2473_ = _args[9];
lean_object* v___f_2474_ = _args[10];
lean_object* v___f_2475_ = _args[11];
lean_object* v_pos_2476_ = _args[12];
lean_object* v_cmdState_2477_ = _args[13];
lean_object* v___x_2478_ = _args[14];
lean_object* v_opts_2479_ = _args[15];
lean_object* v_prom_2480_ = _args[16];
lean_object* v_old_x3f_2481_ = _args[17];
lean_object* v_parseCancelTk_2482_ = _args[18];
lean_object* v___y_2483_ = _args[19];
_start:
{
uint8_t v_val_37126__boxed_2484_; uint8_t v___x_37129__boxed_2485_; lean_object* v_res_2486_; 
v_val_37126__boxed_2484_ = lean_unbox(v_val_2467_);
v___x_37129__boxed_2485_ = lean_unbox(v___x_2471_);
v_res_2486_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8(v_fst_2464_, v_revCmds_2465_, v_fst_2466_, v_val_37126__boxed_2484_, v_a_2468_, v_snd_2469_, v___x_2470_, v___x_37129__boxed_2485_, v___x_2472_, v___f_2473_, v___f_2474_, v___f_2475_, v_pos_2476_, v_cmdState_2477_, v___x_2478_, v_opts_2479_, v_prom_2480_, v_old_x3f_2481_, v_parseCancelTk_2482_);
lean_dec(v_prom_2480_);
lean_dec_ref(v_opts_2479_);
lean_dec_ref(v_a_2468_);
return v_res_2486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(lean_object* v_old_x3f_2489_, lean_object* v_parserState_2490_, lean_object* v_cmdState_2491_, lean_object* v_prom_2492_, uint8_t v_sync_2493_, lean_object* v_parseCancelTk_2494_, lean_object* v_revCmds_2495_, lean_object* v_a_2496_){
_start:
{
lean_object* v_toSnapshot_2499_; lean_object* v_stx_2500_; lean_object* v_parserState_2501_; lean_object* v_elabSnap_2502_; lean_object* v_val_2503_; lean_object* v_newParserState_2504_; lean_object* v___y_2538_; lean_object* v___f_2539_; lean_object* v___f_2540_; lean_object* v___f_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; lean_object* v___y_2548_; lean_object* v___y_2549_; uint8_t v___y_2550_; lean_object* v___y_2551_; lean_object* v___y_2552_; lean_object* v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; uint8_t v___y_2556_; lean_object* v___y_2557_; lean_object* v___y_2558_; lean_object* v___y_2559_; lean_object* v___y_2560_; lean_object* v___y_2561_; lean_object* v___y_2570_; lean_object* v___y_2571_; lean_object* v___y_2572_; lean_object* v___y_2573_; uint8_t v___y_2574_; lean_object* v___y_2575_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2579_; uint8_t v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v_fst_2584_; lean_object* v_snd_2585_; lean_object* v___y_2598_; uint8_t v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2635_; lean_object* v___y_2636_; lean_object* v___y_2637_; lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___x_2671_; 
v___f_2539_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__0));
v___f_2540_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__1));
v___f_2541_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__2));
v___x_2542_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2543_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_2671_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__6));
if (lean_obj_tag(v_old_x3f_2489_) == 1)
{
lean_object* v_val_2704_; lean_object* v_nextCmdSnap_x3f_2705_; 
v_val_2704_ = lean_ctor_get(v_old_x3f_2489_, 0);
v_nextCmdSnap_x3f_2705_ = lean_ctor_get(v_val_2704_, 4);
if (!lean_is_scalar(v_nextCmdSnap_x3f_2705_))
{
lean_object* v_toSnapshot_2706_; lean_object* v_stx_2707_; lean_object* v_parserState_2708_; lean_object* v_elabSnap_2709_; lean_object* v_val_2710_; lean_object* v___x_2711_; 
v_toSnapshot_2706_ = lean_ctor_get(v_val_2704_, 0);
v_stx_2707_ = lean_ctor_get(v_val_2704_, 1);
v_parserState_2708_ = lean_ctor_get(v_val_2704_, 2);
v_elabSnap_2709_ = lean_ctor_get(v_val_2704_, 3);
v_val_2710_ = lean_ctor_get(v_nextCmdSnap_x3f_2705_, 0);
lean_inc(v_val_2710_);
v___x_2711_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_2710_);
if (lean_obj_tag(v___x_2711_) == 1)
{
lean_object* v_val_2712_; lean_object* v_nextCmdSnap_x3f_2713_; 
v_val_2712_ = lean_ctor_get(v___x_2711_, 0);
lean_inc(v_val_2712_);
lean_dec_ref_known(v___x_2711_, 1);
v_nextCmdSnap_x3f_2713_ = lean_ctor_get(v_val_2712_, 4);
lean_inc(v_nextCmdSnap_x3f_2713_);
lean_dec(v_val_2712_);
if (!lean_is_scalar(v_nextCmdSnap_x3f_2713_))
{
lean_object* v_val_2714_; lean_object* v___x_2715_; 
v_val_2714_ = lean_ctor_get(v_nextCmdSnap_x3f_2713_, 0);
lean_inc(v_val_2714_);
lean_dec_ref_known(v_nextCmdSnap_x3f_2713_, 1);
v___x_2715_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_2714_);
if (lean_obj_tag(v___x_2715_) == 1)
{
lean_object* v_val_2716_; lean_object* v_parserState_2717_; lean_object* v_pos_2718_; uint8_t v___x_2719_; 
v_val_2716_ = lean_ctor_get(v___x_2715_, 0);
lean_inc(v_val_2716_);
lean_dec_ref_known(v___x_2715_, 1);
v_parserState_2717_ = lean_ctor_get(v_val_2716_, 2);
lean_inc_ref(v_parserState_2717_);
lean_dec(v_val_2716_);
v_pos_2718_ = lean_ctor_get(v_parserState_2717_, 0);
lean_inc(v_pos_2718_);
lean_dec_ref(v_parserState_2717_);
v___x_2719_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_2718_, v_a_2496_);
lean_dec(v_pos_2718_);
if (v___x_2719_ == 0)
{
goto v___jp_2672_;
}
else
{
lean_inc(v_val_2710_);
lean_inc_ref(v_elabSnap_2709_);
lean_inc_ref_n(v_parserState_2708_, 2);
lean_inc(v_stx_2707_);
lean_inc_ref(v_toSnapshot_2706_);
lean_dec_ref_known(v_old_x3f_2489_, 1);
lean_dec_ref(v_parseCancelTk_2494_);
lean_dec_ref(v_cmdState_2491_);
lean_dec_ref(v_parserState_2490_);
v_toSnapshot_2499_ = v_toSnapshot_2706_;
v_stx_2500_ = v_stx_2707_;
v_parserState_2501_ = v_parserState_2708_;
v_elabSnap_2502_ = v_elabSnap_2709_;
v_val_2503_ = v_val_2710_;
v_newParserState_2504_ = v_parserState_2708_;
goto v___jp_2498_;
}
}
else
{
lean_dec(v___x_2715_);
goto v___jp_2672_;
}
}
else
{
goto v___jp_2672_;
}
}
else
{
lean_dec(v___x_2711_);
goto v___jp_2672_;
}
}
else
{
goto v___jp_2672_;
}
}
else
{
goto v___jp_2672_;
}
v___jp_2498_:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v_resultSnap_2507_; lean_object* v_task_2508_; lean_object* v___x_2510_; uint8_t v_isShared_2511_; uint8_t v_isSharedCheck_2531_; 
v___x_2505_ = lean_io_promise_new();
v___x_2506_ = l_IO_CancelToken_new();
v_resultSnap_2507_ = lean_ctor_get(v_elabSnap_2502_, 2);
lean_inc_ref(v_resultSnap_2507_);
v_task_2508_ = lean_ctor_get(v_resultSnap_2507_, 3);
v_isSharedCheck_2531_ = !lean_is_exclusive(v_resultSnap_2507_);
if (v_isSharedCheck_2531_ == 0)
{
lean_object* v_unused_2532_; lean_object* v_unused_2533_; lean_object* v_unused_2534_; 
v_unused_2532_ = lean_ctor_get(v_resultSnap_2507_, 2);
lean_dec(v_unused_2532_);
v_unused_2533_ = lean_ctor_get(v_resultSnap_2507_, 1);
lean_dec(v_unused_2533_);
v_unused_2534_ = lean_ctor_get(v_resultSnap_2507_, 0);
lean_dec(v_unused_2534_);
v___x_2510_ = v_resultSnap_2507_;
v_isShared_2511_ = v_isSharedCheck_2531_;
goto v_resetjp_2509_;
}
else
{
lean_inc(v_task_2508_);
lean_dec(v_resultSnap_2507_);
v___x_2510_ = lean_box(0);
v_isShared_2511_ = v_isSharedCheck_2531_;
goto v_resetjp_2509_;
}
v_resetjp_2509_:
{
lean_object* v___x_2512_; lean_object* v___f_2513_; lean_object* v___x_2514_; uint8_t v___x_2515_; lean_object* v___x_2516_; lean_object* v_toProcessingContext_2517_; lean_object* v_pos_2518_; lean_object* v_endPos_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2526_; 
v___x_2512_ = lean_box(v_sync_2493_);
lean_inc_ref(v_a_2496_);
lean_inc_ref(v___x_2506_);
lean_inc(v___x_2505_);
lean_inc_ref(v_newParserState_2504_);
lean_inc(v_stx_2500_);
v___f_2513_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1___boxed), 10, 8);
lean_closure_set(v___f_2513_, 0, v_val_2503_);
lean_closure_set(v___f_2513_, 1, v_stx_2500_);
lean_closure_set(v___f_2513_, 2, v_revCmds_2495_);
lean_closure_set(v___f_2513_, 3, v_newParserState_2504_);
lean_closure_set(v___f_2513_, 4, v___x_2505_);
lean_closure_set(v___f_2513_, 5, v___x_2512_);
lean_closure_set(v___f_2513_, 6, v___x_2506_);
lean_closure_set(v___f_2513_, 7, v_a_2496_);
v___x_2514_ = lean_unsigned_to_nat(0u);
v___x_2515_ = 1;
v___x_2516_ = l_BaseIO_chainTask___redArg(v_task_2508_, v___f_2513_, v___x_2514_, v___x_2515_);
v_toProcessingContext_2517_ = lean_ctor_get(v_a_2496_, 0);
v_pos_2518_ = lean_ctor_get(v_newParserState_2504_, 0);
lean_inc(v_pos_2518_);
lean_dec_ref(v_newParserState_2504_);
v_endPos_2519_ = lean_ctor_get(v_toProcessingContext_2517_, 3);
v___x_2520_ = lean_box(0);
lean_inc(v_endPos_2519_);
v___x_2521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2521_, 0, v_pos_2518_);
lean_ctor_set(v___x_2521_, 1, v_endPos_2519_);
v___x_2522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2521_);
v___x_2523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2523_, 0, v___x_2506_);
v___x_2524_ = l_IO_Promise_result_x21___redArg(v___x_2505_);
lean_dec(v___x_2505_);
if (v_isShared_2511_ == 0)
{
lean_ctor_set(v___x_2510_, 3, v___x_2524_);
lean_ctor_set(v___x_2510_, 2, v___x_2523_);
lean_ctor_set(v___x_2510_, 1, v___x_2522_);
lean_ctor_set(v___x_2510_, 0, v___x_2520_);
v___x_2526_ = v___x_2510_;
goto v_reusejp_2525_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v___x_2520_);
lean_ctor_set(v_reuseFailAlloc_2530_, 1, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2530_, 2, v___x_2523_);
lean_ctor_set(v_reuseFailAlloc_2530_, 3, v___x_2524_);
v___x_2526_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2525_;
}
v_reusejp_2525_:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; 
v___x_2527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2527_, 0, v___x_2526_);
v___x_2528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2528_, 0, v_toSnapshot_2499_);
lean_ctor_set(v___x_2528_, 1, v_stx_2500_);
lean_ctor_set(v___x_2528_, 2, v_parserState_2501_);
lean_ctor_set(v___x_2528_, 3, v_elabSnap_2502_);
lean_ctor_set(v___x_2528_, 4, v___x_2527_);
v___x_2529_ = lean_io_promise_resolve(v___x_2528_, v_prom_2492_);
lean_dec(v_prom_2492_);
return v___x_2529_;
}
}
}
v___jp_2535_:
{
lean_object* v___x_2536_; 
v___x_2536_ = lean_box(0);
return v___x_2536_;
}
v___jp_2537_:
{
goto v___jp_2535_;
}
v___jp_2544_:
{
lean_object* v___x_2562_; uint8_t v___x_2563_; 
v___x_2562_ = l_Lean_Language_SnapshotTask_ReportingRange_ofOptionInheriting(v___y_2561_);
v___x_2563_ = l_Lean_Parser_isTerminalCommand(v___y_2559_);
if (v___x_2563_ == 0)
{
lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; 
v___x_2564_ = lean_io_promise_new();
v___x_2565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2564_);
v___x_2566_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2562_, v___y_2552_, v___y_2545_, v_revCmds_2495_, v___y_2548_, v___y_2550_, v_a_2496_, v___y_2554_, v___y_2560_, v___y_2556_, v___y_2549_, v___y_2555_, v___y_2546_, v___x_2542_, v___f_2541_, v___f_2540_, v___f_2539_, v___y_2557_, v_cmdState_2491_, v___y_2547_, v___x_2543_, v___y_2551_, v___y_2553_, v___y_2558_, v_prom_2492_, v_old_x3f_2489_, v_parseCancelTk_2494_, v___x_2565_);
lean_dec(v_prom_2492_);
lean_dec_ref(v___y_2551_);
lean_dec(v___y_2546_);
lean_dec(v___y_2552_);
v___y_2538_ = v___x_2566_;
goto v___jp_2537_;
}
else
{
lean_object* v___x_2567_; lean_object* v___x_2568_; 
v___x_2567_ = lean_box(0);
v___x_2568_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2562_, v___y_2552_, v___y_2545_, v_revCmds_2495_, v___y_2548_, v___y_2550_, v_a_2496_, v___y_2554_, v___y_2560_, v___y_2556_, v___y_2549_, v___y_2555_, v___y_2546_, v___x_2542_, v___f_2541_, v___f_2540_, v___f_2539_, v___y_2557_, v_cmdState_2491_, v___y_2547_, v___x_2543_, v___y_2551_, v___y_2553_, v___y_2558_, v_prom_2492_, v_old_x3f_2489_, v_parseCancelTk_2494_, v___x_2567_);
lean_dec(v_prom_2492_);
lean_dec_ref(v___y_2551_);
lean_dec(v___y_2546_);
lean_dec(v___y_2552_);
v___y_2538_ = v___x_2568_;
goto v___jp_2537_;
}
}
v___jp_2569_:
{
lean_object* v___x_2586_; 
lean_inc(v___y_2583_);
v___x_2586_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(v___y_2583_);
if (!lean_is_scalar(v___x_2586_))
{
lean_object* v_val_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2596_; 
v_val_2588_ = lean_ctor_get(v___x_2586_, 0);
v_isSharedCheck_2596_ = !lean_is_exclusive(v___x_2586_);
if (v_isSharedCheck_2596_ == 0)
{
v___x_2590_ = v___x_2586_;
v_isShared_2591_ = v_isSharedCheck_2596_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_val_2588_);
lean_dec(v___x_2586_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2596_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2592_; lean_object* v___x_2594_; 
lean_inc(v_val_2588_);
v___x_2592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2592_, 0, v_val_2588_);
lean_ctor_set(v___x_2592_, 1, v_val_2588_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 0, v___x_2592_);
v___x_2594_ = v___x_2590_;
goto v_reusejp_2593_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v___x_2592_);
v___x_2594_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2593_;
}
v_reusejp_2593_:
{
v___y_2545_ = v___y_2570_;
v___y_2546_ = v___y_2571_;
v___y_2547_ = v___y_2572_;
v___y_2548_ = v___y_2573_;
v___y_2549_ = v_fst_2584_;
v___y_2550_ = v___y_2574_;
v___y_2551_ = v___y_2575_;
v___y_2552_ = v___y_2576_;
v___y_2553_ = v___y_2577_;
v___y_2554_ = v___y_2578_;
v___y_2555_ = v___y_2579_;
v___y_2556_ = v___y_2580_;
v___y_2557_ = v___y_2581_;
v___y_2558_ = v_snd_2585_;
v___y_2559_ = v___y_2583_;
v___y_2560_ = v___y_2582_;
v___y_2561_ = v___x_2594_;
goto v___jp_2544_;
}
}
}
else
{
lean_object* v___x_2587_; 
v___x_2587_ = lean_box(0);
v___y_2545_ = v___y_2570_;
v___y_2546_ = v___y_2571_;
v___y_2547_ = v___y_2572_;
v___y_2548_ = v___y_2573_;
v___y_2549_ = v_fst_2584_;
v___y_2550_ = v___y_2574_;
v___y_2551_ = v___y_2575_;
v___y_2552_ = v___y_2576_;
v___y_2553_ = v___y_2577_;
v___y_2554_ = v___y_2578_;
v___y_2555_ = v___y_2579_;
v___y_2556_ = v___y_2580_;
v___y_2557_ = v___y_2581_;
v___y_2558_ = v_snd_2585_;
v___y_2559_ = v___y_2583_;
v___y_2560_ = v___y_2582_;
v___y_2561_ = v___x_2587_;
goto v___jp_2544_;
}
}
v___jp_2597_:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; uint8_t v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; 
v___x_2601_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
v___x_2602_ = l_Lean_Name_str___override(v___y_2600_, v___x_2601_);
v___x_2603_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2604_ = l_Lean_Name_str___override(v___x_2602_, v___x_2603_);
v___x_2605_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2606_ = l_Lean_Name_str___override(v___x_2604_, v___x_2605_);
v___x_2607_ = l_Lean_Name_str___override(v___x_2606_, v___x_2603_);
v___x_2608_ = lean_unsigned_to_nat(0u);
v___x_2609_ = l_Lean_Name_num___override(v___x_2607_, v___x_2608_);
v___x_2610_ = l_Lean_Name_str___override(v___x_2609_, v___x_2603_);
v___x_2611_ = l_Lean_Name_str___override(v___x_2610_, v___x_2605_);
v___x_2612_ = l_Lean_Name_str___override(v___x_2611_, v___x_2603_);
v___x_2613_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2614_ = l_Lean_Name_str___override(v___x_2612_, v___x_2613_);
v___x_2615_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2616_ = l_Lean_Name_str___override(v___x_2614_, v___x_2615_);
v___x_2617_ = l_Lean_Name_toString(v___x_2616_, v___y_2599_);
v___x_2618_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2619_ = lean_box(0);
v___x_2620_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_2621_ = 0;
v___x_2622_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2622_, 0, v___x_2617_);
lean_ctor_set(v___x_2622_, 1, v___x_2618_);
lean_ctor_set(v___x_2622_, 2, v___x_2619_);
lean_ctor_set(v___x_2622_, 3, v___x_2620_);
lean_ctor_set_uint8(v___x_2622_, sizeof(void*)*4, v___x_2621_);
v___x_2623_ = lean_box(0);
v___x_2624_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3);
v___x_2625_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4));
lean_inc_ref_n(v___x_2622_, 3);
v___x_2626_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2626_, 0, v___x_2622_);
lean_ctor_set(v___x_2626_, 1, v_cmdState_2491_);
lean_ctor_set(v___x_2626_, 2, v___x_2625_);
v___x_2627_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_2619_, v___x_2626_);
v___x_2628_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_2619_, v___x_2622_);
v___x_2629_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5);
v___x_2630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2622_);
lean_ctor_set(v___x_2630_, 1, v___x_2624_);
lean_ctor_set(v___x_2630_, 2, v___x_2627_);
lean_ctor_set(v___x_2630_, 3, v___x_2628_);
lean_ctor_set(v___x_2630_, 4, v___x_2629_);
v___x_2631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2631_, 0, v___x_2622_);
lean_ctor_set(v___x_2631_, 1, v___x_2623_);
lean_ctor_set(v___x_2631_, 2, v___y_2598_);
lean_ctor_set(v___x_2631_, 3, v___x_2630_);
lean_ctor_set(v___x_2631_, 4, v___x_2619_);
v___x_2632_ = lean_io_promise_resolve(v___x_2631_, v_prom_2492_);
lean_dec(v_prom_2492_);
v___x_2633_ = lean_box(0);
return v___x_2633_;
}
v___jp_2634_:
{
uint8_t v___x_2645_; uint8_t v___x_2646_; 
v___x_2645_ = l_IO_CancelToken_isSet(v_parseCancelTk_2494_);
v___x_2646_ = 1;
if (v___x_2645_ == 0)
{
lean_dec(v___y_2644_);
if (v_sync_2493_ == 0)
{
lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; uint8_t v___x_2652_; 
v___x_2647_ = lean_io_promise_new();
v___x_2648_ = lean_io_promise_new();
v___x_2649_ = lean_io_promise_new();
v___x_2650_ = lean_io_promise_new();
v___x_2651_ = l_Lean_internal_cmdlineSnapshots;
v___x_2652_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v___y_2643_, v___x_2651_);
lean_dec_ref(v___y_2643_);
if (v___x_2652_ == 0)
{
lean_inc(v___y_2641_);
v___y_2570_ = v___y_2635_;
v___y_2571_ = v___x_2648_;
v___y_2572_ = v___x_2649_;
v___y_2573_ = v___y_2636_;
v___y_2574_ = v___x_2645_;
v___y_2575_ = v___y_2637_;
v___y_2576_ = v___x_2650_;
v___y_2577_ = v___x_2651_;
v___y_2578_ = v___y_2638_;
v___y_2579_ = v___x_2647_;
v___y_2580_ = v___x_2646_;
v___y_2581_ = v___y_2639_;
v___y_2582_ = v___y_2640_;
v___y_2583_ = v___y_2641_;
v_fst_2584_ = v___y_2641_;
v_snd_2585_ = v___y_2642_;
goto v___jp_2569_;
}
else
{
uint8_t v___x_2653_; 
lean_inc(v___y_2641_);
v___x_2653_ = l_Lean_Parser_isTerminalCommand(v___y_2641_);
if (v___x_2653_ == 0)
{
lean_object* v___x_2654_; lean_object* v___x_2655_; 
lean_dec_ref(v___y_2642_);
v___x_2654_ = lean_box(0);
v___x_2655_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v___y_2570_ = v___y_2635_;
v___y_2571_ = v___x_2648_;
v___y_2572_ = v___x_2649_;
v___y_2573_ = v___y_2636_;
v___y_2574_ = v___x_2645_;
v___y_2575_ = v___y_2637_;
v___y_2576_ = v___x_2650_;
v___y_2577_ = v___x_2651_;
v___y_2578_ = v___y_2638_;
v___y_2579_ = v___x_2647_;
v___y_2580_ = v___x_2646_;
v___y_2581_ = v___y_2639_;
v___y_2582_ = v___y_2640_;
v___y_2583_ = v___y_2641_;
v_fst_2584_ = v___x_2654_;
v_snd_2585_ = v___x_2655_;
goto v___jp_2569_;
}
else
{
lean_inc(v___y_2641_);
v___y_2570_ = v___y_2635_;
v___y_2571_ = v___x_2648_;
v___y_2572_ = v___x_2649_;
v___y_2573_ = v___y_2636_;
v___y_2574_ = v___x_2645_;
v___y_2575_ = v___y_2637_;
v___y_2576_ = v___x_2650_;
v___y_2577_ = v___x_2651_;
v___y_2578_ = v___y_2638_;
v___y_2579_ = v___x_2647_;
v___y_2580_ = v___x_2646_;
v___y_2581_ = v___y_2639_;
v___y_2582_ = v___y_2640_;
v___y_2583_ = v___y_2641_;
v_fst_2584_ = v___y_2641_;
v_snd_2585_ = v___y_2642_;
goto v___jp_2569_;
}
}
}
else
{
lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___f_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; 
lean_dec_ref(v___y_2643_);
lean_dec_ref(v___y_2642_);
lean_dec(v___y_2641_);
v___x_2656_ = lean_box(v___x_2645_);
v___x_2657_ = lean_box(v___x_2646_);
lean_inc_ref(v_a_2496_);
v___f_2658_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8___boxed), 20, 19);
lean_closure_set(v___f_2658_, 0, v___y_2635_);
lean_closure_set(v___f_2658_, 1, v_revCmds_2495_);
lean_closure_set(v___f_2658_, 2, v___y_2636_);
lean_closure_set(v___f_2658_, 3, v___x_2656_);
lean_closure_set(v___f_2658_, 4, v_a_2496_);
lean_closure_set(v___f_2658_, 5, v___y_2638_);
lean_closure_set(v___f_2658_, 6, v___y_2640_);
lean_closure_set(v___f_2658_, 7, v___x_2657_);
lean_closure_set(v___f_2658_, 8, v___x_2542_);
lean_closure_set(v___f_2658_, 9, v___f_2541_);
lean_closure_set(v___f_2658_, 10, v___f_2540_);
lean_closure_set(v___f_2658_, 11, v___f_2539_);
lean_closure_set(v___f_2658_, 12, v___y_2639_);
lean_closure_set(v___f_2658_, 13, v_cmdState_2491_);
lean_closure_set(v___f_2658_, 14, v___x_2543_);
lean_closure_set(v___f_2658_, 15, v___y_2637_);
lean_closure_set(v___f_2658_, 16, v_prom_2492_);
lean_closure_set(v___f_2658_, 17, v_old_x3f_2489_);
lean_closure_set(v___f_2658_, 18, v_parseCancelTk_2494_);
v___x_2659_ = lean_unsigned_to_nat(0u);
v___x_2660_ = lean_io_as_task(v___f_2658_, v___x_2659_);
lean_dec_ref(v___x_2660_);
goto v___jp_2535_;
}
}
else
{
lean_dec_ref(v___y_2643_);
lean_dec(v___y_2641_);
lean_dec(v___y_2640_);
lean_dec(v___y_2639_);
lean_dec_ref(v___y_2638_);
lean_dec_ref(v___y_2637_);
lean_dec_ref(v___y_2636_);
lean_dec(v___y_2635_);
lean_dec(v_revCmds_2495_);
lean_dec_ref(v_parseCancelTk_2494_);
if (lean_obj_tag(v_old_x3f_2489_) == 1)
{
lean_object* v_val_2661_; lean_object* v___x_2662_; lean_object* v_children_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; uint8_t v___x_2666_; 
v_val_2661_ = lean_ctor_get(v_old_x3f_2489_, 0);
lean_inc(v_val_2661_);
lean_dec_ref_known(v_old_x3f_2489_, 1);
v___x_2662_ = l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__5(v_val_2661_);
v_children_2663_ = lean_ctor_get(v___x_2662_, 1);
lean_inc_ref(v_children_2663_);
lean_dec_ref(v___x_2662_);
v___x_2664_ = lean_unsigned_to_nat(0u);
v___x_2665_ = lean_array_get_size(v_children_2663_);
v___x_2666_ = lean_nat_dec_lt(v___x_2664_, v___x_2665_);
if (v___x_2666_ == 0)
{
lean_dec_ref(v_children_2663_);
v___y_2598_ = v___y_2642_;
v___y_2599_ = v___x_2646_;
v___y_2600_ = v___y_2644_;
goto v___jp_2597_;
}
else
{
lean_object* v___x_2667_; size_t v___x_2668_; size_t v___x_2669_; lean_object* v___x_2670_; 
v___x_2667_ = lean_box(0);
v___x_2668_ = ((size_t)0ULL);
v___x_2669_ = lean_usize_of_nat(v___x_2665_);
v___x_2670_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_children_2663_, v___x_2668_, v___x_2669_, v___x_2667_);
lean_dec_ref(v_children_2663_);
v___y_2598_ = v___y_2642_;
v___y_2599_ = v___x_2646_;
v___y_2600_ = v___y_2644_;
goto v___jp_2597_;
}
}
else
{
lean_dec(v_old_x3f_2489_);
v___y_2598_ = v___y_2642_;
v___y_2599_ = v___x_2646_;
v___y_2600_ = v___y_2644_;
goto v___jp_2597_;
}
}
}
v___jp_2672_:
{
lean_object* v_env_2673_; lean_object* v_scopes_2674_; lean_object* v___x_2675_; lean_object* v_opts_2676_; lean_object* v_currNamespace_2677_; lean_object* v_openDecls_2678_; lean_object* v___x_2679_; lean_object* v___f_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v_snd_2684_; 
v_env_2673_ = lean_ctor_get(v_cmdState_2491_, 0);
v_scopes_2674_ = lean_ctor_get(v_cmdState_2491_, 2);
v___x_2675_ = l_List_head_x21___redArg(v___x_2542_, v_scopes_2674_);
v_opts_2676_ = lean_ctor_get(v___x_2675_, 1);
lean_inc_ref_n(v_opts_2676_, 2);
v_currNamespace_2677_ = lean_ctor_get(v___x_2675_, 2);
lean_inc(v_currNamespace_2677_);
v_openDecls_2678_ = lean_ctor_get(v___x_2675_, 3);
lean_inc(v_openDecls_2678_);
lean_dec(v___x_2675_);
lean_inc_ref(v_env_2673_);
v___x_2679_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2679_, 0, v_env_2673_);
lean_ctor_set(v___x_2679_, 1, v_opts_2676_);
lean_ctor_set(v___x_2679_, 2, v_currNamespace_2677_);
lean_ctor_set(v___x_2679_, 3, v_openDecls_2678_);
lean_inc_ref(v_parserState_2490_);
lean_inc_ref(v_a_2496_);
v___f_2680_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2680_, 0, v_a_2496_);
lean_closure_set(v___f_2680_, 1, v___x_2679_);
lean_closure_set(v___f_2680_, 2, v_parserState_2490_);
v___x_2681_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__7));
v___x_2682_ = lean_box(0);
v___x_2683_ = lean_profileit(v___x_2681_, v_opts_2676_, v___f_2680_, v___x_2682_);
v_snd_2684_ = lean_ctor_get(v___x_2683_, 1);
lean_inc(v_snd_2684_);
if (lean_obj_tag(v_old_x3f_2489_) == 1)
{
lean_object* v_val_2685_; lean_object* v_fst_2686_; lean_object* v_fst_2687_; lean_object* v_snd_2688_; lean_object* v_pos_2689_; lean_object* v_toSnapshot_2690_; lean_object* v_stx_2691_; lean_object* v_parserState_2692_; lean_object* v_elabSnap_2693_; lean_object* v_nextCmdSnap_x3f_2694_; uint8_t v___x_2695_; 
v_val_2685_ = lean_ctor_get(v_old_x3f_2489_, 0);
v_fst_2686_ = lean_ctor_get(v___x_2683_, 0);
lean_inc_n(v_fst_2686_, 2);
lean_dec(v___x_2683_);
v_fst_2687_ = lean_ctor_get(v_snd_2684_, 0);
lean_inc(v_fst_2687_);
v_snd_2688_ = lean_ctor_get(v_snd_2684_, 1);
lean_inc(v_snd_2688_);
lean_dec(v_snd_2684_);
v_pos_2689_ = lean_ctor_get(v_parserState_2490_, 0);
lean_inc(v_pos_2689_);
lean_dec_ref(v_parserState_2490_);
v_toSnapshot_2690_ = lean_ctor_get(v_val_2685_, 0);
v_stx_2691_ = lean_ctor_get(v_val_2685_, 1);
v_parserState_2692_ = lean_ctor_get(v_val_2685_, 2);
v_elabSnap_2693_ = lean_ctor_get(v_val_2685_, 3);
v_nextCmdSnap_x3f_2694_ = lean_ctor_get(v_val_2685_, 4);
lean_inc(v_stx_2691_);
v___x_2695_ = l_Lean_Syntax_eqWithInfo(v_fst_2686_, v_stx_2691_);
if (v___x_2695_ == 0)
{
if (!lean_is_scalar(v_nextCmdSnap_x3f_2694_))
{
lean_object* v_val_2696_; lean_object* v___x_2697_; 
v_val_2696_ = lean_ctor_get(v_nextCmdSnap_x3f_2694_, 0);
lean_inc(v_val_2696_);
v___x_2697_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___x_2671_, v_val_2696_);
lean_inc_ref(v_opts_2676_);
lean_inc(v_fst_2687_);
lean_inc(v_fst_2686_);
v___y_2635_ = v_fst_2686_;
v___y_2636_ = v_fst_2687_;
v___y_2637_ = v_opts_2676_;
v___y_2638_ = v_snd_2688_;
v___y_2639_ = v_pos_2689_;
v___y_2640_ = v___x_2682_;
v___y_2641_ = v_fst_2686_;
v___y_2642_ = v_fst_2687_;
v___y_2643_ = v_opts_2676_;
v___y_2644_ = v___x_2682_;
goto v___jp_2634_;
}
else
{
lean_inc_ref(v_opts_2676_);
lean_inc(v_fst_2687_);
lean_inc(v_fst_2686_);
v___y_2635_ = v_fst_2686_;
v___y_2636_ = v_fst_2687_;
v___y_2637_ = v_opts_2676_;
v___y_2638_ = v_snd_2688_;
v___y_2639_ = v_pos_2689_;
v___y_2640_ = v___x_2682_;
v___y_2641_ = v_fst_2686_;
v___y_2642_ = v_fst_2687_;
v___y_2643_ = v_opts_2676_;
v___y_2644_ = v___x_2682_;
goto v___jp_2634_;
}
}
else
{
lean_inc(v_val_2685_);
lean_dec(v_pos_2689_);
lean_dec(v_snd_2688_);
lean_dec(v_fst_2686_);
lean_dec_ref_known(v_old_x3f_2489_, 1);
lean_dec_ref(v_opts_2676_);
lean_dec_ref(v_parseCancelTk_2494_);
lean_dec_ref(v_cmdState_2491_);
if (lean_obj_tag(v_nextCmdSnap_x3f_2694_) == 1)
{
lean_object* v_val_2698_; 
lean_inc_ref(v_nextCmdSnap_x3f_2694_);
lean_inc_ref(v_elabSnap_2693_);
lean_inc_ref(v_parserState_2692_);
lean_inc(v_stx_2691_);
lean_inc_ref(v_toSnapshot_2690_);
lean_dec(v_val_2685_);
v_val_2698_ = lean_ctor_get(v_nextCmdSnap_x3f_2694_, 0);
lean_inc(v_val_2698_);
lean_dec_ref_known(v_nextCmdSnap_x3f_2694_, 1);
v_toSnapshot_2499_ = v_toSnapshot_2690_;
v_stx_2500_ = v_stx_2691_;
v_parserState_2501_ = v_parserState_2692_;
v_elabSnap_2502_ = v_elabSnap_2693_;
v_val_2503_ = v_val_2698_;
v_newParserState_2504_ = v_fst_2687_;
goto v___jp_2498_;
}
else
{
lean_object* v___x_2699_; 
lean_dec(v_fst_2687_);
lean_dec(v_revCmds_2495_);
v___x_2699_ = lean_io_promise_resolve(v_val_2685_, v_prom_2492_);
lean_dec(v_prom_2492_);
return v___x_2699_;
}
}
}
else
{
lean_object* v_fst_2700_; lean_object* v_fst_2701_; lean_object* v_snd_2702_; lean_object* v_pos_2703_; 
v_fst_2700_ = lean_ctor_get(v___x_2683_, 0);
lean_inc_n(v_fst_2700_, 2);
lean_dec(v___x_2683_);
v_fst_2701_ = lean_ctor_get(v_snd_2684_, 0);
lean_inc_n(v_fst_2701_, 2);
v_snd_2702_ = lean_ctor_get(v_snd_2684_, 1);
lean_inc(v_snd_2702_);
lean_dec(v_snd_2684_);
v_pos_2703_ = lean_ctor_get(v_parserState_2490_, 0);
lean_inc(v_pos_2703_);
lean_dec_ref(v_parserState_2490_);
lean_inc_ref(v_opts_2676_);
v___y_2635_ = v_fst_2700_;
v___y_2636_ = v_fst_2701_;
v___y_2637_ = v_opts_2676_;
v___y_2638_ = v_snd_2702_;
v___y_2639_ = v_pos_2703_;
v___y_2640_ = v___x_2682_;
v___y_2641_ = v_fst_2700_;
v___y_2642_ = v_fst_2701_;
v___y_2643_ = v_opts_2676_;
v___y_2644_ = v___x_2682_;
goto v___jp_2634_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0(lean_object* v_oldResult_2720_, lean_object* v_stx_2721_, lean_object* v_revCmds_2722_, lean_object* v_newParserState_2723_, lean_object* v_val_2724_, uint8_t v_sync_2725_, lean_object* v_val_2726_, lean_object* v_a_2727_, lean_object* v_oldNext_2728_){
_start:
{
lean_object* v_cmdState_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; 
v_cmdState_2730_ = lean_ctor_get(v_oldResult_2720_, 1);
lean_inc_ref(v_cmdState_2730_);
lean_dec_ref(v_oldResult_2720_);
v___x_2731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2731_, 0, v_oldNext_2728_);
v___x_2732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2732_, 0, v_stx_2721_);
lean_ctor_set(v___x_2732_, 1, v_revCmds_2722_);
v___x_2733_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2731_, v_newParserState_2723_, v_cmdState_2730_, v_val_2724_, v_sync_2725_, v_val_2726_, v___x_2732_, v_a_2727_);
return v___x_2733_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___boxed(lean_object** _args){
lean_object* v___x_2734_ = _args[0];
lean_object* v_val_2735_ = _args[1];
lean_object* v_fst_2736_ = _args[2];
lean_object* v_revCmds_2737_ = _args[3];
lean_object* v_fst_2738_ = _args[4];
lean_object* v_val_2739_ = _args[5];
lean_object* v_a_2740_ = _args[6];
lean_object* v_snd_2741_ = _args[7];
lean_object* v___x_2742_ = _args[8];
lean_object* v___x_2743_ = _args[9];
lean_object* v_fst_2744_ = _args[10];
lean_object* v_val_2745_ = _args[11];
lean_object* v_val_2746_ = _args[12];
lean_object* v___x_2747_ = _args[13];
lean_object* v___f_2748_ = _args[14];
lean_object* v___f_2749_ = _args[15];
lean_object* v___f_2750_ = _args[16];
lean_object* v_pos_2751_ = _args[17];
lean_object* v_cmdState_2752_ = _args[18];
lean_object* v_val_2753_ = _args[19];
lean_object* v___x_2754_ = _args[20];
lean_object* v_opts_2755_ = _args[21];
lean_object* v___x_2756_ = _args[22];
lean_object* v_snd_2757_ = _args[23];
lean_object* v_prom_2758_ = _args[24];
lean_object* v_old_x3f_2759_ = _args[25];
lean_object* v_parseCancelTk_2760_ = _args[26];
lean_object* v_next_x3f_2761_ = _args[27];
lean_object* v___y_2762_ = _args[28];
_start:
{
uint8_t v_val_36731__boxed_2763_; uint8_t v___x_36734__boxed_2764_; lean_object* v_res_2765_; 
v_val_36731__boxed_2763_ = lean_unbox(v_val_2739_);
v___x_36734__boxed_2764_ = lean_unbox(v___x_2743_);
v_res_2765_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2734_, v_val_2735_, v_fst_2736_, v_revCmds_2737_, v_fst_2738_, v_val_36731__boxed_2763_, v_a_2740_, v_snd_2741_, v___x_2742_, v___x_36734__boxed_2764_, v_fst_2744_, v_val_2745_, v_val_2746_, v___x_2747_, v___f_2748_, v___f_2749_, v___f_2750_, v_pos_2751_, v_cmdState_2752_, v_val_2753_, v___x_2754_, v_opts_2755_, v___x_2756_, v_snd_2757_, v_prom_2758_, v_old_x3f_2759_, v_parseCancelTk_2760_, v_next_x3f_2761_);
lean_dec(v_prom_2758_);
lean_dec_ref(v___x_2756_);
lean_dec_ref(v_opts_2755_);
lean_dec(v_val_2746_);
lean_dec_ref(v_a_2740_);
lean_dec(v_val_2735_);
return v_res_2765_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___boxed(lean_object* v_old_x3f_2766_, lean_object* v_parserState_2767_, lean_object* v_cmdState_2768_, lean_object* v_prom_2769_, lean_object* v_sync_2770_, lean_object* v_parseCancelTk_2771_, lean_object* v_revCmds_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_){
_start:
{
uint8_t v_sync_boxed_2775_; lean_object* v_res_2776_; 
v_sync_boxed_2775_ = lean_unbox(v_sync_2770_);
v_res_2776_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v_old_x3f_2766_, v_parserState_2767_, v_cmdState_2768_, v_prom_2769_, v_sync_boxed_2775_, v_parseCancelTk_2771_, v_revCmds_2772_, v_a_2773_);
lean_dec_ref(v_a_2773_);
return v_res_2776_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6(lean_object* v_as_2777_, size_t v_i_2778_, size_t v_stop_2779_, lean_object* v_b_2780_, lean_object* v___y_2781_){
_start:
{
lean_object* v___x_2783_; 
v___x_2783_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_as_2777_, v_i_2778_, v_stop_2779_, v_b_2780_);
return v___x_2783_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___boxed(lean_object* v_as_2784_, lean_object* v_i_2785_, lean_object* v_stop_2786_, lean_object* v_b_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_){
_start:
{
size_t v_i_boxed_2790_; size_t v_stop_boxed_2791_; lean_object* v_res_2792_; 
v_i_boxed_2790_ = lean_unbox_usize(v_i_2785_);
lean_dec(v_i_2785_);
v_stop_boxed_2791_ = lean_unbox_usize(v_stop_2786_);
lean_dec(v_stop_2786_);
v_res_2792_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6(v_as_2784_, v_i_boxed_2790_, v_stop_boxed_2791_, v_b_2787_, v___y_2788_);
lean_dec_ref(v___y_2788_);
lean_dec_ref(v_as_2784_);
return v_res_2792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(lean_object* v_opts_2793_, lean_object* v_opt_2794_){
_start:
{
lean_object* v_name_2795_; lean_object* v_map_2796_; lean_object* v___x_2797_; 
v_name_2795_ = lean_ctor_get(v_opt_2794_, 0);
v_map_2796_ = lean_ctor_get(v_opts_2793_, 0);
v___x_2797_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2796_, v_name_2795_);
if (!lean_is_scalar(v___x_2797_))
{
lean_object* v_val_2799_; lean_object* v___x_2801_; uint8_t v_isShared_2802_; uint8_t v_isSharedCheck_2808_; 
v_val_2799_ = lean_ctor_get(v___x_2797_, 0);
v_isSharedCheck_2808_ = !lean_is_exclusive(v___x_2797_);
if (v_isSharedCheck_2808_ == 0)
{
v___x_2801_ = v___x_2797_;
v_isShared_2802_ = v_isSharedCheck_2808_;
goto v_resetjp_2800_;
}
else
{
lean_inc(v_val_2799_);
lean_dec(v___x_2797_);
v___x_2801_ = lean_box(0);
v_isShared_2802_ = v_isSharedCheck_2808_;
goto v_resetjp_2800_;
}
v_resetjp_2800_:
{
if (lean_obj_tag(v_val_2799_) == 0)
{
lean_object* v_v_2803_; lean_object* v___x_2805_; 
v_v_2803_ = lean_ctor_get(v_val_2799_, 0);
lean_inc_ref(v_v_2803_);
lean_dec_ref_known(v_val_2799_, 1);
if (v_isShared_2802_ == 0)
{
lean_ctor_set(v___x_2801_, 0, v_v_2803_);
v___x_2805_ = v___x_2801_;
goto v_reusejp_2804_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v_v_2803_);
v___x_2805_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2804_;
}
v_reusejp_2804_:
{
return v___x_2805_;
}
}
else
{
lean_object* v___x_2807_; 
lean_del_object(v___x_2801_);
lean_dec(v_val_2799_);
v___x_2807_ = lean_box(0);
return v___x_2807_;
}
}
}
else
{
lean_object* v___x_2798_; 
v___x_2798_ = lean_box(0);
return v___x_2798_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0___boxed(lean_object* v_opts_2809_, lean_object* v_opt_2810_){
_start:
{
lean_object* v_res_2811_; 
v_res_2811_ = l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(v_opts_2809_, v_opt_2810_);
lean_dec_ref(v_opt_2810_);
lean_dec_ref(v_opts_2809_);
return v_res_2811_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__0(lean_object* v___x_2812_, lean_object* v_x_2813_){
_start:
{
lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; 
v___x_2814_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2812_);
v___x_2815_ = lean_box(0);
v___x_2816_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2816_, 0, v_x_2813_);
lean_ctor_set(v___x_2816_, 1, v___x_2814_);
lean_ctor_set(v___x_2816_, 2, v___x_2815_);
return v___x_2816_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5(void){
_start:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; 
v___x_2824_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4));
v___x_2825_ = l_Lean_MessageData_ofFormat(v___x_2824_);
return v___x_2825_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(lean_object* v_setupImports_2826_, lean_object* v_stx_2827_, lean_object* v_origStx_2828_, lean_object* v_toProcessingContext_2829_, lean_object* v_fileMap_2830_, lean_object* v_parserState_2831_, lean_object* v_a_2832_, lean_object* v___x_2833_, lean_object* v___x_2834_, lean_object* v___x_2835_, lean_object* v___x_2836_, lean_object* v___y_2837_){
_start:
{
lean_object* v_toProcessingContext_2839_; lean_object* v___x_2840_; 
v_toProcessingContext_2839_ = lean_ctor_get(v___y_2837_, 0);
lean_inc_ref(v_toProcessingContext_2839_);
lean_inc(v_stx_2827_);
v___x_2840_ = lean_apply_3(v_setupImports_2826_, v_stx_2827_, v_toProcessingContext_2839_, lean_box(0));
if (lean_ptr_tag(v___x_2840_) == 0)
{
lean_object* v_a_2841_; lean_object* v___x_2843_; uint8_t v_isShared_2844_; uint8_t v_isSharedCheck_3037_; 
v_a_2841_ = lean_ctor_get(v___x_2840_, 0);
v_isSharedCheck_3037_ = !lean_is_exclusive(v___x_2840_);
if (v_isSharedCheck_3037_ == 0)
{
v___x_2843_ = v___x_2840_;
v_isShared_2844_ = v_isSharedCheck_3037_;
goto v_resetjp_2842_;
}
else
{
lean_inc(v_a_2841_);
lean_dec(v___x_2840_);
v___x_2843_ = lean_box(0);
v_isShared_2844_ = v_isSharedCheck_3037_;
goto v_resetjp_2842_;
}
v_resetjp_2842_:
{
if (lean_obj_tag(v_a_2841_) == 0)
{
lean_object* v_a_2845_; lean_object* v___x_2847_; 
lean_dec_ref(v___x_2836_);
lean_dec(v___x_2834_);
lean_dec(v___x_2833_);
lean_dec_ref(v_parserState_2831_);
lean_dec_ref(v_fileMap_2830_);
lean_dec_ref(v_toProcessingContext_2829_);
lean_dec(v_origStx_2828_);
lean_dec(v_stx_2827_);
v_a_2845_ = lean_ctor_get(v_a_2841_, 0);
lean_inc(v_a_2845_);
lean_dec_ref_known(v_a_2841_, 1);
if (v_isShared_2844_ == 0)
{
lean_ctor_set(v___x_2843_, 0, v_a_2845_);
v___x_2847_ = v___x_2843_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v_a_2845_);
v___x_2847_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
return v___x_2847_;
}
}
else
{
lean_object* v_a_2849_; lean_object* v___x_2851_; uint8_t v_isShared_2852_; uint8_t v_isSharedCheck_3036_; 
v_a_2849_ = lean_ctor_get(v_a_2841_, 0);
v_isSharedCheck_3036_ = !lean_is_exclusive(v_a_2841_);
if (v_isSharedCheck_3036_ == 0)
{
v___x_2851_ = v_a_2841_;
v_isShared_2852_ = v_isSharedCheck_3036_;
goto v_resetjp_2850_;
}
else
{
lean_inc(v_a_2849_);
lean_dec(v_a_2841_);
v___x_2851_ = lean_box(0);
v_isShared_2852_ = v_isSharedCheck_3036_;
goto v_resetjp_2850_;
}
v_resetjp_2850_:
{
lean_object* v___x_2853_; lean_object* v_mainModuleName_2854_; lean_object* v_package_x3f_2855_; uint8_t v_isModule_2856_; lean_object* v_imports_2857_; lean_object* v_opts_2858_; uint32_t v_trustLevel_2859_; lean_object* v_importArts_2860_; lean_object* v_plugins_2861_; double v___x_2862_; double v___x_2863_; double v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; uint8_t v___x_2867_; lean_object* v___x_2869_; 
v___x_2853_ = lean_io_mono_nanos_now();
v_mainModuleName_2854_ = lean_ctor_get(v_a_2849_, 0);
lean_inc(v_mainModuleName_2854_);
v_package_x3f_2855_ = lean_ctor_get(v_a_2849_, 1);
lean_inc(v_package_x3f_2855_);
v_isModule_2856_ = lean_ctor_get_uint8(v_a_2849_, sizeof(void*)*6 + 4);
v_imports_2857_ = lean_ctor_get(v_a_2849_, 2);
lean_inc_ref(v_imports_2857_);
v_opts_2858_ = lean_ctor_get(v_a_2849_, 3);
lean_inc_ref(v_opts_2858_);
v_trustLevel_2859_ = lean_ctor_get_uint32(v_a_2849_, sizeof(void*)*6);
v_importArts_2860_ = lean_ctor_get(v_a_2849_, 4);
lean_inc(v_importArts_2860_);
v_plugins_2861_ = lean_ctor_get(v_a_2849_, 5);
lean_inc_ref(v_plugins_2861_);
lean_dec(v_a_2849_);
v___x_2862_ = lean_float_of_nat(v___x_2853_);
lean_dec(v___x_2853_);
v___x_2863_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2864_ = lean_float_div(v___x_2862_, v___x_2863_);
v___x_2865_ = l_Lean_Elab_HeaderSyntax_startPos(v_stx_2827_);
v___x_2866_ = l_Lean_MessageLog_empty;
v___x_2867_ = 1;
lean_inc(v_stx_2827_);
if (v_isShared_2852_ == 0)
{
lean_ctor_set(v___x_2851_, 0, v_stx_2827_);
v___x_2869_ = v___x_2851_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v_stx_2827_);
v___x_2869_ = v_reuseFailAlloc_3035_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; 
v___x_2870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2870_, 0, v_origStx_2828_);
lean_inc_ref(v___x_2869_);
lean_inc_ref(v_opts_2858_);
v___x_2871_ = l_Lean_Elab_processHeaderCore(v___x_2865_, v_imports_2857_, v_isModule_2856_, v_opts_2858_, v___x_2866_, v_toProcessingContext_2829_, v_trustLevel_2859_, v_plugins_2861_, v___x_2867_, v_mainModuleName_2854_, v_package_x3f_2855_, v_importArts_2860_, v___x_2869_, v___x_2870_);
if (lean_ptr_tag(v___x_2871_) == 0)
{
lean_object* v_a_2872_; lean_object* v___x_2874_; uint8_t v_isShared_2875_; uint8_t v_isSharedCheck_3026_; 
v_a_2872_ = lean_ctor_get(v___x_2871_, 0);
v_isSharedCheck_3026_ = !lean_is_exclusive(v___x_2871_);
if (v_isSharedCheck_3026_ == 0)
{
v___x_2874_ = v___x_2871_;
v_isShared_2875_ = v_isSharedCheck_3026_;
goto v_resetjp_2873_;
}
else
{
lean_inc(v_a_2872_);
lean_dec(v___x_2871_);
v___x_2874_ = lean_box(0);
v_isShared_2875_ = v_isSharedCheck_3026_;
goto v_resetjp_2873_;
}
v_resetjp_2873_:
{
lean_object* v_fst_2876_; lean_object* v_snd_2877_; lean_object* v___x_2879_; uint8_t v_isShared_2880_; uint8_t v_isSharedCheck_3025_; 
v_fst_2876_ = lean_ctor_get(v_a_2872_, 0);
v_snd_2877_ = lean_ctor_get(v_a_2872_, 1);
v_isSharedCheck_3025_ = !lean_is_exclusive(v_a_2872_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_2879_ = v_a_2872_;
v_isShared_2880_ = v_isSharedCheck_3025_;
goto v_resetjp_2878_;
}
else
{
lean_inc(v_snd_2877_);
lean_inc(v_fst_2876_);
lean_dec(v_a_2872_);
v___x_2879_ = lean_box(0);
v_isShared_2880_ = v_isSharedCheck_3025_;
goto v_resetjp_2878_;
}
v_resetjp_2878_:
{
lean_object* v___x_2881_; double v___x_2882_; double v___x_2883_; lean_object* v___x_2884_; uint8_t v___x_2885_; lean_object* v___y_2887_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v_traceState_2901_; 
v___x_2881_ = lean_io_mono_nanos_now();
v___x_2882_ = lean_float_of_nat(v___x_2881_);
lean_dec(v___x_2881_);
v___x_2883_ = lean_float_div(v___x_2882_, v___x_2863_);
lean_inc(v_snd_2877_);
v___x_2884_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_2877_);
v___x_2885_ = l_Lean_MessageLog_hasErrors(v_snd_2877_);
if (v___x_2885_ == 0)
{
lean_object* v___x_2994_; lean_object* v___x_2995_; 
lean_del_object(v___x_2843_);
lean_dec_ref(v___x_2836_);
v___x_2994_ = l_Lean_trace_profiler_output;
v___x_2995_ = l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(v_opts_2858_, v___x_2994_);
if (!lean_is_scalar(v___x_2995_))
{
lean_dec_ref_known(v___x_2995_, 1);
goto v___jp_2978_;
}
else
{
lean_object* v___x_2996_; uint8_t v___x_2997_; 
v___x_2996_ = l_Lean_trace_profiler_serve;
v___x_2997_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2858_, v___x_2996_);
if (v___x_2997_ == 0)
{
lean_object* v___x_2998_; 
v___x_2998_ = l_Lean_instInhabitedTraceState_default;
v_traceState_2901_ = v___x_2998_;
goto v___jp_2900_;
}
else
{
goto v___jp_2978_;
}
}
}
else
{
lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; uint64_t v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; size_t v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3023_; 
lean_del_object(v___x_2879_);
lean_dec(v_snd_2877_);
lean_dec(v_fst_2876_);
lean_del_object(v___x_2874_);
lean_dec_ref(v___x_2869_);
lean_dec_ref(v_opts_2858_);
lean_dec(v___x_2834_);
lean_dec_ref(v_parserState_2831_);
lean_dec_ref(v_fileMap_2830_);
lean_dec(v_stx_2827_);
v___x_2999_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_3000_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3001_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_2833_, 2);
v___x_3002_ = l_Lean_Name_num___override(v___x_3001_, v___x_2833_);
v___x_3003_ = l_Lean_Name_str___override(v___x_3002_, v___x_2999_);
v___x_3004_ = l_Lean_Name_str___override(v___x_3003_, v___x_3000_);
v___x_3005_ = l_Lean_Name_str___override(v___x_3004_, v___x_2999_);
v___x_3006_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3007_ = l_Lean_Name_str___override(v___x_3005_, v___x_3006_);
v___x_3008_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0));
v___x_3009_ = l_Lean_Name_str___override(v___x_3007_, v___x_3008_);
v___x_3010_ = l_Lean_Name_toString(v___x_3009_, v___x_2867_);
v___x_3011_ = lean_box(0);
v___x_3012_ = 0ULL;
v___x_3013_ = lean_unsigned_to_nat(32u);
v___x_3014_ = lean_mk_empty_array_with_capacity(v___x_3013_);
v___x_3015_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3016_ = ((size_t)5ULL);
v___x_3017_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3017_, 0, v___x_3015_);
lean_ctor_set(v___x_3017_, 1, v___x_3014_);
lean_ctor_set(v___x_3017_, 2, v___x_2833_);
lean_ctor_set(v___x_3017_, 3, v___x_2833_);
lean_ctor_set_usize(v___x_3017_, 4, v___x_3016_);
v___x_3018_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3018_, 0, v___x_3017_);
lean_ctor_set_uint64(v___x_3018_, sizeof(void*)*1, v___x_3012_);
v___x_3019_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3019_, 0, v___x_3010_);
lean_ctor_set(v___x_3019_, 1, v___x_2884_);
lean_ctor_set(v___x_3019_, 2, v___x_3011_);
lean_ctor_set(v___x_3019_, 3, v___x_3018_);
lean_ctor_set_uint8(v___x_3019_, sizeof(void*)*4, v___x_2885_);
v___x_3020_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2836_);
v___x_3021_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3021_, 0, v___x_3019_);
lean_ctor_set(v___x_3021_, 1, v___x_3020_);
lean_ctor_set(v___x_3021_, 2, v___x_3011_);
if (v_isShared_2844_ == 0)
{
lean_ctor_set(v___x_2843_, 0, v___x_3021_);
v___x_3023_ = v___x_2843_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v___x_3021_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
return v___x_3023_;
}
}
v___jp_2886_:
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2898_; 
v___x_2893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2893_, 0, v___y_2892_);
v___x_2894_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2894_, 0, v___y_2887_);
lean_ctor_set(v___x_2894_, 1, v___x_2884_);
lean_ctor_set(v___x_2894_, 2, v___x_2893_);
lean_ctor_set(v___x_2894_, 3, v___y_2891_);
lean_ctor_set_uint8(v___x_2894_, sizeof(void*)*4, v___x_2885_);
v___x_2895_ = l_Lean_Language_SnapshotTask_finished___redArg(v___y_2889_, v___x_2894_);
v___x_2896_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2896_, 0, v___y_2888_);
lean_ctor_set(v___x_2896_, 1, v___x_2895_);
lean_ctor_set(v___x_2896_, 2, v___y_2890_);
if (v_isShared_2875_ == 0)
{
lean_ctor_set(v___x_2874_, 0, v___x_2896_);
v___x_2898_ = v___x_2874_;
goto v_reusejp_2897_;
}
else
{
lean_object* v_reuseFailAlloc_2899_; 
v_reuseFailAlloc_2899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2899_, 0, v___x_2896_);
v___x_2898_ = v_reuseFailAlloc_2899_;
goto v_reusejp_2897_;
}
v_reusejp_2897_:
{
return v___x_2898_;
}
}
v___jp_2900_:
{
lean_object* v___x_2902_; 
v___x_2902_ = l_Lean_Language_Lean_reparseOptions(v_opts_2858_);
if (lean_ptr_tag(v___x_2902_) == 0)
{
lean_object* v_a_2903_; lean_object* v___x_2904_; lean_object* v_env_2905_; lean_object* v_messages_2906_; lean_object* v_scopes_2907_; lean_object* v_usedQuotCtxts_2908_; lean_object* v_nextMacroScope_2909_; lean_object* v_maxRecDepth_2910_; lean_object* v_ngen_2911_; lean_object* v_auxDeclNGen_2912_; lean_object* v_snapshotTasks_2913_; lean_object* v_prevLinterStates_2914_; lean_object* v_codeQualityEntryTasks_2915_; lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_2967_; 
v_a_2903_ = lean_ctor_get(v___x_2902_, 0);
lean_inc(v_a_2903_);
lean_dec_ref_known(v___x_2902_, 1);
lean_inc(v_fst_2876_);
v___x_2904_ = l_Lean_Elab_Command_mkState(v_fst_2876_, v_snd_2877_, v_a_2903_);
v_env_2905_ = lean_ctor_get(v___x_2904_, 0);
v_messages_2906_ = lean_ctor_get(v___x_2904_, 1);
v_scopes_2907_ = lean_ctor_get(v___x_2904_, 2);
v_usedQuotCtxts_2908_ = lean_ctor_get(v___x_2904_, 3);
v_nextMacroScope_2909_ = lean_ctor_get(v___x_2904_, 4);
v_maxRecDepth_2910_ = lean_ctor_get(v___x_2904_, 5);
v_ngen_2911_ = lean_ctor_get(v___x_2904_, 6);
v_auxDeclNGen_2912_ = lean_ctor_get(v___x_2904_, 7);
v_snapshotTasks_2913_ = lean_ctor_get(v___x_2904_, 10);
v_prevLinterStates_2914_ = lean_ctor_get(v___x_2904_, 11);
v_codeQualityEntryTasks_2915_ = lean_ctor_get(v___x_2904_, 12);
v_isSharedCheck_2967_ = !lean_is_exclusive(v___x_2904_);
if (v_isSharedCheck_2967_ == 0)
{
lean_object* v_unused_2968_; lean_object* v_unused_2969_; 
v_unused_2968_ = lean_ctor_get(v___x_2904_, 9);
lean_dec(v_unused_2968_);
v_unused_2969_ = lean_ctor_get(v___x_2904_, 8);
lean_dec(v_unused_2969_);
v___x_2917_ = v___x_2904_;
v_isShared_2918_ = v_isSharedCheck_2967_;
goto v_resetjp_2916_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2915_);
lean_inc(v_prevLinterStates_2914_);
lean_inc(v_snapshotTasks_2913_);
lean_inc(v_auxDeclNGen_2912_);
lean_inc(v_ngen_2911_);
lean_inc(v_maxRecDepth_2910_);
lean_inc(v_nextMacroScope_2909_);
lean_inc(v_usedQuotCtxts_2908_);
lean_inc(v_scopes_2907_);
lean_inc(v_messages_2906_);
lean_inc(v_env_2905_);
lean_dec(v___x_2904_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_2967_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2927_; 
v___x_2919_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2920_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(v_fst_2876_, v_fileMap_2830_, v_stx_2827_);
v___x_2921_ = lean_unsigned_to_nat(1u);
v___x_2922_ = lean_mk_empty_array_with_capacity(v___x_2921_);
v___x_2923_ = lean_array_push(v___x_2922_, v___x_2920_);
v___x_2924_ = l_Lean_Array_toPArray_x27___redArg(v___x_2923_);
lean_dec_ref(v___x_2923_);
lean_inc_ref(v___x_2924_);
v___x_2925_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2925_, 0, v___x_2919_);
lean_ctor_set(v___x_2925_, 1, v___x_2919_);
lean_ctor_set(v___x_2925_, 2, v___x_2924_);
lean_ctor_set_uint8(v___x_2925_, sizeof(void*)*3, v___x_2867_);
if (v_isShared_2918_ == 0)
{
lean_ctor_set(v___x_2917_, 9, v_traceState_2901_);
lean_ctor_set(v___x_2917_, 8, v___x_2925_);
v___x_2927_ = v___x_2917_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2966_; 
v_reuseFailAlloc_2966_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2966_, 0, v_env_2905_);
lean_ctor_set(v_reuseFailAlloc_2966_, 1, v_messages_2906_);
lean_ctor_set(v_reuseFailAlloc_2966_, 2, v_scopes_2907_);
lean_ctor_set(v_reuseFailAlloc_2966_, 3, v_usedQuotCtxts_2908_);
lean_ctor_set(v_reuseFailAlloc_2966_, 4, v_nextMacroScope_2909_);
lean_ctor_set(v_reuseFailAlloc_2966_, 5, v_maxRecDepth_2910_);
lean_ctor_set(v_reuseFailAlloc_2966_, 6, v_ngen_2911_);
lean_ctor_set(v_reuseFailAlloc_2966_, 7, v_auxDeclNGen_2912_);
lean_ctor_set(v_reuseFailAlloc_2966_, 8, v___x_2925_);
lean_ctor_set(v_reuseFailAlloc_2966_, 9, v_traceState_2901_);
lean_ctor_set(v_reuseFailAlloc_2966_, 10, v_snapshotTasks_2913_);
lean_ctor_set(v_reuseFailAlloc_2966_, 11, v_prevLinterStates_2914_);
lean_ctor_set(v_reuseFailAlloc_2966_, 12, v_codeQualityEntryTasks_2915_);
v___x_2927_ = v_reuseFailAlloc_2966_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; size_t v___x_2940_; lean_object* v___x_2941_; lean_object* v_size_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; uint64_t v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2959_; 
v___x_2928_ = lean_io_promise_new();
v___x_2929_ = l_IO_CancelToken_new();
v___x_2930_ = lean_box(0);
v___x_2931_ = lean_box(0);
lean_inc_ref(v___x_2929_);
lean_inc(v___x_2928_);
lean_inc_ref(v___x_2927_);
v___x_2932_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2930_, v_parserState_2831_, v___x_2927_, v___x_2928_, v___x_2867_, v___x_2929_, v___x_2931_, v_a_2832_);
v___x_2933_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2934_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2935_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_2833_, 3);
v___x_2936_ = l_Lean_Name_num___override(v___x_2935_, v___x_2833_);
v___x_2937_ = lean_unsigned_to_nat(32u);
v___x_2938_ = lean_mk_empty_array_with_capacity(v___x_2937_);
v___x_2939_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_2940_ = ((size_t)5ULL);
v___x_2941_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2941_, 0, v___x_2939_);
lean_ctor_set(v___x_2941_, 1, v___x_2938_);
lean_ctor_set(v___x_2941_, 2, v___x_2833_);
lean_ctor_set(v___x_2941_, 3, v___x_2833_);
lean_ctor_set_usize(v___x_2941_, 4, v___x_2940_);
v_size_2942_ = lean_ctor_get(v___x_2924_, 2);
v___x_2943_ = l_Lean_Name_str___override(v___x_2936_, v___x_2933_);
v___x_2944_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2834_);
v___x_2945_ = l_Lean_Name_str___override(v___x_2943_, v___x_2934_);
v___x_2946_ = l_Lean_Name_str___override(v___x_2945_, v___x_2933_);
v___x_2947_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2948_ = l_Lean_Name_str___override(v___x_2946_, v___x_2947_);
v___x_2949_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0));
v___x_2950_ = l_Lean_Name_str___override(v___x_2948_, v___x_2949_);
v___x_2951_ = l_Lean_Name_toString(v___x_2950_, v___x_2867_);
v___x_2952_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2953_ = 0ULL;
v___x_2954_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2954_, 0, v___x_2941_);
lean_ctor_set_uint64(v___x_2954_, sizeof(void*)*1, v___x_2953_);
v___x_2955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2929_);
v___x_2956_ = l_IO_Promise_result_x21___redArg(v___x_2928_);
lean_dec(v___x_2928_);
v___x_2957_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2834_);
lean_ctor_set(v___x_2957_, 1, v___x_2944_);
lean_ctor_set(v___x_2957_, 2, v___x_2955_);
lean_ctor_set(v___x_2957_, 3, v___x_2956_);
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 1, v___x_2957_);
lean_ctor_set(v___x_2879_, 0, v___x_2927_);
v___x_2959_ = v___x_2879_;
goto v_reusejp_2958_;
}
else
{
lean_object* v_reuseFailAlloc_2965_; 
v_reuseFailAlloc_2965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2965_, 0, v___x_2927_);
lean_ctor_set(v_reuseFailAlloc_2965_, 1, v___x_2957_);
v___x_2959_ = v_reuseFailAlloc_2965_;
goto v_reusejp_2958_;
}
v_reusejp_2958_:
{
lean_object* v___x_2960_; lean_object* v___x_2961_; uint8_t v___x_2962_; 
v___x_2960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2959_);
lean_inc_ref(v___x_2954_);
lean_inc_ref(v___x_2951_);
v___x_2961_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2961_, 0, v___x_2951_);
lean_ctor_set(v___x_2961_, 1, v___x_2952_);
lean_ctor_set(v___x_2961_, 2, v___x_2930_);
lean_ctor_set(v___x_2961_, 3, v___x_2954_);
lean_ctor_set_uint8(v___x_2961_, sizeof(void*)*4, v___x_2885_);
v___x_2962_ = lean_nat_dec_lt(v___x_2833_, v_size_2942_);
if (v___x_2962_ == 0)
{
lean_object* v___x_2963_; 
lean_dec_ref(v___x_2924_);
lean_dec(v___x_2833_);
v___x_2963_ = l_outOfBounds___redArg(v___x_2835_);
v___y_2887_ = v___x_2951_;
v___y_2888_ = v___x_2961_;
v___y_2889_ = v___x_2869_;
v___y_2890_ = v___x_2960_;
v___y_2891_ = v___x_2954_;
v___y_2892_ = v___x_2963_;
goto v___jp_2886_;
}
else
{
lean_object* v___x_2964_; 
v___x_2964_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2835_, v___x_2924_, v___x_2833_);
lean_dec(v___x_2833_);
lean_dec_ref(v___x_2924_);
v___y_2887_ = v___x_2951_;
v___y_2888_ = v___x_2961_;
v___y_2889_ = v___x_2869_;
v___y_2890_ = v___x_2960_;
v___y_2891_ = v___x_2954_;
v___y_2892_ = v___x_2964_;
goto v___jp_2886_;
}
}
}
}
}
else
{
lean_object* v_a_2970_; lean_object* v___x_2972_; uint8_t v_isShared_2973_; uint8_t v_isSharedCheck_2977_; 
lean_dec_ref(v_traceState_2901_);
lean_dec_ref(v___x_2884_);
lean_del_object(v___x_2879_);
lean_dec(v_snd_2877_);
lean_dec(v_fst_2876_);
lean_del_object(v___x_2874_);
lean_dec_ref(v___x_2869_);
lean_dec(v___x_2834_);
lean_dec(v___x_2833_);
lean_dec_ref(v_parserState_2831_);
lean_dec_ref(v_fileMap_2830_);
lean_dec(v_stx_2827_);
v_a_2970_ = lean_ctor_get(v___x_2902_, 0);
v_isSharedCheck_2977_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2977_ == 0)
{
v___x_2972_ = v___x_2902_;
v_isShared_2973_ = v_isSharedCheck_2977_;
goto v_resetjp_2971_;
}
else
{
lean_inc(v_a_2970_);
lean_dec(v___x_2902_);
v___x_2972_ = lean_box(0);
v_isShared_2973_ = v_isSharedCheck_2977_;
goto v_resetjp_2971_;
}
v_resetjp_2971_:
{
lean_object* v___x_2975_; 
if (v_isShared_2973_ == 0)
{
v___x_2975_ = v___x_2972_;
goto v_reusejp_2974_;
}
else
{
lean_object* v_reuseFailAlloc_2976_; 
v_reuseFailAlloc_2976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2976_, 0, v_a_2970_);
v___x_2975_ = v_reuseFailAlloc_2976_;
goto v_reusejp_2974_;
}
v_reusejp_2974_:
{
return v___x_2975_;
}
}
}
}
v___jp_2978_:
{
uint64_t v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; 
v___x_2979_ = 0ULL;
v___x_2980_ = lean_box(0);
v___x_2981_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2));
v___x_2982_ = lean_box(0);
v___x_2983_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2984_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2984_, 0, v___x_2981_);
lean_ctor_set(v___x_2984_, 1, v___x_2982_);
lean_ctor_set(v___x_2984_, 2, v___x_2983_);
lean_ctor_set_float(v___x_2984_, sizeof(void*)*3, v___x_2864_);
lean_ctor_set_float(v___x_2984_, sizeof(void*)*3 + 8, v___x_2883_);
lean_ctor_set_uint8(v___x_2984_, sizeof(void*)*3 + 16, v___x_2867_);
v___x_2985_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5);
v___x_2986_ = lean_mk_empty_array_with_capacity(v___x_2833_);
v___x_2987_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_2987_, 0, v___x_2984_);
lean_ctor_set(v___x_2987_, 1, v___x_2985_);
lean_ctor_set(v___x_2987_, 2, v___x_2986_);
v___x_2988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2988_, 0, v___x_2980_);
lean_ctor_set(v___x_2988_, 1, v___x_2987_);
v___x_2989_ = lean_unsigned_to_nat(1u);
v___x_2990_ = lean_mk_empty_array_with_capacity(v___x_2989_);
v___x_2991_ = lean_array_push(v___x_2990_, v___x_2988_);
v___x_2992_ = l_Lean_Array_toPArray_x27___redArg(v___x_2991_);
lean_dec_ref(v___x_2991_);
v___x_2993_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2993_, 0, v___x_2992_);
lean_ctor_set_uint64(v___x_2993_, sizeof(void*)*1, v___x_2979_);
v_traceState_2901_ = v___x_2993_;
goto v___jp_2900_;
}
}
}
}
else
{
lean_object* v_a_3027_; lean_object* v___x_3029_; uint8_t v_isShared_3030_; uint8_t v_isSharedCheck_3034_; 
lean_dec_ref(v___x_2869_);
lean_dec_ref(v_opts_2858_);
lean_del_object(v___x_2843_);
lean_dec_ref(v___x_2836_);
lean_dec(v___x_2834_);
lean_dec(v___x_2833_);
lean_dec_ref(v_parserState_2831_);
lean_dec_ref(v_fileMap_2830_);
lean_dec(v_stx_2827_);
v_a_3027_ = lean_ctor_get(v___x_2871_, 0);
v_isSharedCheck_3034_ = !lean_is_exclusive(v___x_2871_);
if (v_isSharedCheck_3034_ == 0)
{
v___x_3029_ = v___x_2871_;
v_isShared_3030_ = v_isSharedCheck_3034_;
goto v_resetjp_3028_;
}
else
{
lean_inc(v_a_3027_);
lean_dec(v___x_2871_);
v___x_3029_ = lean_box(0);
v_isShared_3030_ = v_isSharedCheck_3034_;
goto v_resetjp_3028_;
}
v_resetjp_3028_:
{
lean_object* v___x_3032_; 
if (v_isShared_3030_ == 0)
{
v___x_3032_ = v___x_3029_;
goto v_reusejp_3031_;
}
else
{
lean_object* v_reuseFailAlloc_3033_; 
v_reuseFailAlloc_3033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3033_, 0, v_a_3027_);
v___x_3032_ = v_reuseFailAlloc_3033_;
goto v_reusejp_3031_;
}
v_reusejp_3031_:
{
return v___x_3032_;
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
lean_object* v_a_3038_; lean_object* v___x_3040_; uint8_t v_isShared_3041_; uint8_t v_isSharedCheck_3045_; 
lean_dec_ref(v___x_2836_);
lean_dec(v___x_2834_);
lean_dec(v___x_2833_);
lean_dec_ref(v_parserState_2831_);
lean_dec_ref(v_fileMap_2830_);
lean_dec_ref(v_toProcessingContext_2829_);
lean_dec(v_origStx_2828_);
lean_dec(v_stx_2827_);
v_a_3038_ = lean_ctor_get(v___x_2840_, 0);
v_isSharedCheck_3045_ = !lean_is_exclusive(v___x_2840_);
if (v_isSharedCheck_3045_ == 0)
{
v___x_3040_ = v___x_2840_;
v_isShared_3041_ = v_isSharedCheck_3045_;
goto v_resetjp_3039_;
}
else
{
lean_inc(v_a_3038_);
lean_dec(v___x_2840_);
v___x_3040_ = lean_box(0);
v_isShared_3041_ = v_isSharedCheck_3045_;
goto v_resetjp_3039_;
}
v_resetjp_3039_:
{
lean_object* v___x_3043_; 
if (v_isShared_3041_ == 0)
{
v___x_3043_ = v___x_3040_;
goto v_reusejp_3042_;
}
else
{
lean_object* v_reuseFailAlloc_3044_; 
v_reuseFailAlloc_3044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3044_, 0, v_a_3038_);
v___x_3043_ = v_reuseFailAlloc_3044_;
goto v_reusejp_3042_;
}
v_reusejp_3042_:
{
return v___x_3043_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___boxed(lean_object* v_setupImports_3046_, lean_object* v_stx_3047_, lean_object* v_origStx_3048_, lean_object* v_toProcessingContext_3049_, lean_object* v_fileMap_3050_, lean_object* v_parserState_3051_, lean_object* v_a_3052_, lean_object* v___x_3053_, lean_object* v___x_3054_, lean_object* v___x_3055_, lean_object* v___x_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_){
_start:
{
lean_object* v_res_3059_; 
v_res_3059_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(v_setupImports_3046_, v_stx_3047_, v_origStx_3048_, v_toProcessingContext_3049_, v_fileMap_3050_, v_parserState_3051_, v_a_3052_, v___x_3053_, v___x_3054_, v___x_3055_, v___x_3056_, v___y_3057_);
lean_dec_ref(v___y_3057_);
lean_dec_ref(v___x_3055_);
lean_dec_ref(v_a_3052_);
return v_res_3059_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0(void){
_start:
{
lean_object* v___x_3060_; lean_object* v___f_3061_; 
v___x_3060_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___f_3061_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__0), 2, 1);
lean_closure_set(v___f_3061_, 0, v___x_3060_);
return v___f_3061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(lean_object* v_setupImports_3062_, lean_object* v_stx_3063_, lean_object* v_origStx_3064_, lean_object* v_parserState_3065_, lean_object* v_a_3066_){
_start:
{
lean_object* v_toProcessingContext_3068_; lean_object* v_fileMap_3069_; lean_object* v_endPos_3070_; lean_object* v___x_3071_; lean_object* v___f_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___f_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; 
v_toProcessingContext_3068_ = lean_ctor_get(v_a_3066_, 0);
v_fileMap_3069_ = lean_ctor_get(v_toProcessingContext_3068_, 2);
v_endPos_3070_ = lean_ctor_get(v_toProcessingContext_3068_, 3);
v___x_3071_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___f_3072_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0);
v___x_3073_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_3074_ = lean_box(0);
v___x_3075_ = lean_unsigned_to_nat(0u);
lean_inc_ref_n(v_a_3066_, 2);
lean_inc_ref(v_fileMap_3069_);
lean_inc_ref(v_toProcessingContext_3068_);
v___f_3076_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___boxed), 13, 11);
lean_closure_set(v___f_3076_, 0, v_setupImports_3062_);
lean_closure_set(v___f_3076_, 1, v_stx_3063_);
lean_closure_set(v___f_3076_, 2, v_origStx_3064_);
lean_closure_set(v___f_3076_, 3, v_toProcessingContext_3068_);
lean_closure_set(v___f_3076_, 4, v_fileMap_3069_);
lean_closure_set(v___f_3076_, 5, v_parserState_3065_);
lean_closure_set(v___f_3076_, 6, v_a_3066_);
lean_closure_set(v___f_3076_, 7, v___x_3075_);
lean_closure_set(v___f_3076_, 8, v___x_3074_);
lean_closure_set(v___f_3076_, 9, v___x_3073_);
lean_closure_set(v___f_3076_, 10, v___x_3071_);
lean_inc(v_endPos_3070_);
v___x_3077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3077_, 0, v___x_3075_);
lean_ctor_set(v___x_3077_, 1, v_endPos_3070_);
v___x_3078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3078_, 0, v___x_3077_);
v___x_3079_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___boxed), 5, 4);
lean_closure_set(v___x_3079_, 0, lean_box(0));
lean_closure_set(v___x_3079_, 1, v___f_3072_);
lean_closure_set(v___x_3079_, 2, v___f_3076_);
lean_closure_set(v___x_3079_, 3, v_a_3066_);
v___x_3080_ = l_Lean_Language_SnapshotTask_ofIO___redArg(v___x_3074_, v___x_3074_, v___x_3078_, v___x_3079_);
return v___x_3080_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___boxed(lean_object* v_setupImports_3081_, lean_object* v_stx_3082_, lean_object* v_origStx_3083_, lean_object* v_parserState_3084_, lean_object* v_a_3085_, lean_object* v_a_3086_){
_start:
{
lean_object* v_res_3087_; 
v_res_3087_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(v_setupImports_3081_, v_stx_3082_, v_origStx_3083_, v_parserState_3084_, v_a_3085_);
lean_dec_ref(v_a_3085_);
return v_res_3087_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3088_; lean_object* v___x_3089_; 
v___x_3088_ = lean_box(0);
v___x_3089_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_3088_);
return v___x_3089_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3(void){
_start:
{
uint8_t v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; 
v___x_3094_ = 1;
v___x_3095_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__2));
v___x_3096_ = l_Lean_Name_toString(v___x_3095_, v___x_3094_);
return v___x_3096_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4(void){
_start:
{
uint8_t v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; 
v___x_3097_ = 0;
v___x_3098_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3099_ = lean_box(0);
v___x_3100_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3101_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3102_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3102_, 0, v___x_3101_);
lean_ctor_set(v___x_3102_, 1, v___x_3100_);
lean_ctor_set(v___x_3102_, 2, v___x_3099_);
lean_ctor_set(v___x_3102_, 3, v___x_3098_);
lean_ctor_set_uint8(v___x_3102_, sizeof(void*)*4, v___x_3097_);
return v___x_3102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0(lean_object* v_cmdState_3103_, lean_object* v_newStx_3104_, lean_object* v_fileMap_3105_, lean_object* v_newParserState_3106_, lean_object* v_a_3107_, lean_object* v_toSnapshot_3108_, lean_object* v_oldCmd_3109_){
_start:
{
lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v_infoState_3113_; lean_object* v_env_3114_; lean_object* v_messages_3115_; lean_object* v_scopes_3116_; lean_object* v_usedQuotCtxts_3117_; lean_object* v_nextMacroScope_3118_; lean_object* v_maxRecDepth_3119_; lean_object* v_ngen_3120_; lean_object* v_auxDeclNGen_3121_; lean_object* v_traceState_3122_; lean_object* v_snapshotTasks_3123_; lean_object* v_prevLinterStates_3124_; lean_object* v_codeQualityEntryTasks_3125_; lean_object* v___x_3127_; uint8_t v_isShared_3128_; uint8_t v_isSharedCheck_3180_; 
v___x_3111_ = lean_io_promise_new();
v___x_3112_ = l_IO_CancelToken_new();
v_infoState_3113_ = lean_ctor_get(v_cmdState_3103_, 8);
v_env_3114_ = lean_ctor_get(v_cmdState_3103_, 0);
v_messages_3115_ = lean_ctor_get(v_cmdState_3103_, 1);
v_scopes_3116_ = lean_ctor_get(v_cmdState_3103_, 2);
v_usedQuotCtxts_3117_ = lean_ctor_get(v_cmdState_3103_, 3);
v_nextMacroScope_3118_ = lean_ctor_get(v_cmdState_3103_, 4);
v_maxRecDepth_3119_ = lean_ctor_get(v_cmdState_3103_, 5);
v_ngen_3120_ = lean_ctor_get(v_cmdState_3103_, 6);
v_auxDeclNGen_3121_ = lean_ctor_get(v_cmdState_3103_, 7);
v_traceState_3122_ = lean_ctor_get(v_cmdState_3103_, 9);
v_snapshotTasks_3123_ = lean_ctor_get(v_cmdState_3103_, 10);
v_prevLinterStates_3124_ = lean_ctor_get(v_cmdState_3103_, 11);
v_codeQualityEntryTasks_3125_ = lean_ctor_get(v_cmdState_3103_, 12);
v_isSharedCheck_3180_ = !lean_is_exclusive(v_cmdState_3103_);
if (v_isSharedCheck_3180_ == 0)
{
v___x_3127_ = v_cmdState_3103_;
v_isShared_3128_ = v_isSharedCheck_3180_;
goto v_resetjp_3126_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3125_);
lean_inc(v_prevLinterStates_3124_);
lean_inc(v_snapshotTasks_3123_);
lean_inc(v_traceState_3122_);
lean_inc(v_infoState_3113_);
lean_inc(v_auxDeclNGen_3121_);
lean_inc(v_ngen_3120_);
lean_inc(v_maxRecDepth_3119_);
lean_inc(v_nextMacroScope_3118_);
lean_inc(v_usedQuotCtxts_3117_);
lean_inc(v_scopes_3116_);
lean_inc(v_messages_3115_);
lean_inc(v_env_3114_);
lean_dec(v_cmdState_3103_);
v___x_3127_ = lean_box(0);
v_isShared_3128_ = v_isSharedCheck_3180_;
goto v_resetjp_3126_;
}
v_resetjp_3126_:
{
uint8_t v_enabled_3129_; lean_object* v_assignment_3130_; lean_object* v_lazyAssignment_3131_; lean_object* v___x_3133_; uint8_t v_isShared_3134_; uint8_t v_isSharedCheck_3178_; 
v_enabled_3129_ = lean_ctor_get_uint8(v_infoState_3113_, sizeof(void*)*3);
v_assignment_3130_ = lean_ctor_get(v_infoState_3113_, 0);
v_lazyAssignment_3131_ = lean_ctor_get(v_infoState_3113_, 1);
v_isSharedCheck_3178_ = !lean_is_exclusive(v_infoState_3113_);
if (v_isSharedCheck_3178_ == 0)
{
lean_object* v_unused_3179_; 
v_unused_3179_ = lean_ctor_get(v_infoState_3113_, 2);
lean_dec(v_unused_3179_);
v___x_3133_ = v_infoState_3113_;
v_isShared_3134_ = v_isSharedCheck_3178_;
goto v_resetjp_3132_;
}
else
{
lean_inc(v_lazyAssignment_3131_);
lean_inc(v_assignment_3130_);
lean_dec(v_infoState_3113_);
v___x_3133_ = lean_box(0);
v_isShared_3134_ = v_isSharedCheck_3178_;
goto v_resetjp_3132_;
}
v_resetjp_3132_:
{
lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3142_; 
lean_inc(v_newStx_3104_);
v___x_3135_ = l_Lean_Syntax_unsetTrailing(v_newStx_3104_);
lean_inc_ref(v_env_3114_);
v___x_3136_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(v_env_3114_, v_fileMap_3105_, v___x_3135_);
v___x_3137_ = lean_unsigned_to_nat(1u);
v___x_3138_ = lean_mk_empty_array_with_capacity(v___x_3137_);
lean_inc_ref(v___x_3136_);
v___x_3139_ = lean_array_push(v___x_3138_, v___x_3136_);
v___x_3140_ = l_Lean_Array_toPArray_x27___redArg(v___x_3139_);
lean_dec_ref(v___x_3139_);
if (v_isShared_3134_ == 0)
{
lean_ctor_set(v___x_3133_, 2, v___x_3140_);
v___x_3142_ = v___x_3133_;
goto v_reusejp_3141_;
}
else
{
lean_object* v_reuseFailAlloc_3177_; 
v_reuseFailAlloc_3177_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3177_, 0, v_assignment_3130_);
lean_ctor_set(v_reuseFailAlloc_3177_, 1, v_lazyAssignment_3131_);
lean_ctor_set(v_reuseFailAlloc_3177_, 2, v___x_3140_);
lean_ctor_set_uint8(v_reuseFailAlloc_3177_, sizeof(void*)*3, v_enabled_3129_);
v___x_3142_ = v_reuseFailAlloc_3177_;
goto v_reusejp_3141_;
}
v_reusejp_3141_:
{
lean_object* v___x_3144_; 
if (v_isShared_3128_ == 0)
{
lean_ctor_set(v___x_3127_, 8, v___x_3142_);
v___x_3144_ = v___x_3127_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3176_; 
v_reuseFailAlloc_3176_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3176_, 0, v_env_3114_);
lean_ctor_set(v_reuseFailAlloc_3176_, 1, v_messages_3115_);
lean_ctor_set(v_reuseFailAlloc_3176_, 2, v_scopes_3116_);
lean_ctor_set(v_reuseFailAlloc_3176_, 3, v_usedQuotCtxts_3117_);
lean_ctor_set(v_reuseFailAlloc_3176_, 4, v_nextMacroScope_3118_);
lean_ctor_set(v_reuseFailAlloc_3176_, 5, v_maxRecDepth_3119_);
lean_ctor_set(v_reuseFailAlloc_3176_, 6, v_ngen_3120_);
lean_ctor_set(v_reuseFailAlloc_3176_, 7, v_auxDeclNGen_3121_);
lean_ctor_set(v_reuseFailAlloc_3176_, 8, v___x_3142_);
lean_ctor_set(v_reuseFailAlloc_3176_, 9, v_traceState_3122_);
lean_ctor_set(v_reuseFailAlloc_3176_, 10, v_snapshotTasks_3123_);
lean_ctor_set(v_reuseFailAlloc_3176_, 11, v_prevLinterStates_3124_);
lean_ctor_set(v_reuseFailAlloc_3176_, 12, v_codeQualityEntryTasks_3125_);
v___x_3144_ = v_reuseFailAlloc_3176_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
lean_object* v___x_3145_; uint8_t v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v_diagnostics_3149_; lean_object* v___x_3151_; uint8_t v_isShared_3152_; uint8_t v_isSharedCheck_3172_; 
v___x_3145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3145_, 0, v_oldCmd_3109_);
v___x_3146_ = 1;
v___x_3147_ = lean_box(0);
lean_inc_ref(v___x_3112_);
lean_inc(v___x_3111_);
lean_inc_ref(v___x_3144_);
v___x_3148_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_3145_, v_newParserState_3106_, v___x_3144_, v___x_3111_, v___x_3146_, v___x_3112_, v___x_3147_, v_a_3107_);
v_diagnostics_3149_ = lean_ctor_get(v_toSnapshot_3108_, 1);
v_isSharedCheck_3172_ = !lean_is_exclusive(v_toSnapshot_3108_);
if (v_isSharedCheck_3172_ == 0)
{
lean_object* v_unused_3173_; lean_object* v_unused_3174_; lean_object* v_unused_3175_; 
v_unused_3173_ = lean_ctor_get(v_toSnapshot_3108_, 3);
lean_dec(v_unused_3173_);
v_unused_3174_ = lean_ctor_get(v_toSnapshot_3108_, 2);
lean_dec(v_unused_3174_);
v_unused_3175_ = lean_ctor_get(v_toSnapshot_3108_, 0);
lean_dec(v_unused_3175_);
v___x_3151_ = v_toSnapshot_3108_;
v_isShared_3152_ = v_isSharedCheck_3172_;
goto v_resetjp_3150_;
}
else
{
lean_inc(v_diagnostics_3149_);
lean_dec(v_toSnapshot_3108_);
v___x_3151_ = lean_box(0);
v_isShared_3152_ = v_isSharedCheck_3172_;
goto v_resetjp_3150_;
}
v_resetjp_3150_:
{
lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; uint8_t v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3167_; 
v___x_3153_ = lean_box(0);
v___x_3154_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0);
v___x_3155_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3156_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3157_, 0, v___x_3112_);
v___x_3158_ = l_IO_Promise_result_x21___redArg(v___x_3111_);
lean_dec(v___x_3111_);
v___x_3159_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3159_, 0, v___x_3153_);
lean_ctor_set(v___x_3159_, 1, v___x_3154_);
lean_ctor_set(v___x_3159_, 2, v___x_3157_);
lean_ctor_set(v___x_3159_, 3, v___x_3158_);
v___x_3160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3144_);
lean_ctor_set(v___x_3160_, 1, v___x_3159_);
v___x_3161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3161_, 0, v___x_3160_);
v___x_3162_ = 0;
v___x_3163_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4);
v___x_3164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3164_, 0, v_newStx_3104_);
v___x_3165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3165_, 0, v___x_3136_);
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 3, v___x_3156_);
lean_ctor_set(v___x_3151_, 2, v___x_3165_);
lean_ctor_set(v___x_3151_, 0, v___x_3155_);
v___x_3167_ = v___x_3151_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3171_; 
v_reuseFailAlloc_3171_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3171_, 0, v___x_3155_);
lean_ctor_set(v_reuseFailAlloc_3171_, 1, v_diagnostics_3149_);
lean_ctor_set(v_reuseFailAlloc_3171_, 2, v___x_3165_);
lean_ctor_set(v_reuseFailAlloc_3171_, 3, v___x_3156_);
v___x_3167_ = v_reuseFailAlloc_3171_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; 
lean_ctor_set_uint8(v___x_3167_, sizeof(void*)*4, v___x_3162_);
v___x_3168_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3164_, v___x_3167_);
v___x_3169_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3169_, 0, v___x_3163_);
lean_ctor_set(v___x_3169_, 1, v___x_3168_);
lean_ctor_set(v___x_3169_, 2, v___x_3161_);
v___x_3170_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3153_, v___x_3169_);
return v___x_3170_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___boxed(lean_object* v_cmdState_3181_, lean_object* v_newStx_3182_, lean_object* v_fileMap_3183_, lean_object* v_newParserState_3184_, lean_object* v_a_3185_, lean_object* v_toSnapshot_3186_, lean_object* v_oldCmd_3187_, lean_object* v___y_3188_){
_start:
{
lean_object* v_res_3189_; 
v_res_3189_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0(v_cmdState_3181_, v_newStx_3182_, v_fileMap_3183_, v_newParserState_3184_, v_a_3185_, v_toSnapshot_3186_, v_oldCmd_3187_);
lean_dec_ref(v_a_3185_);
return v_res_3189_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1(lean_object* v_newStx_3190_, lean_object* v_fileMap_3191_, lean_object* v_newParserState_3192_, lean_object* v_a_3193_, lean_object* v___x_3194_, lean_object* v_oldProcessed_3195_){
_start:
{
lean_object* v_result_x3f_3197_; 
v_result_x3f_3197_ = lean_ctor_get(v_oldProcessed_3195_, 2);
if (lean_obj_tag(v_result_x3f_3197_) == 1)
{
lean_object* v_val_3198_; lean_object* v_firstCmdSnap_3199_; lean_object* v_toSnapshot_3200_; lean_object* v_cmdState_3201_; lean_object* v_stx_x3f_3202_; lean_object* v___f_3203_; lean_object* v___x_3204_; uint8_t v___x_3205_; lean_object* v___x_3206_; 
v_val_3198_ = lean_ctor_get(v_result_x3f_3197_, 0);
lean_inc(v_val_3198_);
v_firstCmdSnap_3199_ = lean_ctor_get(v_val_3198_, 1);
lean_inc_ref(v_firstCmdSnap_3199_);
v_toSnapshot_3200_ = lean_ctor_get(v_oldProcessed_3195_, 0);
lean_inc_ref(v_toSnapshot_3200_);
lean_dec_ref(v_oldProcessed_3195_);
v_cmdState_3201_ = lean_ctor_get(v_val_3198_, 0);
lean_inc_ref(v_cmdState_3201_);
lean_dec(v_val_3198_);
v_stx_x3f_3202_ = lean_ctor_get(v_firstCmdSnap_3199_, 0);
lean_inc(v_stx_x3f_3202_);
lean_inc_ref(v_a_3193_);
v___f_3203_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___boxed), 8, 6);
lean_closure_set(v___f_3203_, 0, v_cmdState_3201_);
lean_closure_set(v___f_3203_, 1, v_newStx_3190_);
lean_closure_set(v___f_3203_, 2, v_fileMap_3191_);
lean_closure_set(v___f_3203_, 3, v_newParserState_3192_);
lean_closure_set(v___f_3203_, 4, v_a_3193_);
lean_closure_set(v___f_3203_, 5, v_toSnapshot_3200_);
v___x_3204_ = lean_box(0);
v___x_3205_ = 1;
v___x_3206_ = l_Lean_Language_SnapshotTask_bindIO___redArg(v_firstCmdSnap_3199_, v___f_3203_, v_stx_x3f_3202_, v___x_3194_, v___x_3204_, v___x_3205_);
return v___x_3206_;
}
else
{
lean_object* v___x_3207_; lean_object* v___x_3208_; 
lean_dec(v___x_3194_);
lean_dec_ref(v_newParserState_3192_);
lean_dec_ref(v_fileMap_3191_);
v___x_3207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3207_, 0, v_newStx_3190_);
v___x_3208_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3207_, v_oldProcessed_3195_);
return v___x_3208_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1___boxed(lean_object* v_newStx_3209_, lean_object* v_fileMap_3210_, lean_object* v_newParserState_3211_, lean_object* v_a_3212_, lean_object* v___x_3213_, lean_object* v_oldProcessed_3214_, lean_object* v___y_3215_){
_start:
{
lean_object* v_res_3216_; 
v_res_3216_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1(v_newStx_3209_, v_fileMap_3210_, v_newParserState_3211_, v_a_3212_, v___x_3213_, v_oldProcessed_3214_);
lean_dec_ref(v_a_3212_);
return v_res_3216_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0(void){
_start:
{
uint8_t v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; 
v___x_3217_ = 0;
v___x_3218_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3219_ = lean_box(0);
v___x_3220_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3221_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3222_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3222_, 0, v___x_3221_);
lean_ctor_set(v___x_3222_, 1, v___x_3220_);
lean_ctor_set(v___x_3222_, 2, v___x_3219_);
lean_ctor_set(v___x_3222_, 3, v___x_3218_);
lean_ctor_set_uint8(v___x_3222_, sizeof(void*)*4, v___x_3217_);
return v___x_3222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(lean_object* v_toProcessingContext_3223_, lean_object* v_a_3224_, lean_object* v_old_3225_, lean_object* v_newStx_3226_, lean_object* v_newParserState_3227_, lean_object* v___y_3228_){
_start:
{
lean_object* v_result_x3f_3230_; 
v_result_x3f_3230_ = lean_ctor_get(v_old_3225_, 4);
lean_inc(v_result_x3f_3230_);
if (lean_obj_tag(v_result_x3f_3230_) == 1)
{
lean_object* v_val_3231_; lean_object* v___x_3233_; uint8_t v_isShared_3234_; uint8_t v_isSharedCheck_3286_; 
v_val_3231_ = lean_ctor_get(v_result_x3f_3230_, 0);
v_isSharedCheck_3286_ = !lean_is_exclusive(v_result_x3f_3230_);
if (v_isSharedCheck_3286_ == 0)
{
v___x_3233_ = v_result_x3f_3230_;
v_isShared_3234_ = v_isSharedCheck_3286_;
goto v_resetjp_3232_;
}
else
{
lean_inc(v_val_3231_);
lean_dec(v_result_x3f_3230_);
v___x_3233_ = lean_box(0);
v_isShared_3234_ = v_isSharedCheck_3286_;
goto v_resetjp_3232_;
}
v_resetjp_3232_:
{
lean_object* v_processedSnap_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3284_; 
v_processedSnap_3235_ = lean_ctor_get(v_val_3231_, 1);
v_isSharedCheck_3284_ = !lean_is_exclusive(v_val_3231_);
if (v_isSharedCheck_3284_ == 0)
{
lean_object* v_unused_3285_; 
v_unused_3285_ = lean_ctor_get(v_val_3231_, 0);
lean_dec(v_unused_3285_);
v___x_3237_ = v_val_3231_;
v_isShared_3238_ = v_isSharedCheck_3284_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_processedSnap_3235_);
lean_dec(v_val_3231_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3284_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
lean_object* v_toSnapshot_3239_; lean_object* v___x_3241_; uint8_t v_isShared_3242_; uint8_t v_isSharedCheck_3279_; 
v_toSnapshot_3239_ = lean_ctor_get(v_old_3225_, 0);
v_isSharedCheck_3279_ = !lean_is_exclusive(v_old_3225_);
if (v_isSharedCheck_3279_ == 0)
{
lean_object* v_unused_3280_; lean_object* v_unused_3281_; lean_object* v_unused_3282_; lean_object* v_unused_3283_; 
v_unused_3280_ = lean_ctor_get(v_old_3225_, 4);
lean_dec(v_unused_3280_);
v_unused_3281_ = lean_ctor_get(v_old_3225_, 3);
lean_dec(v_unused_3281_);
v_unused_3282_ = lean_ctor_get(v_old_3225_, 2);
lean_dec(v_unused_3282_);
v_unused_3283_ = lean_ctor_get(v_old_3225_, 1);
lean_dec(v_unused_3283_);
v___x_3241_ = v_old_3225_;
v_isShared_3242_ = v_isSharedCheck_3279_;
goto v_resetjp_3240_;
}
else
{
lean_inc(v_toSnapshot_3239_);
lean_dec(v_old_3225_);
v___x_3241_ = lean_box(0);
v_isShared_3242_ = v_isSharedCheck_3279_;
goto v_resetjp_3240_;
}
v_resetjp_3240_:
{
lean_object* v_pos_3243_; lean_object* v_fileMap_3244_; lean_object* v_endPos_3245_; lean_object* v_stx_x3f_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___f_3249_; lean_object* v___x_3250_; uint8_t v___x_3251_; lean_object* v___x_3252_; lean_object* v_diagnostics_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3275_; 
v_pos_3243_ = lean_ctor_get(v_newParserState_3227_, 0);
v_fileMap_3244_ = lean_ctor_get(v_toProcessingContext_3223_, 2);
v_endPos_3245_ = lean_ctor_get(v_toProcessingContext_3223_, 3);
v_stx_x3f_3246_ = lean_ctor_get(v_processedSnap_3235_, 0);
lean_inc(v_stx_x3f_3246_);
lean_inc(v_endPos_3245_);
lean_inc(v_pos_3243_);
v___x_3247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3247_, 0, v_pos_3243_);
lean_ctor_set(v___x_3247_, 1, v_endPos_3245_);
v___x_3248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3248_, 0, v___x_3247_);
lean_inc_ref(v___x_3248_);
lean_inc_ref(v_a_3224_);
lean_inc_ref(v_newParserState_3227_);
lean_inc_ref(v_fileMap_3244_);
lean_inc(v_newStx_3226_);
v___f_3249_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1___boxed), 7, 5);
lean_closure_set(v___f_3249_, 0, v_newStx_3226_);
lean_closure_set(v___f_3249_, 1, v_fileMap_3244_);
lean_closure_set(v___f_3249_, 2, v_newParserState_3227_);
lean_closure_set(v___f_3249_, 3, v_a_3224_);
lean_closure_set(v___f_3249_, 4, v___x_3248_);
v___x_3250_ = lean_box(0);
v___x_3251_ = 1;
v___x_3252_ = l_Lean_Language_SnapshotTask_bindIO___redArg(v_processedSnap_3235_, v___f_3249_, v_stx_x3f_3246_, v___x_3248_, v___x_3250_, v___x_3251_);
v_diagnostics_3253_ = lean_ctor_get(v_toSnapshot_3239_, 1);
v_isSharedCheck_3275_ = !lean_is_exclusive(v_toSnapshot_3239_);
if (v_isSharedCheck_3275_ == 0)
{
lean_object* v_unused_3276_; lean_object* v_unused_3277_; lean_object* v_unused_3278_; 
v_unused_3276_ = lean_ctor_get(v_toSnapshot_3239_, 3);
lean_dec(v_unused_3276_);
v_unused_3277_ = lean_ctor_get(v_toSnapshot_3239_, 2);
lean_dec(v_unused_3277_);
v_unused_3278_ = lean_ctor_get(v_toSnapshot_3239_, 0);
lean_dec(v_unused_3278_);
v___x_3255_ = v_toSnapshot_3239_;
v_isShared_3256_ = v_isSharedCheck_3275_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_diagnostics_3253_);
lean_dec(v_toSnapshot_3239_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3275_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3260_; 
v___x_3257_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3258_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
if (v_isShared_3238_ == 0)
{
lean_ctor_set(v___x_3237_, 1, v___x_3252_);
lean_ctor_set(v___x_3237_, 0, v_newParserState_3227_);
v___x_3260_ = v___x_3237_;
goto v_reusejp_3259_;
}
else
{
lean_object* v_reuseFailAlloc_3274_; 
v_reuseFailAlloc_3274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3274_, 0, v_newParserState_3227_);
lean_ctor_set(v_reuseFailAlloc_3274_, 1, v___x_3252_);
v___x_3260_ = v_reuseFailAlloc_3274_;
goto v_reusejp_3259_;
}
v_reusejp_3259_:
{
lean_object* v___x_3262_; 
if (v_isShared_3234_ == 0)
{
lean_ctor_set(v___x_3233_, 0, v___x_3260_);
v___x_3262_ = v___x_3233_;
goto v_reusejp_3261_;
}
else
{
lean_object* v_reuseFailAlloc_3273_; 
v_reuseFailAlloc_3273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3273_, 0, v___x_3260_);
v___x_3262_ = v_reuseFailAlloc_3273_;
goto v_reusejp_3261_;
}
v_reusejp_3261_:
{
uint8_t v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3267_; 
v___x_3263_ = 0;
v___x_3264_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0);
lean_inc(v_newStx_3226_);
v___x_3265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3265_, 0, v_newStx_3226_);
if (v_isShared_3256_ == 0)
{
lean_ctor_set(v___x_3255_, 3, v___x_3258_);
lean_ctor_set(v___x_3255_, 2, v___x_3250_);
lean_ctor_set(v___x_3255_, 0, v___x_3257_);
v___x_3267_ = v___x_3255_;
goto v_reusejp_3266_;
}
else
{
lean_object* v_reuseFailAlloc_3272_; 
v_reuseFailAlloc_3272_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3272_, 0, v___x_3257_);
lean_ctor_set(v_reuseFailAlloc_3272_, 1, v_diagnostics_3253_);
lean_ctor_set(v_reuseFailAlloc_3272_, 2, v___x_3250_);
lean_ctor_set(v_reuseFailAlloc_3272_, 3, v___x_3258_);
v___x_3267_ = v_reuseFailAlloc_3272_;
goto v_reusejp_3266_;
}
v_reusejp_3266_:
{
lean_object* v___x_3268_; lean_object* v___x_3270_; 
lean_ctor_set_uint8(v___x_3267_, sizeof(void*)*4, v___x_3263_);
v___x_3268_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3265_, v___x_3267_);
if (v_isShared_3242_ == 0)
{
lean_ctor_set(v___x_3241_, 4, v___x_3262_);
lean_ctor_set(v___x_3241_, 3, v_newStx_3226_);
lean_ctor_set(v___x_3241_, 2, v_toProcessingContext_3223_);
lean_ctor_set(v___x_3241_, 1, v___x_3268_);
lean_ctor_set(v___x_3241_, 0, v___x_3264_);
v___x_3270_ = v___x_3241_;
goto v_reusejp_3269_;
}
else
{
lean_object* v_reuseFailAlloc_3271_; 
v_reuseFailAlloc_3271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3271_, 0, v___x_3264_);
lean_ctor_set(v_reuseFailAlloc_3271_, 1, v___x_3268_);
lean_ctor_set(v_reuseFailAlloc_3271_, 2, v_toProcessingContext_3223_);
lean_ctor_set(v_reuseFailAlloc_3271_, 3, v_newStx_3226_);
lean_ctor_set(v_reuseFailAlloc_3271_, 4, v___x_3262_);
v___x_3270_ = v_reuseFailAlloc_3271_;
goto v_reusejp_3269_;
}
v_reusejp_3269_:
{
return v___x_3270_;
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
lean_dec(v_result_x3f_3230_);
lean_dec_ref(v_newParserState_3227_);
lean_dec(v_newStx_3226_);
lean_dec_ref(v_toProcessingContext_3223_);
return v_old_3225_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___boxed(lean_object* v_toProcessingContext_3287_, lean_object* v_a_3288_, lean_object* v_old_3289_, lean_object* v_newStx_3290_, lean_object* v_newParserState_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_){
_start:
{
lean_object* v_res_3294_; 
v_res_3294_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(v_toProcessingContext_3287_, v_a_3288_, v_old_3289_, v_newStx_3290_, v_newParserState_3291_, v___y_3292_);
lean_dec_ref(v___y_3292_);
lean_dec_ref(v_a_3288_);
return v_res_3294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__3(lean_object* v___x_3295_, lean_object* v_toProcessingContext_3296_, lean_object* v_x_3297_){
_start:
{
lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; 
v___x_3298_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_3295_);
v___x_3299_ = lean_box(0);
v___x_3300_ = lean_box(0);
v___x_3301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3301_, 0, v_x_3297_);
lean_ctor_set(v___x_3301_, 1, v___x_3298_);
lean_ctor_set(v___x_3301_, 2, v_toProcessingContext_3296_);
lean_ctor_set(v___x_3301_, 3, v___x_3299_);
lean_ctor_set(v___x_3301_, 4, v___x_3300_);
return v___x_3301_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(lean_object* v_toProcessingContext_3302_, lean_object* v___x_3303_, lean_object* v_setupImports_3304_, lean_object* v_old_x3f_3305_, lean_object* v___x_3306_, lean_object* v___f_3307_, lean_object* v___y_3308_){
_start:
{
lean_object* v___x_3310_; 
lean_inc(v___x_3303_);
lean_inc_ref(v_toProcessingContext_3302_);
v___x_3310_ = l_Lean_Parser_parseHeader(v_toProcessingContext_3302_, v___x_3303_);
if (lean_ptr_tag(v___x_3310_) == 0)
{
lean_object* v_a_3311_; lean_object* v___x_3313_; uint8_t v_isShared_3314_; uint8_t v_isSharedCheck_3410_; 
v_a_3311_ = lean_ctor_get(v___x_3310_, 0);
v_isSharedCheck_3410_ = !lean_is_exclusive(v___x_3310_);
if (v_isSharedCheck_3410_ == 0)
{
v___x_3313_ = v___x_3310_;
v_isShared_3314_ = v_isSharedCheck_3410_;
goto v_resetjp_3312_;
}
else
{
lean_inc(v_a_3311_);
lean_dec(v___x_3310_);
v___x_3313_ = lean_box(0);
v_isShared_3314_ = v_isSharedCheck_3410_;
goto v_resetjp_3312_;
}
v_resetjp_3312_:
{
lean_object* v_snd_3315_; lean_object* v_fst_3316_; lean_object* v_fst_3317_; lean_object* v_snd_3318_; lean_object* v___x_3320_; uint8_t v_isShared_3321_; uint8_t v_isSharedCheck_3409_; 
v_snd_3315_ = lean_ctor_get(v_a_3311_, 1);
lean_inc(v_snd_3315_);
v_fst_3316_ = lean_ctor_get(v_a_3311_, 0);
lean_inc(v_fst_3316_);
lean_dec(v_a_3311_);
v_fst_3317_ = lean_ctor_get(v_snd_3315_, 0);
v_snd_3318_ = lean_ctor_get(v_snd_3315_, 1);
v_isSharedCheck_3409_ = !lean_is_exclusive(v_snd_3315_);
if (v_isSharedCheck_3409_ == 0)
{
v___x_3320_ = v_snd_3315_;
v_isShared_3321_ = v_isSharedCheck_3409_;
goto v_resetjp_3319_;
}
else
{
lean_inc(v_snd_3318_);
lean_inc(v_fst_3317_);
lean_dec(v_snd_3315_);
v___x_3320_ = lean_box(0);
v_isShared_3321_ = v_isSharedCheck_3409_;
goto v_resetjp_3319_;
}
v_resetjp_3319_:
{
uint8_t v___x_3322_; uint8_t v___x_3323_; 
v___x_3322_ = l_Lean_MessageLog_hasErrors(v_snd_3318_);
v___x_3323_ = 1;
if (v___x_3322_ == 0)
{
lean_object* v___x_3324_; lean_object* v___y_3326_; 
lean_inc(v_fst_3316_);
v___x_3324_ = l_Lean_Syntax_unsetTrailing(v_fst_3316_);
if (lean_obj_tag(v_old_x3f_3305_) == 1)
{
lean_object* v_val_3362_; lean_object* v___x_3364_; uint8_t v_isShared_3365_; uint8_t v_isSharedCheck_3377_; 
v_val_3362_ = lean_ctor_get(v_old_x3f_3305_, 0);
v_isSharedCheck_3377_ = !lean_is_exclusive(v_old_x3f_3305_);
if (v_isSharedCheck_3377_ == 0)
{
v___x_3364_ = v_old_x3f_3305_;
v_isShared_3365_ = v_isSharedCheck_3377_;
goto v_resetjp_3363_;
}
else
{
lean_inc(v_val_3362_);
lean_dec(v_old_x3f_3305_);
v___x_3364_ = lean_box(0);
v_isShared_3365_ = v_isSharedCheck_3377_;
goto v_resetjp_3363_;
}
v_resetjp_3363_:
{
lean_object* v_stx_3366_; lean_object* v_result_x3f_3367_; lean_object* v___x_3368_; uint8_t v___x_3369_; 
v_stx_3366_ = lean_ctor_get(v_val_3362_, 3);
v_result_x3f_3367_ = lean_ctor_get(v_val_3362_, 4);
lean_inc(v_stx_3366_);
v___x_3368_ = l_Lean_Syntax_unsetTrailing(v_stx_3366_);
lean_inc(v___x_3324_);
v___x_3369_ = l_Lean_Syntax_eqWithInfo(v___x_3324_, v___x_3368_);
if (v___x_3369_ == 0)
{
lean_inc(v_result_x3f_3367_);
lean_del_object(v___x_3364_);
lean_dec(v_val_3362_);
lean_dec_ref(v___f_3307_);
if (!lean_is_scalar(v_result_x3f_3367_))
{
lean_object* v_val_3370_; lean_object* v_processedSnap_3371_; lean_object* v___x_3372_; 
v_val_3370_ = lean_ctor_get(v_result_x3f_3367_, 0);
lean_inc(v_val_3370_);
lean_dec_ref_known(v_result_x3f_3367_, 1);
v_processedSnap_3371_ = lean_ctor_get(v_val_3370_, 1);
lean_inc_ref(v_processedSnap_3371_);
lean_dec(v_val_3370_);
v___x_3372_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___x_3306_, v_processedSnap_3371_);
v___y_3326_ = v___y_3308_;
goto v___jp_3325_;
}
else
{
lean_dec_ref(v___x_3306_);
v___y_3326_ = v___y_3308_;
goto v___jp_3325_;
}
}
else
{
lean_object* v___x_3373_; lean_object* v___x_3375_; 
lean_dec(v___x_3324_);
lean_del_object(v___x_3320_);
lean_dec(v_snd_3318_);
lean_del_object(v___x_3313_);
lean_dec_ref(v___x_3306_);
lean_dec_ref(v_setupImports_3304_);
lean_dec(v___x_3303_);
lean_dec_ref(v_toProcessingContext_3302_);
lean_inc_ref(v___y_3308_);
v___x_3373_ = lean_apply_5(v___f_3307_, v_val_3362_, v_fst_3316_, v_fst_3317_, v___y_3308_, lean_box(0));
if (v_isShared_3365_ == 0)
{
lean_ctor_set_tag(v___x_3364_, 0);
lean_ctor_set(v___x_3364_, 0, v___x_3373_);
v___x_3375_ = v___x_3364_;
goto v_reusejp_3374_;
}
else
{
lean_object* v_reuseFailAlloc_3376_; 
v_reuseFailAlloc_3376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3376_, 0, v___x_3373_);
v___x_3375_ = v_reuseFailAlloc_3376_;
goto v_reusejp_3374_;
}
v_reusejp_3374_:
{
return v___x_3375_;
}
}
}
}
else
{
lean_dec_ref(v___f_3307_);
lean_dec_ref(v___x_3306_);
lean_dec(v_old_x3f_3305_);
v___y_3326_ = v___y_3308_;
goto v___jp_3325_;
}
v___jp_3325_:
{
lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; uint64_t v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; size_t v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3351_; 
v___x_3327_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_3318_);
v___x_3328_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
lean_inc(v_fst_3317_);
lean_inc(v_fst_3316_);
v___x_3329_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(v_setupImports_3304_, v___x_3324_, v_fst_3316_, v_fst_3317_, v___y_3326_);
v___x_3330_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3331_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_3303_, 2);
v___x_3332_ = l_Lean_Name_num___override(v___x_3331_, v___x_3303_);
v___x_3333_ = l_Lean_Name_str___override(v___x_3332_, v___x_3328_);
v___x_3334_ = l_Lean_Name_str___override(v___x_3333_, v___x_3330_);
v___x_3335_ = l_Lean_Name_str___override(v___x_3334_, v___x_3328_);
v___x_3336_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3337_ = l_Lean_Name_str___override(v___x_3335_, v___x_3336_);
v___x_3338_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1));
v___x_3339_ = l_Lean_Name_str___override(v___x_3337_, v___x_3338_);
v___x_3340_ = l_Lean_Name_toString(v___x_3339_, v___x_3323_);
v___x_3341_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3342_ = lean_box(0);
v___x_3343_ = 0ULL;
v___x_3344_ = lean_unsigned_to_nat(32u);
v___x_3345_ = lean_mk_empty_array_with_capacity(v___x_3344_);
v___x_3346_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3347_ = ((size_t)5ULL);
v___x_3348_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3348_, 0, v___x_3346_);
lean_ctor_set(v___x_3348_, 1, v___x_3345_);
lean_ctor_set(v___x_3348_, 2, v___x_3303_);
lean_ctor_set(v___x_3348_, 3, v___x_3303_);
lean_ctor_set_usize(v___x_3348_, 4, v___x_3347_);
v___x_3349_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3349_, 0, v___x_3348_);
lean_ctor_set_uint64(v___x_3349_, sizeof(void*)*1, v___x_3343_);
if (v_isShared_3321_ == 0)
{
lean_ctor_set(v___x_3320_, 1, v___x_3329_);
v___x_3351_ = v___x_3320_;
goto v_reusejp_3350_;
}
else
{
lean_object* v_reuseFailAlloc_3361_; 
v_reuseFailAlloc_3361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3361_, 0, v_fst_3317_);
lean_ctor_set(v_reuseFailAlloc_3361_, 1, v___x_3329_);
v___x_3351_ = v_reuseFailAlloc_3361_;
goto v_reusejp_3350_;
}
v_reusejp_3350_:
{
lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3359_; 
v___x_3352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3352_, 0, v___x_3351_);
lean_inc_ref(v___x_3349_);
lean_inc_ref(v___x_3340_);
v___x_3353_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3353_, 0, v___x_3340_);
lean_ctor_set(v___x_3353_, 1, v___x_3341_);
lean_ctor_set(v___x_3353_, 2, v___x_3342_);
lean_ctor_set(v___x_3353_, 3, v___x_3349_);
lean_ctor_set_uint8(v___x_3353_, sizeof(void*)*4, v___x_3322_);
lean_inc(v_fst_3316_);
v___x_3354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3354_, 0, v_fst_3316_);
v___x_3355_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3355_, 0, v___x_3340_);
lean_ctor_set(v___x_3355_, 1, v___x_3327_);
lean_ctor_set(v___x_3355_, 2, v___x_3342_);
lean_ctor_set(v___x_3355_, 3, v___x_3349_);
lean_ctor_set_uint8(v___x_3355_, sizeof(void*)*4, v___x_3322_);
v___x_3356_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3354_, v___x_3355_);
v___x_3357_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3357_, 0, v___x_3353_);
lean_ctor_set(v___x_3357_, 1, v___x_3356_);
lean_ctor_set(v___x_3357_, 2, v_toProcessingContext_3302_);
lean_ctor_set(v___x_3357_, 3, v_fst_3316_);
lean_ctor_set(v___x_3357_, 4, v___x_3352_);
if (v_isShared_3314_ == 0)
{
lean_ctor_set(v___x_3313_, 0, v___x_3357_);
v___x_3359_ = v___x_3313_;
goto v_reusejp_3358_;
}
else
{
lean_object* v_reuseFailAlloc_3360_; 
v_reuseFailAlloc_3360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3360_, 0, v___x_3357_);
v___x_3359_ = v_reuseFailAlloc_3360_;
goto v_reusejp_3358_;
}
v_reusejp_3358_:
{
return v___x_3359_;
}
}
}
}
else
{
lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; uint64_t v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; size_t v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; uint8_t v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3407_; 
lean_del_object(v___x_3320_);
lean_dec(v_fst_3317_);
lean_dec_ref(v___f_3307_);
lean_dec_ref(v___x_3306_);
lean_dec(v_old_x3f_3305_);
lean_dec_ref(v_setupImports_3304_);
v___x_3378_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_3318_);
v___x_3379_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_3380_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3381_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_3303_, 2);
v___x_3382_ = l_Lean_Name_num___override(v___x_3381_, v___x_3303_);
v___x_3383_ = l_Lean_Name_str___override(v___x_3382_, v___x_3379_);
v___x_3384_ = l_Lean_Name_str___override(v___x_3383_, v___x_3380_);
v___x_3385_ = l_Lean_Name_str___override(v___x_3384_, v___x_3379_);
v___x_3386_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3387_ = l_Lean_Name_str___override(v___x_3385_, v___x_3386_);
v___x_3388_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1));
v___x_3389_ = l_Lean_Name_str___override(v___x_3387_, v___x_3388_);
v___x_3390_ = l_Lean_Name_toString(v___x_3389_, v___x_3323_);
v___x_3391_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3392_ = lean_box(0);
v___x_3393_ = 0ULL;
v___x_3394_ = lean_unsigned_to_nat(32u);
v___x_3395_ = lean_mk_empty_array_with_capacity(v___x_3394_);
v___x_3396_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3397_ = ((size_t)5ULL);
v___x_3398_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3398_, 0, v___x_3396_);
lean_ctor_set(v___x_3398_, 1, v___x_3395_);
lean_ctor_set(v___x_3398_, 2, v___x_3303_);
lean_ctor_set(v___x_3398_, 3, v___x_3303_);
lean_ctor_set_usize(v___x_3398_, 4, v___x_3397_);
v___x_3399_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3399_, 0, v___x_3398_);
lean_ctor_set_uint64(v___x_3399_, sizeof(void*)*1, v___x_3393_);
lean_inc_ref(v___x_3399_);
lean_inc_ref(v___x_3390_);
v___x_3400_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3400_, 0, v___x_3390_);
lean_ctor_set(v___x_3400_, 1, v___x_3391_);
lean_ctor_set(v___x_3400_, 2, v___x_3392_);
lean_ctor_set(v___x_3400_, 3, v___x_3399_);
lean_ctor_set_uint8(v___x_3400_, sizeof(void*)*4, v___x_3322_);
lean_inc(v_fst_3316_);
v___x_3401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3401_, 0, v_fst_3316_);
v___x_3402_ = 0;
v___x_3403_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3403_, 0, v___x_3390_);
lean_ctor_set(v___x_3403_, 1, v___x_3378_);
lean_ctor_set(v___x_3403_, 2, v___x_3392_);
lean_ctor_set(v___x_3403_, 3, v___x_3399_);
lean_ctor_set_uint8(v___x_3403_, sizeof(void*)*4, v___x_3402_);
v___x_3404_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3401_, v___x_3403_);
v___x_3405_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3405_, 0, v___x_3400_);
lean_ctor_set(v___x_3405_, 1, v___x_3404_);
lean_ctor_set(v___x_3405_, 2, v_toProcessingContext_3302_);
lean_ctor_set(v___x_3405_, 3, v_fst_3316_);
lean_ctor_set(v___x_3405_, 4, v___x_3392_);
if (v_isShared_3314_ == 0)
{
lean_ctor_set(v___x_3313_, 0, v___x_3405_);
v___x_3407_ = v___x_3313_;
goto v_reusejp_3406_;
}
else
{
lean_object* v_reuseFailAlloc_3408_; 
v_reuseFailAlloc_3408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3408_, 0, v___x_3405_);
v___x_3407_ = v_reuseFailAlloc_3408_;
goto v_reusejp_3406_;
}
v_reusejp_3406_:
{
return v___x_3407_;
}
}
}
}
}
else
{
lean_object* v_a_3411_; lean_object* v___x_3413_; uint8_t v_isShared_3414_; uint8_t v_isSharedCheck_3418_; 
lean_dec_ref(v___f_3307_);
lean_dec_ref(v___x_3306_);
lean_dec(v_old_x3f_3305_);
lean_dec_ref(v_setupImports_3304_);
lean_dec(v___x_3303_);
lean_dec_ref(v_toProcessingContext_3302_);
v_a_3411_ = lean_ctor_get(v___x_3310_, 0);
v_isSharedCheck_3418_ = !lean_is_exclusive(v___x_3310_);
if (v_isSharedCheck_3418_ == 0)
{
v___x_3413_ = v___x_3310_;
v_isShared_3414_ = v_isSharedCheck_3418_;
goto v_resetjp_3412_;
}
else
{
lean_inc(v_a_3411_);
lean_dec(v___x_3310_);
v___x_3413_ = lean_box(0);
v_isShared_3414_ = v_isSharedCheck_3418_;
goto v_resetjp_3412_;
}
v_resetjp_3412_:
{
lean_object* v___x_3416_; 
if (v_isShared_3414_ == 0)
{
v___x_3416_ = v___x_3413_;
goto v_reusejp_3415_;
}
else
{
lean_object* v_reuseFailAlloc_3417_; 
v_reuseFailAlloc_3417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3417_, 0, v_a_3411_);
v___x_3416_ = v_reuseFailAlloc_3417_;
goto v_reusejp_3415_;
}
v_reusejp_3415_:
{
return v___x_3416_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4___boxed(lean_object* v_toProcessingContext_3419_, lean_object* v___x_3420_, lean_object* v_setupImports_3421_, lean_object* v_old_x3f_3422_, lean_object* v___x_3423_, lean_object* v___f_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_){
_start:
{
lean_object* v_res_3427_; 
v_res_3427_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(v_toProcessingContext_3419_, v___x_3420_, v_setupImports_3421_, v_old_x3f_3422_, v___x_3423_, v___f_3424_, v___y_3425_);
lean_dec_ref(v___y_3425_);
return v_res_3427_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader(lean_object* v_setupImports_3428_, lean_object* v_old_x3f_3429_, lean_object* v_a_3430_){
_start:
{
lean_object* v_toProcessingContext_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___f_3435_; lean_object* v___f_3436_; lean_object* v___y_3438_; 
v_toProcessingContext_3432_ = lean_ctor_get(v_a_3430_, 0);
v___x_3433_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___x_3434_ = l_Lean_Language_Lean_instToSnapshotTreeHeaderProcessedSnapshot;
lean_inc_ref(v_a_3430_);
lean_inc_ref_n(v_toProcessingContext_3432_, 2);
v___f_3435_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___boxed), 7, 2);
lean_closure_set(v___f_3435_, 0, v_toProcessingContext_3432_);
lean_closure_set(v___f_3435_, 1, v_a_3430_);
v___f_3436_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__3), 3, 2);
lean_closure_set(v___f_3436_, 0, v___x_3433_);
lean_closure_set(v___f_3436_, 1, v_toProcessingContext_3432_);
if (lean_obj_tag(v_old_x3f_3429_) == 1)
{
lean_object* v_val_3442_; lean_object* v_result_x3f_3443_; 
v_val_3442_ = lean_ctor_get(v_old_x3f_3429_, 0);
v_result_x3f_3443_ = lean_ctor_get(v_val_3442_, 4);
if (lean_obj_tag(v_result_x3f_3443_) == 1)
{
lean_object* v_stx_3444_; lean_object* v_val_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; 
v_stx_3444_ = lean_ctor_get(v_val_3442_, 3);
v_val_3445_ = lean_ctor_get(v_result_x3f_3443_, 0);
lean_inc(v_val_3442_);
v___x_3446_ = l_Lean_Language_Lean_HeaderParsedSnapshot_processedResult(v_val_3442_);
v___x_3447_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v___x_3446_);
if (lean_obj_tag(v___x_3447_) == 1)
{
lean_object* v_val_3448_; 
v_val_3448_ = lean_ctor_get(v___x_3447_, 0);
lean_inc(v_val_3448_);
lean_dec_ref_known(v___x_3447_, 1);
if (lean_obj_tag(v_val_3448_) == 1)
{
lean_object* v_val_3449_; lean_object* v_firstCmdSnap_3450_; lean_object* v___x_3451_; 
v_val_3449_ = lean_ctor_get(v_val_3448_, 0);
lean_inc(v_val_3449_);
lean_dec_ref_known(v_val_3448_, 1);
v_firstCmdSnap_3450_ = lean_ctor_get(v_val_3449_, 1);
lean_inc_ref(v_firstCmdSnap_3450_);
lean_dec(v_val_3449_);
v___x_3451_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_firstCmdSnap_3450_);
if (lean_obj_tag(v___x_3451_) == 1)
{
lean_object* v_val_3452_; lean_object* v_nextCmdSnap_x3f_3453_; 
v_val_3452_ = lean_ctor_get(v___x_3451_, 0);
lean_inc(v_val_3452_);
lean_dec_ref_known(v___x_3451_, 1);
v_nextCmdSnap_x3f_3453_ = lean_ctor_get(v_val_3452_, 4);
lean_inc(v_nextCmdSnap_x3f_3453_);
lean_dec(v_val_3452_);
if (!lean_is_scalar(v_nextCmdSnap_x3f_3453_))
{
lean_object* v_val_3454_; lean_object* v___x_3455_; 
v_val_3454_ = lean_ctor_get(v_nextCmdSnap_x3f_3453_, 0);
lean_inc(v_val_3454_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3453_, 1);
v___x_3455_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_3454_);
if (lean_obj_tag(v___x_3455_) == 1)
{
lean_object* v_val_3456_; lean_object* v_parserState_3457_; lean_object* v_pos_3458_; uint8_t v___x_3459_; 
v_val_3456_ = lean_ctor_get(v___x_3455_, 0);
lean_inc(v_val_3456_);
lean_dec_ref_known(v___x_3455_, 1);
v_parserState_3457_ = lean_ctor_get(v_val_3456_, 2);
lean_inc_ref(v_parserState_3457_);
lean_dec(v_val_3456_);
v_pos_3458_ = lean_ctor_get(v_parserState_3457_, 0);
lean_inc(v_pos_3458_);
lean_dec_ref(v_parserState_3457_);
v___x_3459_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_3458_, v_a_3430_);
lean_dec(v_pos_3458_);
if (v___x_3459_ == 0)
{
v___y_3438_ = v_a_3430_;
goto v___jp_3437_;
}
else
{
lean_object* v_parserState_3460_; lean_object* v___x_3461_; 
lean_inc(v_stx_3444_);
lean_inc(v_val_3442_);
lean_dec_ref_known(v_old_x3f_3429_, 1);
lean_dec_ref(v___f_3436_);
lean_dec_ref(v___f_3435_);
lean_dec_ref(v_setupImports_3428_);
v_parserState_3460_ = lean_ctor_get(v_val_3445_, 0);
lean_inc_ref(v_parserState_3460_);
lean_inc_ref(v_toProcessingContext_3432_);
v___x_3461_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(v_toProcessingContext_3432_, v_a_3430_, v_val_3442_, v_stx_3444_, v_parserState_3460_, v_a_3430_);
return v___x_3461_;
}
}
else
{
lean_dec(v___x_3455_);
v___y_3438_ = v_a_3430_;
goto v___jp_3437_;
}
}
else
{
v___y_3438_ = v_a_3430_;
goto v___jp_3437_;
}
}
else
{
lean_dec(v___x_3451_);
v___y_3438_ = v_a_3430_;
goto v___jp_3437_;
}
}
else
{
lean_dec(v_val_3448_);
v___y_3438_ = v_a_3430_;
goto v___jp_3437_;
}
}
else
{
lean_dec(v___x_3447_);
v___y_3438_ = v_a_3430_;
goto v___jp_3437_;
}
}
else
{
v___y_3438_ = v_a_3430_;
goto v___jp_3437_;
}
}
else
{
v___y_3438_ = v_a_3430_;
goto v___jp_3437_;
}
v___jp_3437_:
{
lean_object* v___x_3439_; lean_object* v___f_3440_; lean_object* v___x_3441_; 
v___x_3439_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_toProcessingContext_3432_);
v___f_3440_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4___boxed), 8, 6);
lean_closure_set(v___f_3440_, 0, v_toProcessingContext_3432_);
lean_closure_set(v___f_3440_, 1, v___x_3439_);
lean_closure_set(v___f_3440_, 2, v_setupImports_3428_);
lean_closure_set(v___f_3440_, 3, v_old_x3f_3429_);
lean_closure_set(v___f_3440_, 4, v___x_3434_);
lean_closure_set(v___f_3440_, 5, v___f_3435_);
v___x_3441_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(v___f_3436_, v___f_3440_, v___y_3438_);
return v___x_3441_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___boxed(lean_object* v_setupImports_3462_, lean_object* v_old_x3f_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_){
_start:
{
lean_object* v_res_3466_; 
v_res_3466_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader(v_setupImports_3462_, v_old_x3f_3463_, v_a_3464_);
lean_dec_ref(v_a_3464_);
return v_res_3466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process(lean_object* v_setupImports_3467_, lean_object* v_old_x3f_3468_, lean_object* v_a_3469_){
_start:
{
lean_object* v___x_3471_; 
lean_inc(v_old_x3f_3468_);
v___x_3471_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___boxed), 4, 2);
lean_closure_set(v___x_3471_, 0, v_setupImports_3467_);
lean_closure_set(v___x_3471_, 1, v_old_x3f_3468_);
if (!lean_is_scalar(v_old_x3f_3468_))
{
lean_object* v_val_3474_; lean_object* v___x_3476_; uint8_t v_isShared_3477_; uint8_t v_isSharedCheck_3483_; 
v_val_3474_ = lean_ctor_get(v_old_x3f_3468_, 0);
v_isSharedCheck_3483_ = !lean_is_exclusive(v_old_x3f_3468_);
if (v_isSharedCheck_3483_ == 0)
{
v___x_3476_ = v_old_x3f_3468_;
v_isShared_3477_ = v_isSharedCheck_3483_;
goto v_resetjp_3475_;
}
else
{
lean_inc(v_val_3474_);
lean_dec(v_old_x3f_3468_);
v___x_3476_ = lean_box(0);
v_isShared_3477_ = v_isSharedCheck_3483_;
goto v_resetjp_3475_;
}
v_resetjp_3475_:
{
lean_object* v_ictx_3478_; lean_object* v___x_3480_; 
v_ictx_3478_ = lean_ctor_get(v_val_3474_, 2);
lean_inc_ref(v_ictx_3478_);
lean_dec(v_val_3474_);
if (v_isShared_3477_ == 0)
{
lean_ctor_set(v___x_3476_, 0, v_ictx_3478_);
v___x_3480_ = v___x_3476_;
goto v_reusejp_3479_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v_ictx_3478_);
v___x_3480_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3479_;
}
v_reusejp_3479_:
{
lean_object* v___x_3481_; 
v___x_3481_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___x_3471_, v___x_3480_, v_a_3469_);
return v___x_3481_;
}
}
}
else
{
lean_object* v___x_3472_; lean_object* v___x_3473_; 
v___x_3472_ = lean_box(0);
v___x_3473_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___x_3471_, v___x_3472_, v_a_3469_);
return v___x_3473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process___boxed(lean_object* v_setupImports_3484_, lean_object* v_old_x3f_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l_Lean_Language_Lean_process(v_setupImports_3484_, v_old_x3f_3485_, v_a_3486_);
lean_dec_ref(v_a_3486_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands(lean_object* v_inputCtx_3489_, lean_object* v_parserState_3490_, lean_object* v_commandState_3491_, lean_object* v_old_x3f_3492_){
_start:
{
lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3502_; 
v___x_3494_ = lean_io_promise_new();
v___x_3495_ = l_IO_CancelToken_new();
if (!lean_is_scalar(v_old_x3f_3492_))
{
lean_object* v_val_3518_; lean_object* v_snd_3519_; lean_object* v___x_3520_; 
v_val_3518_ = lean_ctor_get(v_old_x3f_3492_, 0);
v_snd_3519_ = lean_ctor_get(v_val_3518_, 1);
lean_inc(v_snd_3519_);
v___x_3520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3520_, 0, v_snd_3519_);
v___y_3502_ = v___x_3520_;
goto v___jp_3501_;
}
else
{
lean_object* v___x_3517_; 
v___x_3517_ = lean_box(0);
v___y_3502_ = v___x_3517_;
goto v___jp_3501_;
}
v___jp_3496_:
{
lean_object* v___x_3499_; lean_object* v___x_3500_; 
v___x_3499_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___y_3497_, v___y_3498_, v_inputCtx_3489_);
lean_dec(v___x_3499_);
v___x_3500_ = l_IO_Promise_result_x21___redArg(v___x_3494_);
lean_dec(v___x_3494_);
return v___x_3500_;
}
v___jp_3501_:
{
uint8_t v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; 
v___x_3503_ = 1;
v___x_3504_ = lean_box(0);
v___x_3505_ = lean_box(v___x_3503_);
lean_inc(v___x_3494_);
v___x_3506_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___boxed), 9, 7);
lean_closure_set(v___x_3506_, 0, v___y_3502_);
lean_closure_set(v___x_3506_, 1, v_parserState_3490_);
lean_closure_set(v___x_3506_, 2, v_commandState_3491_);
lean_closure_set(v___x_3506_, 3, v___x_3494_);
lean_closure_set(v___x_3506_, 4, v___x_3505_);
lean_closure_set(v___x_3506_, 5, v___x_3495_);
lean_closure_set(v___x_3506_, 6, v___x_3504_);
if (!lean_is_scalar(v_old_x3f_3492_))
{
lean_object* v_val_3508_; lean_object* v___x_3510_; uint8_t v_isShared_3511_; uint8_t v_isSharedCheck_3516_; 
v_val_3508_ = lean_ctor_get(v_old_x3f_3492_, 0);
v_isSharedCheck_3516_ = !lean_is_exclusive(v_old_x3f_3492_);
if (v_isSharedCheck_3516_ == 0)
{
v___x_3510_ = v_old_x3f_3492_;
v_isShared_3511_ = v_isSharedCheck_3516_;
goto v_resetjp_3509_;
}
else
{
lean_inc(v_val_3508_);
lean_dec(v_old_x3f_3492_);
v___x_3510_ = lean_box(0);
v_isShared_3511_ = v_isSharedCheck_3516_;
goto v_resetjp_3509_;
}
v_resetjp_3509_:
{
lean_object* v_fst_3512_; lean_object* v___x_3514_; 
v_fst_3512_ = lean_ctor_get(v_val_3508_, 0);
lean_inc(v_fst_3512_);
lean_dec(v_val_3508_);
if (v_isShared_3511_ == 0)
{
lean_ctor_set(v___x_3510_, 0, v_fst_3512_);
v___x_3514_ = v___x_3510_;
goto v_reusejp_3513_;
}
else
{
lean_object* v_reuseFailAlloc_3515_; 
v_reuseFailAlloc_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3515_, 0, v_fst_3512_);
v___x_3514_ = v_reuseFailAlloc_3515_;
goto v_reusejp_3513_;
}
v_reusejp_3513_:
{
v___y_3497_ = v___x_3506_;
v___y_3498_ = v___x_3514_;
goto v___jp_3496_;
}
}
}
else
{
lean_object* v___x_3507_; 
v___x_3507_ = lean_box(0);
v___y_3497_ = v___x_3506_;
v___y_3498_ = v___x_3507_;
goto v___jp_3496_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands___boxed(lean_object* v_inputCtx_3521_, lean_object* v_parserState_3522_, lean_object* v_commandState_3523_, lean_object* v_old_x3f_3524_, lean_object* v_a_3525_){
_start:
{
lean_object* v_res_3526_; 
v_res_3526_ = l_Lean_Language_Lean_processCommands(v_inputCtx_3521_, v_parserState_3522_, v_commandState_3523_, v_old_x3f_3524_);
lean_dec_ref(v_inputCtx_3521_);
return v_res_3526_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_waitForFinalCmdState_x3f_goCmd(lean_object* v_snap_3527_){
_start:
{
lean_object* v_nextCmdSnap_x3f_3528_; 
v_nextCmdSnap_x3f_3528_ = lean_ctor_get(v_snap_3527_, 4);
if (lean_obj_tag(v_nextCmdSnap_x3f_3528_) == 1)
{
lean_object* v_val_3529_; lean_object* v___x_3530_; 
lean_inc_ref(v_nextCmdSnap_x3f_3528_);
lean_dec_ref(v_snap_3527_);
v_val_3529_ = lean_ctor_get(v_nextCmdSnap_x3f_3528_, 0);
lean_inc(v_val_3529_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3528_, 1);
v___x_3530_ = l_Lean_Language_SnapshotTask_get___redArg(v_val_3529_);
v_snap_3527_ = v___x_3530_;
goto _start;
}
else
{
lean_object* v_elabSnap_3532_; lean_object* v_resultSnap_3533_; lean_object* v___x_3534_; lean_object* v_cmdState_3535_; lean_object* v___x_3536_; 
v_elabSnap_3532_ = lean_ctor_get(v_snap_3527_, 3);
lean_inc_ref(v_elabSnap_3532_);
lean_dec_ref(v_snap_3527_);
v_resultSnap_3533_ = lean_ctor_get(v_elabSnap_3532_, 2);
lean_inc_ref(v_resultSnap_3533_);
lean_dec_ref(v_elabSnap_3532_);
v___x_3534_ = l_Lean_Language_SnapshotTask_get___redArg(v_resultSnap_3533_);
v_cmdState_3535_ = lean_ctor_get(v___x_3534_, 1);
lean_inc_ref(v_cmdState_3535_);
lean_dec(v___x_3534_);
v___x_3536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3536_, 0, v_cmdState_3535_);
return v___x_3536_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_waitForFinalCmdState_x3f(lean_object* v_snap_3537_){
_start:
{
lean_object* v_result_x3f_3538_; 
v_result_x3f_3538_ = lean_ctor_get(v_snap_3537_, 4);
lean_inc(v_result_x3f_3538_);
lean_dec_ref(v_snap_3537_);
if (!lean_is_scalar(v_result_x3f_3538_))
{
lean_object* v_val_3540_; lean_object* v_processedSnap_3541_; lean_object* v___x_3542_; lean_object* v_result_x3f_3543_; 
v_val_3540_ = lean_ctor_get(v_result_x3f_3538_, 0);
lean_inc(v_val_3540_);
lean_dec_ref_known(v_result_x3f_3538_, 1);
v_processedSnap_3541_ = lean_ctor_get(v_val_3540_, 1);
lean_inc_ref(v_processedSnap_3541_);
lean_dec(v_val_3540_);
v___x_3542_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3541_);
v_result_x3f_3543_ = lean_ctor_get(v___x_3542_, 2);
lean_inc(v_result_x3f_3543_);
lean_dec(v___x_3542_);
if (!lean_is_scalar(v_result_x3f_3543_))
{
lean_object* v_val_3545_; lean_object* v_firstCmdSnap_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; 
v_val_3545_ = lean_ctor_get(v_result_x3f_3543_, 0);
lean_inc(v_val_3545_);
lean_dec_ref_known(v_result_x3f_3543_, 1);
v_firstCmdSnap_3546_ = lean_ctor_get(v_val_3545_, 1);
lean_inc_ref(v_firstCmdSnap_3546_);
lean_dec(v_val_3545_);
v___x_3547_ = l_Lean_Language_SnapshotTask_get___redArg(v_firstCmdSnap_3546_);
v___x_3548_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_waitForFinalCmdState_x3f_goCmd(v___x_3547_);
return v___x_3548_;
}
else
{
lean_object* v___x_3544_; 
v___x_3544_ = lean_box(0);
return v___x_3544_;
}
}
else
{
lean_object* v___x_3539_; 
v___x_3539_ = lean_box(0);
return v___x_3539_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(lean_object* v_f_3549_, lean_object* v_snap_3550_, lean_object* v_acc_3551_){
_start:
{
lean_object* v_nextCmdSnap_x3f_3552_; lean_object* v_acc_3553_; 
v_nextCmdSnap_x3f_3552_ = lean_ctor_get(v_snap_3550_, 4);
lean_inc(v_nextCmdSnap_x3f_3552_);
lean_inc(v_f_3549_);
v_acc_3553_ = lean_apply_2(v_f_3549_, v_acc_3551_, v_snap_3550_);
if (lean_obj_tag(v_nextCmdSnap_x3f_3552_) == 1)
{
lean_object* v_val_3554_; lean_object* v___x_3555_; 
v_val_3554_ = lean_ctor_get(v_nextCmdSnap_x3f_3552_, 0);
lean_inc(v_val_3554_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3552_, 1);
v___x_3555_ = l_Lean_Language_SnapshotTask_get___redArg(v_val_3554_);
v_snap_3550_ = v___x_3555_;
v_acc_3551_ = v_acc_3553_;
goto _start;
}
else
{
lean_dec(v_nextCmdSnap_x3f_3552_);
lean_dec(v_f_3549_);
return v_acc_3553_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go(lean_object* v_00_u03b1_3557_, lean_object* v_f_3558_, lean_object* v_snap_3559_, lean_object* v_acc_3560_){
_start:
{
lean_object* v___x_3561_; 
v___x_3561_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(v_f_3558_, v_snap_3559_, v_acc_3560_);
return v___x_3561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(lean_object* v_snap_3562_, lean_object* v_init_3563_, lean_object* v_f_3564_){
_start:
{
lean_object* v_result_x3f_3565_; 
v_result_x3f_3565_ = lean_ctor_get(v_snap_3562_, 4);
lean_inc(v_result_x3f_3565_);
lean_dec_ref(v_snap_3562_);
if (!lean_is_scalar(v_result_x3f_3565_))
{
lean_object* v_val_3567_; lean_object* v_processedSnap_3568_; lean_object* v___x_3569_; lean_object* v_result_x3f_3570_; 
v_val_3567_ = lean_ctor_get(v_result_x3f_3565_, 0);
lean_inc(v_val_3567_);
lean_dec_ref_known(v_result_x3f_3565_, 1);
v_processedSnap_3568_ = lean_ctor_get(v_val_3567_, 1);
lean_inc_ref(v_processedSnap_3568_);
lean_dec(v_val_3567_);
v___x_3569_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3568_);
v_result_x3f_3570_ = lean_ctor_get(v___x_3569_, 2);
lean_inc(v_result_x3f_3570_);
lean_dec(v___x_3569_);
if (!lean_is_scalar(v_result_x3f_3570_))
{
lean_object* v_val_3572_; lean_object* v___x_3574_; uint8_t v_isShared_3575_; uint8_t v_isSharedCheck_3582_; 
v_val_3572_ = lean_ctor_get(v_result_x3f_3570_, 0);
v_isSharedCheck_3582_ = !lean_is_exclusive(v_result_x3f_3570_);
if (v_isSharedCheck_3582_ == 0)
{
v___x_3574_ = v_result_x3f_3570_;
v_isShared_3575_ = v_isSharedCheck_3582_;
goto v_resetjp_3573_;
}
else
{
lean_inc(v_val_3572_);
lean_dec(v_result_x3f_3570_);
v___x_3574_ = lean_box(0);
v_isShared_3575_ = v_isSharedCheck_3582_;
goto v_resetjp_3573_;
}
v_resetjp_3573_:
{
lean_object* v_firstCmdSnap_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3580_; 
v_firstCmdSnap_3576_ = lean_ctor_get(v_val_3572_, 1);
lean_inc_ref(v_firstCmdSnap_3576_);
lean_dec(v_val_3572_);
v___x_3577_ = l_Lean_Language_SnapshotTask_get___redArg(v_firstCmdSnap_3576_);
v___x_3578_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(v_f_3564_, v___x_3577_, v_init_3563_);
if (v_isShared_3575_ == 0)
{
lean_ctor_set(v___x_3574_, 0, v___x_3578_);
v___x_3580_ = v___x_3574_;
goto v_reusejp_3579_;
}
else
{
lean_object* v_reuseFailAlloc_3581_; 
v_reuseFailAlloc_3581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3581_, 0, v___x_3578_);
v___x_3580_ = v_reuseFailAlloc_3581_;
goto v_reusejp_3579_;
}
v_reusejp_3579_:
{
return v___x_3580_;
}
}
}
else
{
lean_object* v___x_3571_; 
lean_dec(v_f_3564_);
lean_dec(v_init_3563_);
v___x_3571_ = lean_box(0);
return v___x_3571_;
}
}
else
{
lean_object* v___x_3566_; 
lean_dec(v_f_3564_);
lean_dec(v_init_3563_);
v___x_3566_ = lean_box(0);
return v___x_3566_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f(lean_object* v_00_u03b1_3583_, lean_object* v_snap_3584_, lean_object* v_init_3585_, lean_object* v_f_3586_){
_start:
{
lean_object* v___x_3587_; 
v___x_3587_ = l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(v_snap_3584_, v_init_3585_, v_f_3586_);
return v___x_3587_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__2(void){
_start:
{
uint8_t v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v___x_3593_ = 1;
v___x_3594_ = ((lean_object*)(l_Lean_Language_Lean_truncateToHeader___closed__1));
v___x_3595_ = l_Lean_Name_toString(v___x_3594_, v___x_3593_);
return v___x_3595_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__3(void){
_start:
{
uint8_t v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; 
v___x_3596_ = 0;
v___x_3597_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3598_ = lean_box(0);
v___x_3599_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3600_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__2, &l_Lean_Language_Lean_truncateToHeader___closed__2_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__2);
v___x_3601_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3601_, 0, v___x_3600_);
lean_ctor_set(v___x_3601_, 1, v___x_3599_);
lean_ctor_set(v___x_3601_, 2, v___x_3598_);
lean_ctor_set(v___x_3601_, 3, v___x_3597_);
lean_ctor_set_uint8(v___x_3601_, sizeof(void*)*4, v___x_3596_);
return v___x_3601_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__4(void){
_start:
{
lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; 
v___x_3602_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__3, &l_Lean_Language_Lean_truncateToHeader___closed__3_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__3);
v___x_3603_ = lean_box(0);
v___x_3604_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3603_, v___x_3602_);
return v___x_3604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_truncateToHeader(lean_object* v_snap_3605_){
_start:
{
lean_object* v_result_x3f_3606_; 
v_result_x3f_3606_ = lean_ctor_get(v_snap_3605_, 4);
lean_inc(v_result_x3f_3606_);
if (lean_obj_tag(v_result_x3f_3606_) == 1)
{
lean_object* v_val_3607_; lean_object* v___x_3609_; uint8_t v_isShared_3610_; uint8_t v_isSharedCheck_3682_; 
v_val_3607_ = lean_ctor_get(v_result_x3f_3606_, 0);
v_isSharedCheck_3682_ = !lean_is_exclusive(v_result_x3f_3606_);
if (v_isSharedCheck_3682_ == 0)
{
v___x_3609_ = v_result_x3f_3606_;
v_isShared_3610_ = v_isSharedCheck_3682_;
goto v_resetjp_3608_;
}
else
{
lean_inc(v_val_3607_);
lean_dec(v_result_x3f_3606_);
v___x_3609_ = lean_box(0);
v_isShared_3610_ = v_isSharedCheck_3682_;
goto v_resetjp_3608_;
}
v_resetjp_3608_:
{
lean_object* v_toSnapshot_3611_; lean_object* v_metaSnap_3612_; lean_object* v_ictx_3613_; lean_object* v_stx_3614_; lean_object* v_parserState_3615_; lean_object* v_processedSnap_3616_; lean_object* v___x_3618_; uint8_t v_isShared_3619_; uint8_t v_isSharedCheck_3681_; 
v_toSnapshot_3611_ = lean_ctor_get(v_snap_3605_, 0);
v_metaSnap_3612_ = lean_ctor_get(v_snap_3605_, 1);
v_ictx_3613_ = lean_ctor_get(v_snap_3605_, 2);
v_stx_3614_ = lean_ctor_get(v_snap_3605_, 3);
v_parserState_3615_ = lean_ctor_get(v_val_3607_, 0);
v_processedSnap_3616_ = lean_ctor_get(v_val_3607_, 1);
v_isSharedCheck_3681_ = !lean_is_exclusive(v_val_3607_);
if (v_isSharedCheck_3681_ == 0)
{
v___x_3618_ = v_val_3607_;
v_isShared_3619_ = v_isSharedCheck_3681_;
goto v_resetjp_3617_;
}
else
{
lean_inc(v_processedSnap_3616_);
lean_inc(v_parserState_3615_);
lean_dec(v_val_3607_);
v___x_3618_ = lean_box(0);
v_isShared_3619_ = v_isSharedCheck_3681_;
goto v_resetjp_3617_;
}
v_resetjp_3617_:
{
lean_object* v_processed_3620_; lean_object* v_result_x3f_3621_; 
v_processed_3620_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3616_);
v_result_x3f_3621_ = lean_ctor_get(v_processed_3620_, 2);
lean_inc(v_result_x3f_3621_);
if (lean_obj_tag(v_result_x3f_3621_) == 1)
{
lean_object* v___x_3623_; uint8_t v_isShared_3624_; uint8_t v_isSharedCheck_3675_; 
lean_inc(v_stx_3614_);
lean_inc_ref(v_ictx_3613_);
lean_inc_ref(v_metaSnap_3612_);
lean_inc_ref(v_toSnapshot_3611_);
v_isSharedCheck_3675_ = !lean_is_exclusive(v_snap_3605_);
if (v_isSharedCheck_3675_ == 0)
{
lean_object* v_unused_3676_; lean_object* v_unused_3677_; lean_object* v_unused_3678_; lean_object* v_unused_3679_; lean_object* v_unused_3680_; 
v_unused_3676_ = lean_ctor_get(v_snap_3605_, 4);
lean_dec(v_unused_3676_);
v_unused_3677_ = lean_ctor_get(v_snap_3605_, 3);
lean_dec(v_unused_3677_);
v_unused_3678_ = lean_ctor_get(v_snap_3605_, 2);
lean_dec(v_unused_3678_);
v_unused_3679_ = lean_ctor_get(v_snap_3605_, 1);
lean_dec(v_unused_3679_);
v_unused_3680_ = lean_ctor_get(v_snap_3605_, 0);
lean_dec(v_unused_3680_);
v___x_3623_ = v_snap_3605_;
v_isShared_3624_ = v_isSharedCheck_3675_;
goto v_resetjp_3622_;
}
else
{
lean_dec(v_snap_3605_);
v___x_3623_ = lean_box(0);
v_isShared_3624_ = v_isSharedCheck_3675_;
goto v_resetjp_3622_;
}
v_resetjp_3622_:
{
lean_object* v_val_3625_; lean_object* v___x_3627_; uint8_t v_isShared_3628_; uint8_t v_isSharedCheck_3674_; 
v_val_3625_ = lean_ctor_get(v_result_x3f_3621_, 0);
v_isSharedCheck_3674_ = !lean_is_exclusive(v_result_x3f_3621_);
if (v_isSharedCheck_3674_ == 0)
{
v___x_3627_ = v_result_x3f_3621_;
v_isShared_3628_ = v_isSharedCheck_3674_;
goto v_resetjp_3626_;
}
else
{
lean_inc(v_val_3625_);
lean_dec(v_result_x3f_3621_);
v___x_3627_ = lean_box(0);
v_isShared_3628_ = v_isSharedCheck_3674_;
goto v_resetjp_3626_;
}
v_resetjp_3626_:
{
lean_object* v_toSnapshot_3629_; lean_object* v_metaSnap_3630_; lean_object* v___x_3632_; uint8_t v_isShared_3633_; uint8_t v_isSharedCheck_3672_; 
v_toSnapshot_3629_ = lean_ctor_get(v_processed_3620_, 0);
v_metaSnap_3630_ = lean_ctor_get(v_processed_3620_, 1);
v_isSharedCheck_3672_ = !lean_is_exclusive(v_processed_3620_);
if (v_isSharedCheck_3672_ == 0)
{
lean_object* v_unused_3673_; 
v_unused_3673_ = lean_ctor_get(v_processed_3620_, 2);
lean_dec(v_unused_3673_);
v___x_3632_ = v_processed_3620_;
v_isShared_3633_ = v_isSharedCheck_3672_;
goto v_resetjp_3631_;
}
else
{
lean_inc(v_metaSnap_3630_);
lean_inc(v_toSnapshot_3629_);
lean_dec(v_processed_3620_);
v___x_3632_ = lean_box(0);
v_isShared_3633_ = v_isSharedCheck_3672_;
goto v_resetjp_3631_;
}
v_resetjp_3631_:
{
lean_object* v_cmdState_3634_; lean_object* v___x_3636_; uint8_t v_isShared_3637_; uint8_t v_isSharedCheck_3670_; 
v_cmdState_3634_ = lean_ctor_get(v_val_3625_, 0);
v_isSharedCheck_3670_ = !lean_is_exclusive(v_val_3625_);
if (v_isSharedCheck_3670_ == 0)
{
lean_object* v_unused_3671_; 
v_unused_3671_ = lean_ctor_get(v_val_3625_, 1);
lean_dec(v_unused_3671_);
v___x_3636_ = v_val_3625_;
v_isShared_3637_ = v_isSharedCheck_3670_;
goto v_resetjp_3635_;
}
else
{
lean_inc(v_cmdState_3634_);
lean_dec(v_val_3625_);
v___x_3636_ = lean_box(0);
v_isShared_3637_ = v_isSharedCheck_3670_;
goto v_resetjp_3635_;
}
v_resetjp_3635_:
{
lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v_resultSnap_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v_elabSnap_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v_termCmd_3649_; lean_object* v___x_3650_; lean_object* v___x_3652_; 
v___x_3638_ = lean_box(0);
v___x_3639_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__3, &l_Lean_Language_Lean_truncateToHeader___closed__3_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__3);
v___x_3640_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4));
lean_inc_ref(v_cmdState_3634_);
v_resultSnap_3641_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_resultSnap_3641_, 0, v___x_3639_);
lean_ctor_set(v_resultSnap_3641_, 1, v_cmdState_3634_);
lean_ctor_set(v_resultSnap_3641_, 2, v___x_3640_);
v___x_3642_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3);
v___x_3643_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3638_, v_resultSnap_3641_);
v___x_3644_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__4, &l_Lean_Language_Lean_truncateToHeader___closed__4_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__4);
v___x_3645_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5);
v_elabSnap_3646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_elabSnap_3646_, 0, v___x_3639_);
lean_ctor_set(v_elabSnap_3646_, 1, v___x_3642_);
lean_ctor_set(v_elabSnap_3646_, 2, v___x_3643_);
lean_ctor_set(v_elabSnap_3646_, 3, v___x_3644_);
lean_ctor_set(v_elabSnap_3646_, 4, v___x_3645_);
v___x_3647_ = lean_box(0);
v___x_3648_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v_termCmd_3649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_termCmd_3649_, 0, v___x_3639_);
lean_ctor_set(v_termCmd_3649_, 1, v___x_3647_);
lean_ctor_set(v_termCmd_3649_, 2, v___x_3648_);
lean_ctor_set(v_termCmd_3649_, 3, v_elabSnap_3646_);
lean_ctor_set(v_termCmd_3649_, 4, v___x_3638_);
v___x_3650_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3638_, v_termCmd_3649_);
if (v_isShared_3637_ == 0)
{
lean_ctor_set(v___x_3636_, 1, v___x_3650_);
v___x_3652_ = v___x_3636_;
goto v_reusejp_3651_;
}
else
{
lean_object* v_reuseFailAlloc_3669_; 
v_reuseFailAlloc_3669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3669_, 0, v_cmdState_3634_);
lean_ctor_set(v_reuseFailAlloc_3669_, 1, v___x_3650_);
v___x_3652_ = v_reuseFailAlloc_3669_;
goto v_reusejp_3651_;
}
v_reusejp_3651_:
{
lean_object* v___x_3654_; 
if (v_isShared_3628_ == 0)
{
lean_ctor_set(v___x_3627_, 0, v___x_3652_);
v___x_3654_ = v___x_3627_;
goto v_reusejp_3653_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v___x_3652_);
v___x_3654_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3653_;
}
v_reusejp_3653_:
{
lean_object* v_newProcessed_3656_; 
if (v_isShared_3633_ == 0)
{
lean_ctor_set(v___x_3632_, 2, v___x_3654_);
v_newProcessed_3656_ = v___x_3632_;
goto v_reusejp_3655_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v_toSnapshot_3629_);
lean_ctor_set(v_reuseFailAlloc_3667_, 1, v_metaSnap_3630_);
lean_ctor_set(v_reuseFailAlloc_3667_, 2, v___x_3654_);
v_newProcessed_3656_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3655_;
}
v_reusejp_3655_:
{
lean_object* v___x_3657_; lean_object* v___x_3659_; 
v___x_3657_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3638_, v_newProcessed_3656_);
if (v_isShared_3619_ == 0)
{
lean_ctor_set(v___x_3618_, 1, v___x_3657_);
v___x_3659_ = v___x_3618_;
goto v_reusejp_3658_;
}
else
{
lean_object* v_reuseFailAlloc_3666_; 
v_reuseFailAlloc_3666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3666_, 0, v_parserState_3615_);
lean_ctor_set(v_reuseFailAlloc_3666_, 1, v___x_3657_);
v___x_3659_ = v_reuseFailAlloc_3666_;
goto v_reusejp_3658_;
}
v_reusejp_3658_:
{
lean_object* v___x_3661_; 
if (v_isShared_3610_ == 0)
{
lean_ctor_set(v___x_3609_, 0, v___x_3659_);
v___x_3661_ = v___x_3609_;
goto v_reusejp_3660_;
}
else
{
lean_object* v_reuseFailAlloc_3665_; 
v_reuseFailAlloc_3665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3665_, 0, v___x_3659_);
v___x_3661_ = v_reuseFailAlloc_3665_;
goto v_reusejp_3660_;
}
v_reusejp_3660_:
{
lean_object* v___x_3663_; 
if (v_isShared_3624_ == 0)
{
lean_ctor_set(v___x_3623_, 4, v___x_3661_);
v___x_3663_ = v___x_3623_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3664_; 
v_reuseFailAlloc_3664_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3664_, 0, v_toSnapshot_3611_);
lean_ctor_set(v_reuseFailAlloc_3664_, 1, v_metaSnap_3612_);
lean_ctor_set(v_reuseFailAlloc_3664_, 2, v_ictx_3613_);
lean_ctor_set(v_reuseFailAlloc_3664_, 3, v_stx_3614_);
lean_ctor_set(v_reuseFailAlloc_3664_, 4, v___x_3661_);
v___x_3663_ = v_reuseFailAlloc_3664_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
return v___x_3663_;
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
lean_dec(v_result_x3f_3621_);
lean_dec(v_processed_3620_);
lean_del_object(v___x_3618_);
lean_dec_ref(v_parserState_3615_);
lean_del_object(v___x_3609_);
return v_snap_3605_;
}
}
}
}
else
{
lean_dec(v_result_x3f_3606_);
return v_snap_3605_;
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
res = l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_();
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
