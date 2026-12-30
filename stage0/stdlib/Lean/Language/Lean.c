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
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4_value)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5_value;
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
v___x_699_ = lean_alloc_ctor(4, 2, 0);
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
uint8_t v___y_727_; lean_object* v___y_728_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; uint8_t v___y_733_; lean_object* v___y_734_; lean_object* v___y_792_; uint8_t v___y_793_; uint8_t v___y_794_; lean_object* v___y_795_; uint8_t v___y_818_; lean_object* v___y_819_; uint8_t v___y_820_; lean_object* v___y_821_; uint8_t v___y_825_; uint8_t v___y_826_; uint8_t v___x_841_; uint8_t v___y_843_; uint8_t v___x_853_; 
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
v___x_745_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_744_);
lean_ctor_set(v___x_745_, 1, v___y_728_);
lean_inc_ref(v___y_730_);
lean_inc_ref(v___y_732_);
v___x_746_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_746_, 0, v___y_732_);
lean_ctor_set(v___x_746_, 1, v___y_729_);
lean_ctor_set(v___x_746_, 2, v___y_731_);
lean_ctor_set(v___x_746_, 3, v___y_730_);
lean_ctor_set(v___x_746_, 4, v___x_745_);
lean_ctor_set_uint8(v___x_746_, sizeof(void*)*5, v___y_727_);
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
lean_dec(v___y_731_);
lean_dec_ref(v___y_729_);
lean_dec_ref(v___y_728_);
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
lean_dec(v___y_731_);
lean_dec_ref(v___y_729_);
lean_dec_ref(v___y_728_);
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
v___y_727_ = v___y_793_;
v___y_728_ = v_a_803_;
v___y_729_ = v___x_807_;
v___y_730_ = v___x_810_;
v___y_731_ = v___x_809_;
v___y_732_ = v_fileName_796_;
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
v___y_727_ = v___y_793_;
v___y_728_ = v_a_803_;
v___y_729_ = v___x_807_;
v___y_730_ = v___x_810_;
v___y_731_ = v___x_809_;
v___y_732_ = v_fileName_796_;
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
v___x_822_ = l_Lean_Syntax_getTailPos_x3f(v___y_819_, v___y_818_);
lean_dec(v___y_819_);
if (!lean_is_scalar(v___x_822_))
{
lean_object* v_val_823_; 
v_val_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_val_823_);
lean_dec_ref_known(v___x_822_, 1);
v___y_792_ = v___y_821_;
v___y_793_ = v___y_818_;
v___y_794_ = v___y_820_;
v___y_795_ = v_val_823_;
goto v___jp_791_;
}
else
{
lean_inc(v___y_821_);
v___y_792_ = v___y_821_;
v___y_793_ = v___y_818_;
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
v___y_818_ = v___y_825_;
v___y_819_ = v_ref_829_;
v___y_820_ = v___y_826_;
v___y_821_ = v_val_832_;
goto v___jp_817_;
}
else
{
lean_object* v___x_831_; 
v___x_831_ = lean_unsigned_to_nat(0u);
v___y_818_ = v___y_825_;
v___y_819_ = v_ref_829_;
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
v___x_942_ = lean_alloc_ctor(8, 2, 0);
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
v___x_951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_951_, 0, v___x_950_);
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
lean_dec(v_id_932_);
lean_dec_ref_known(v_ex_922_, 2);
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
lean_object* v___x_1143_; lean_object* v_toProcessingContext_1144_; lean_object* v_fileName_1145_; lean_object* v_fileMap_1146_; lean_object* v_opts_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; uint8_t v___y_1155_; lean_object* v_env_1156_; lean_object* v_scopes_1157_; lean_object* v_usedQuotCtxts_1158_; lean_object* v_nextMacroScope_1159_; lean_object* v_maxRecDepth_1160_; lean_object* v_ngen_1161_; lean_object* v_auxDeclNGen_1162_; lean_object* v_infoState_1163_; lean_object* v_traceState_1164_; lean_object* v_snapshotTasks_1165_; lean_object* v_prevLinterStates_1166_; lean_object* v_codeQualityEntryTasks_1167_; lean_object* v_messages_1168_; lean_object* v___y_1177_; 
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
lean_ctor_set(v___x_1170_, 0, v_env_1156_);
lean_ctor_set(v___x_1170_, 1, v_messages_1168_);
lean_ctor_set(v___x_1170_, 2, v_scopes_1157_);
lean_ctor_set(v___x_1170_, 3, v_usedQuotCtxts_1158_);
lean_ctor_set(v___x_1170_, 4, v_nextMacroScope_1159_);
lean_ctor_set(v___x_1170_, 5, v_maxRecDepth_1160_);
lean_ctor_set(v___x_1170_, 6, v_ngen_1161_);
lean_ctor_set(v___x_1170_, 7, v_auxDeclNGen_1162_);
lean_ctor_set(v___x_1170_, 8, v_infoState_1163_);
lean_ctor_set(v___x_1170_, 9, v_traceState_1164_);
lean_ctor_set(v___x_1170_, 10, v_snapshotTasks_1165_);
lean_ctor_set(v___x_1170_, 11, v_prevLinterStates_1166_);
lean_ctor_set(v___x_1170_, 12, v_codeQualityEntryTasks_1167_);
v___x_1171_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4);
v___x_1172_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_1173_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1173_, 0, v___x_1171_);
lean_ctor_set(v___x_1173_, 1, v___x_1172_);
lean_ctor_set(v___x_1173_, 2, v___x_1149_);
lean_ctor_set(v___x_1173_, 3, v___x_1139_);
lean_ctor_set_uint8(v___x_1173_, sizeof(void*)*4, v___y_1155_);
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
v___x_1207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1206_);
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
v___y_1155_ = v___x_1179_;
v_env_1156_ = v_env_1188_;
v_scopes_1157_ = v_scopes_1190_;
v_usedQuotCtxts_1158_ = v_usedQuotCtxts_1191_;
v_nextMacroScope_1159_ = v_nextMacroScope_1192_;
v_maxRecDepth_1160_ = v_maxRecDepth_1193_;
v_ngen_1161_ = v_ngen_1194_;
v_auxDeclNGen_1162_ = v_auxDeclNGen_1195_;
v_infoState_1163_ = v_infoState_1196_;
v_traceState_1164_ = v_traceState_1197_;
v_snapshotTasks_1165_ = v_snapshotTasks_1198_;
v_prevLinterStates_1166_ = v_prevLinterStates_1199_;
v_codeQualityEntryTasks_1167_ = v_codeQualityEntryTasks_1200_;
v_messages_1168_ = v___x_1209_;
goto v___jp_1154_;
}
else
{
lean_dec(v_fst_1186_);
lean_dec(v_beginPos_1116_);
v___y_1155_ = v___x_1179_;
v_env_1156_ = v_env_1188_;
v_scopes_1157_ = v_scopes_1190_;
v_usedQuotCtxts_1158_ = v_usedQuotCtxts_1191_;
v_nextMacroScope_1159_ = v_nextMacroScope_1192_;
v_maxRecDepth_1160_ = v_maxRecDepth_1193_;
v_ngen_1161_ = v_ngen_1194_;
v_auxDeclNGen_1162_ = v_auxDeclNGen_1195_;
v_infoState_1163_ = v_infoState_1196_;
v_traceState_1164_ = v_traceState_1197_;
v_snapshotTasks_1165_ = v_snapshotTasks_1198_;
v_prevLinterStates_1166_ = v_prevLinterStates_1199_;
v_codeQualityEntryTasks_1167_ = v_codeQualityEntryTasks_1200_;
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
lean_object* v___y_1312_; lean_object* v_msgLog_1313_; lean_object* v___y_1319_; lean_object* v_trees_1357_; lean_object* v_size_1358_; uint8_t v___x_1359_; 
v_trees_1357_ = lean_ctor_get(v_infoSt_1309_, 2);
v_size_1358_ = lean_ctor_get(v_trees_1357_, 2);
v___x_1359_ = lean_nat_dec_lt(v___x_1307_, v_size_1358_);
if (v___x_1359_ == 0)
{
lean_object* v___x_1360_; 
v___x_1360_ = l_outOfBounds___redArg(v___x_1308_);
v___y_1319_ = v___x_1360_;
goto v___jp_1318_;
}
else
{
lean_object* v___x_1361_; 
v___x_1361_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1308_, v_trees_1357_, v___x_1307_);
v___y_1319_ = v___x_1361_;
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
lean_object* v_a_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1356_; 
v_a_1333_ = lean_ctor_get(v___x_1332_, 0);
v_isSharedCheck_1356_ = !lean_is_exclusive(v___x_1332_);
if (v_isSharedCheck_1356_ == 0)
{
v___x_1335_ = v___x_1332_;
v_isShared_1336_ = v_isSharedCheck_1356_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_a_1333_);
lean_dec(v___x_1332_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1356_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
double v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v_toProcessingContext_1340_; lean_object* v_fileName_1341_; lean_object* v_fileMap_1342_; lean_object* v___x_1343_; lean_object* v___x_1345_; 
v___x_1337_ = lean_float_of_bits(0ULL);
v___x_1338_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1339_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1339_, 0, v___x_1327_);
lean_ctor_set(v___x_1339_, 1, v___x_1331_);
lean_ctor_set(v___x_1339_, 2, v___x_1338_);
lean_ctor_set_float(v___x_1339_, sizeof(void*)*3, v___x_1337_);
lean_ctor_set_float(v___x_1339_, sizeof(void*)*3 + 8, v___x_1337_);
lean_ctor_set_uint8(v___x_1339_, sizeof(void*)*3 + 16, v___x_1304_);
v_toProcessingContext_1340_ = lean_ctor_get(v_a_1305_, 0);
v_fileName_1341_ = lean_ctor_get(v_toProcessingContext_1340_, 1);
v_fileMap_1342_ = lean_ctor_get(v_toProcessingContext_1340_, 2);
v___x_1343_ = l_Lean_MessageData_nil;
if (v_isShared_1336_ == 0)
{
v___x_1345_ = v___x_1335_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_a_1333_);
v___x_1345_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; uint8_t v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1346_ = lean_unsigned_to_nat(1u);
v___x_1347_ = lean_mk_empty_array_with_capacity(v___x_1346_);
v___x_1348_ = lean_array_push(v___x_1347_, v___x_1345_);
v___x_1349_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1339_);
lean_ctor_set(v___x_1349_, 1, v___x_1343_);
lean_ctor_set(v___x_1349_, 2, v___x_1348_);
v___x_1350_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1328_);
lean_ctor_set(v___x_1350_, 1, v___x_1349_);
lean_inc_ref(v_fileMap_1342_);
v___x_1351_ = l_Lean_FileMap_toPosition(v_fileMap_1342_, v_pos_1306_);
v___x_1352_ = 0;
lean_inc_ref(v_fileName_1341_);
v___x_1353_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1353_, 0, v_fileName_1341_);
lean_ctor_set(v___x_1353_, 1, v___x_1351_);
lean_ctor_set(v___x_1353_, 2, v___x_1331_);
lean_ctor_set(v___x_1353_, 3, v___x_1338_);
lean_ctor_set(v___x_1353_, 4, v___x_1350_);
lean_ctor_set_uint8(v___x_1353_, sizeof(void*)*5, v_val_1300_);
lean_ctor_set_uint8(v___x_1353_, sizeof(void*)*5 + 1, v___x_1352_);
lean_ctor_set_uint8(v___x_1353_, sizeof(void*)*5 + 2, v_val_1300_);
v___x_1354_ = l_Lean_MessageLog_add(v___x_1353_, v___x_1323_);
v___y_1312_ = v___y_1319_;
v_msgLog_1313_ = v___x_1354_;
goto v___jp_1311_;
}
}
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
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed(lean_object* v___x_1362_, lean_object* v___x_1363_, lean_object* v_val_1364_, lean_object* v_val_1365_, lean_object* v_val_1366_, lean_object* v___x_1367_, lean_object* v___x_1368_, lean_object* v_a_1369_, lean_object* v_pos_1370_, lean_object* v___x_1371_, lean_object* v___x_1372_, lean_object* v_infoSt_1373_, lean_object* v___y_1374_){
_start:
{
uint8_t v_val_35814__boxed_1375_; uint8_t v___x_35818__boxed_1376_; lean_object* v_res_1377_; 
v_val_35814__boxed_1375_ = lean_unbox(v_val_1364_);
v___x_35818__boxed_1376_ = lean_unbox(v___x_1368_);
v_res_1377_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4(v___x_1362_, v___x_1363_, v_val_35814__boxed_1375_, v_val_1365_, v_val_1366_, v___x_1367_, v___x_35818__boxed_1376_, v_a_1369_, v_pos_1370_, v___x_1371_, v___x_1372_, v_infoSt_1373_);
lean_dec_ref(v_infoSt_1373_);
lean_dec_ref(v___x_1372_);
lean_dec(v___x_1371_);
lean_dec(v_pos_1370_);
lean_dec_ref(v_a_1369_);
lean_dec_ref(v___x_1367_);
lean_dec_ref(v_val_1366_);
lean_dec(v_val_1365_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(lean_object* v___x_1378_, lean_object* v___x_1379_, lean_object* v___x_1380_, uint8_t v_val_1381_, lean_object* v_as_1382_, size_t v_sz_1383_, size_t v_i_1384_, lean_object* v_b_1385_){
_start:
{
uint8_t v___x_1387_; 
v___x_1387_ = lean_usize_dec_lt(v_i_1384_, v_sz_1383_);
if (v___x_1387_ == 0)
{
lean_dec_ref(v___x_1380_);
lean_dec_ref(v___x_1378_);
return v_b_1385_;
}
else
{
lean_object* v_snd_1388_; lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1406_; 
v_snd_1388_ = lean_ctor_get(v_b_1385_, 1);
v_isSharedCheck_1406_ = !lean_is_exclusive(v_b_1385_);
if (v_isSharedCheck_1406_ == 0)
{
lean_object* v_unused_1407_; 
v_unused_1407_ = lean_ctor_get(v_b_1385_, 0);
lean_dec(v_unused_1407_);
v___x_1390_ = v_b_1385_;
v_isShared_1391_ = v_isSharedCheck_1406_;
goto v_resetjp_1389_;
}
else
{
lean_inc(v_snd_1388_);
lean_dec(v_b_1385_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1406_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v_a_1392_; lean_object* v_msg_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; uint8_t v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1401_; 
v_a_1392_ = lean_array_uget_borrowed(v_as_1382_, v_i_1384_);
v_msg_1393_ = lean_ctor_get(v_a_1392_, 1);
v___x_1394_ = lean_box(0);
lean_inc_ref(v___x_1378_);
v___x_1395_ = l_Lean_FileMap_toPosition(v___x_1378_, v___x_1379_);
v___x_1396_ = 0;
v___x_1397_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1393_);
lean_inc_ref(v___x_1380_);
v___x_1398_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1398_, 0, v___x_1380_);
lean_ctor_set(v___x_1398_, 1, v___x_1395_);
lean_ctor_set(v___x_1398_, 2, v___x_1394_);
lean_ctor_set(v___x_1398_, 3, v___x_1397_);
lean_ctor_set(v___x_1398_, 4, v_msg_1393_);
lean_ctor_set_uint8(v___x_1398_, sizeof(void*)*5, v_val_1381_);
lean_ctor_set_uint8(v___x_1398_, sizeof(void*)*5 + 1, v___x_1396_);
lean_ctor_set_uint8(v___x_1398_, sizeof(void*)*5 + 2, v_val_1381_);
v___x_1399_ = l_Lean_MessageLog_add(v___x_1398_, v_snd_1388_);
if (v_isShared_1391_ == 0)
{
lean_ctor_set(v___x_1390_, 1, v___x_1399_);
lean_ctor_set(v___x_1390_, 0, v___x_1394_);
v___x_1401_ = v___x_1390_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v___x_1394_);
lean_ctor_set(v_reuseFailAlloc_1405_, 1, v___x_1399_);
v___x_1401_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
size_t v___x_1402_; size_t v___x_1403_; 
v___x_1402_ = ((size_t)1ULL);
v___x_1403_ = lean_usize_add(v_i_1384_, v___x_1402_);
v_i_1384_ = v___x_1403_;
v_b_1385_ = v___x_1401_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9___boxed(lean_object* v___x_1408_, lean_object* v___x_1409_, lean_object* v___x_1410_, lean_object* v_val_1411_, lean_object* v_as_1412_, lean_object* v_sz_1413_, lean_object* v_i_1414_, lean_object* v_b_1415_, lean_object* v___y_1416_){
_start:
{
uint8_t v_val_35939__boxed_1417_; size_t v_sz_boxed_1418_; size_t v_i_boxed_1419_; lean_object* v_res_1420_; 
v_val_35939__boxed_1417_ = lean_unbox(v_val_1411_);
v_sz_boxed_1418_ = lean_unbox_usize(v_sz_1413_);
lean_dec(v_sz_1413_);
v_i_boxed_1419_ = lean_unbox_usize(v_i_1414_);
lean_dec(v_i_1414_);
v_res_1420_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(v___x_1408_, v___x_1409_, v___x_1410_, v_val_35939__boxed_1417_, v_as_1412_, v_sz_boxed_1418_, v_i_boxed_1419_, v_b_1415_);
lean_dec_ref(v_as_1412_);
lean_dec(v___x_1409_);
return v_res_1420_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(lean_object* v___x_1421_, lean_object* v___x_1422_, lean_object* v___x_1423_, uint8_t v_val_1424_, lean_object* v_as_1425_, size_t v_sz_1426_, size_t v_i_1427_, lean_object* v_b_1428_){
_start:
{
uint8_t v___x_1430_; 
v___x_1430_ = lean_usize_dec_lt(v_i_1427_, v_sz_1426_);
if (v___x_1430_ == 0)
{
lean_dec_ref(v___x_1423_);
lean_dec_ref(v___x_1421_);
return v_b_1428_;
}
else
{
lean_object* v_snd_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1449_; 
v_snd_1431_ = lean_ctor_get(v_b_1428_, 1);
v_isSharedCheck_1449_ = !lean_is_exclusive(v_b_1428_);
if (v_isSharedCheck_1449_ == 0)
{
lean_object* v_unused_1450_; 
v_unused_1450_ = lean_ctor_get(v_b_1428_, 0);
lean_dec(v_unused_1450_);
v___x_1433_ = v_b_1428_;
v_isShared_1434_ = v_isSharedCheck_1449_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_snd_1431_);
lean_dec(v_b_1428_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1449_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v_a_1435_; lean_object* v_msg_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; uint8_t v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1444_; 
v_a_1435_ = lean_array_uget_borrowed(v_as_1425_, v_i_1427_);
v_msg_1436_ = lean_ctor_get(v_a_1435_, 1);
v___x_1437_ = lean_box(0);
lean_inc_ref(v___x_1421_);
v___x_1438_ = l_Lean_FileMap_toPosition(v___x_1421_, v___x_1422_);
v___x_1439_ = 0;
v___x_1440_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1436_);
lean_inc_ref(v___x_1423_);
v___x_1441_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1441_, 0, v___x_1423_);
lean_ctor_set(v___x_1441_, 1, v___x_1438_);
lean_ctor_set(v___x_1441_, 2, v___x_1437_);
lean_ctor_set(v___x_1441_, 3, v___x_1440_);
lean_ctor_set(v___x_1441_, 4, v_msg_1436_);
lean_ctor_set_uint8(v___x_1441_, sizeof(void*)*5, v_val_1424_);
lean_ctor_set_uint8(v___x_1441_, sizeof(void*)*5 + 1, v___x_1439_);
lean_ctor_set_uint8(v___x_1441_, sizeof(void*)*5 + 2, v_val_1424_);
v___x_1442_ = l_Lean_MessageLog_add(v___x_1441_, v_snd_1431_);
if (v_isShared_1434_ == 0)
{
lean_ctor_set(v___x_1433_, 1, v___x_1442_);
lean_ctor_set(v___x_1433_, 0, v___x_1437_);
v___x_1444_ = v___x_1433_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v___x_1437_);
lean_ctor_set(v_reuseFailAlloc_1448_, 1, v___x_1442_);
v___x_1444_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
size_t v___x_1445_; size_t v___x_1446_; lean_object* v___x_1447_; 
v___x_1445_ = ((size_t)1ULL);
v___x_1446_ = lean_usize_add(v_i_1427_, v___x_1445_);
v___x_1447_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(v___x_1421_, v___x_1422_, v___x_1423_, v_val_1424_, v_as_1425_, v_sz_1426_, v___x_1446_, v___x_1444_);
return v___x_1447_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7___boxed(lean_object* v___x_1451_, lean_object* v___x_1452_, lean_object* v___x_1453_, lean_object* v_val_1454_, lean_object* v_as_1455_, lean_object* v_sz_1456_, lean_object* v_i_1457_, lean_object* v_b_1458_, lean_object* v___y_1459_){
_start:
{
uint8_t v_val_35991__boxed_1460_; size_t v_sz_boxed_1461_; size_t v_i_boxed_1462_; lean_object* v_res_1463_; 
v_val_35991__boxed_1460_ = lean_unbox(v_val_1454_);
v_sz_boxed_1461_ = lean_unbox_usize(v_sz_1456_);
lean_dec(v_sz_1456_);
v_i_boxed_1462_ = lean_unbox_usize(v_i_1457_);
lean_dec(v_i_1457_);
v_res_1463_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(v___x_1451_, v___x_1452_, v___x_1453_, v_val_35991__boxed_1460_, v_as_1455_, v_sz_boxed_1461_, v_i_boxed_1462_, v_b_1458_);
lean_dec_ref(v_as_1455_);
lean_dec(v___x_1452_);
return v_res_1463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(lean_object* v_init_1464_, lean_object* v___x_1465_, lean_object* v___x_1466_, lean_object* v___x_1467_, uint8_t v_val_1468_, lean_object* v_n_1469_, lean_object* v_b_1470_){
_start:
{
if (lean_ptr_tag(v_n_1469_) == 0)
{
lean_object* v_cs_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; size_t v_sz_1475_; size_t v___x_1476_; lean_object* v___x_1477_; lean_object* v_fst_1478_; 
v_cs_1472_ = lean_ctor_get(v_n_1469_, 0);
v___x_1473_ = lean_box(0);
v___x_1474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
lean_ctor_set(v___x_1474_, 1, v_b_1470_);
v_sz_1475_ = lean_array_size(v_cs_1472_);
v___x_1476_ = ((size_t)0ULL);
v___x_1477_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(v_init_1464_, v___x_1465_, v___x_1466_, v___x_1467_, v_val_1468_, v_cs_1472_, v_sz_1475_, v___x_1476_, v___x_1474_);
v_fst_1478_ = lean_ctor_get(v___x_1477_, 0);
if (!lean_is_scalar(v_fst_1478_))
{
lean_object* v_val_1481_; 
lean_inc_ref(v_fst_1478_);
lean_dec_ref(v___x_1477_);
v_val_1481_ = lean_ctor_get(v_fst_1478_, 0);
lean_inc(v_val_1481_);
lean_dec_ref_known(v_fst_1478_, 1);
return v_val_1481_;
}
else
{
lean_object* v_snd_1479_; lean_object* v___x_1480_; 
v_snd_1479_ = lean_ctor_get(v___x_1477_, 1);
lean_inc(v_snd_1479_);
lean_dec_ref(v___x_1477_);
v___x_1480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1480_, 0, v_snd_1479_);
return v___x_1480_;
}
}
else
{
lean_object* v_vs_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; size_t v_sz_1485_; size_t v___x_1486_; lean_object* v___x_1487_; lean_object* v_fst_1488_; 
v_vs_1482_ = lean_ctor_get(v_n_1469_, 0);
v___x_1483_ = lean_box(0);
v___x_1484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
lean_ctor_set(v___x_1484_, 1, v_b_1470_);
v_sz_1485_ = lean_array_size(v_vs_1482_);
v___x_1486_ = ((size_t)0ULL);
v___x_1487_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(v___x_1465_, v___x_1466_, v___x_1467_, v_val_1468_, v_vs_1482_, v_sz_1485_, v___x_1486_, v___x_1484_);
v_fst_1488_ = lean_ctor_get(v___x_1487_, 0);
if (!lean_is_scalar(v_fst_1488_))
{
lean_object* v_val_1491_; 
lean_inc_ref(v_fst_1488_);
lean_dec_ref(v___x_1487_);
v_val_1491_ = lean_ctor_get(v_fst_1488_, 0);
lean_inc(v_val_1491_);
lean_dec_ref_known(v_fst_1488_, 1);
return v_val_1491_;
}
else
{
lean_object* v_snd_1489_; lean_object* v___x_1490_; 
v_snd_1489_ = lean_ctor_get(v___x_1487_, 1);
lean_inc(v_snd_1489_);
lean_dec_ref(v___x_1487_);
v___x_1490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1490_, 0, v_snd_1489_);
return v___x_1490_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(lean_object* v_init_1492_, lean_object* v___x_1493_, lean_object* v___x_1494_, lean_object* v___x_1495_, uint8_t v_val_1496_, lean_object* v_as_1497_, size_t v_sz_1498_, size_t v_i_1499_, lean_object* v_b_1500_){
_start:
{
uint8_t v___x_1502_; 
v___x_1502_ = lean_usize_dec_lt(v_i_1499_, v_sz_1498_);
if (v___x_1502_ == 0)
{
lean_dec_ref(v___x_1495_);
lean_dec_ref(v___x_1493_);
return v_b_1500_;
}
else
{
lean_object* v_snd_1503_; lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1521_; 
v_snd_1503_ = lean_ctor_get(v_b_1500_, 1);
v_isSharedCheck_1521_ = !lean_is_exclusive(v_b_1500_);
if (v_isSharedCheck_1521_ == 0)
{
lean_object* v_unused_1522_; 
v_unused_1522_ = lean_ctor_get(v_b_1500_, 0);
lean_dec(v_unused_1522_);
v___x_1505_ = v_b_1500_;
v_isShared_1506_ = v_isSharedCheck_1521_;
goto v_resetjp_1504_;
}
else
{
lean_inc(v_snd_1503_);
lean_dec(v_b_1500_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1521_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v___x_1507_; lean_object* v_a_1508_; lean_object* v___x_1509_; 
v___x_1507_ = lean_box(0);
v_a_1508_ = lean_array_uget_borrowed(v_as_1497_, v_i_1499_);
lean_inc(v_snd_1503_);
lean_inc_ref(v___x_1495_);
lean_inc_ref(v___x_1493_);
v___x_1509_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1492_, v___x_1493_, v___x_1494_, v___x_1495_, v_val_1496_, v_a_1508_, v_snd_1503_);
if (lean_ptr_tag(v___x_1509_) == 0)
{
lean_object* v___x_1510_; lean_object* v___x_1512_; 
lean_dec_ref(v___x_1495_);
lean_dec_ref(v___x_1493_);
v___x_1510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1509_);
if (v_isShared_1506_ == 0)
{
lean_ctor_set(v___x_1505_, 0, v___x_1510_);
v___x_1512_ = v___x_1505_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1513_; 
v_reuseFailAlloc_1513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1513_, 0, v___x_1510_);
lean_ctor_set(v_reuseFailAlloc_1513_, 1, v_snd_1503_);
v___x_1512_ = v_reuseFailAlloc_1513_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
return v___x_1512_;
}
}
else
{
lean_object* v_a_1514_; lean_object* v___x_1516_; 
lean_dec(v_snd_1503_);
v_a_1514_ = lean_ctor_get(v___x_1509_, 0);
lean_inc(v_a_1514_);
lean_dec_ref_known(v___x_1509_, 1);
if (v_isShared_1506_ == 0)
{
lean_ctor_set(v___x_1505_, 1, v_a_1514_);
lean_ctor_set(v___x_1505_, 0, v___x_1507_);
v___x_1516_ = v___x_1505_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v___x_1507_);
lean_ctor_set(v_reuseFailAlloc_1520_, 1, v_a_1514_);
v___x_1516_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
size_t v___x_1517_; size_t v___x_1518_; 
v___x_1517_ = ((size_t)1ULL);
v___x_1518_ = lean_usize_add(v_i_1499_, v___x_1517_);
v_i_1499_ = v___x_1518_;
v_b_1500_ = v___x_1516_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6___boxed(lean_object* v_init_1523_, lean_object* v___x_1524_, lean_object* v___x_1525_, lean_object* v___x_1526_, lean_object* v_val_1527_, lean_object* v_as_1528_, lean_object* v_sz_1529_, lean_object* v_i_1530_, lean_object* v_b_1531_, lean_object* v___y_1532_){
_start:
{
uint8_t v_val_36042__boxed_1533_; size_t v_sz_boxed_1534_; size_t v_i_boxed_1535_; lean_object* v_res_1536_; 
v_val_36042__boxed_1533_ = lean_unbox(v_val_1527_);
v_sz_boxed_1534_ = lean_unbox_usize(v_sz_1529_);
lean_dec(v_sz_1529_);
v_i_boxed_1535_ = lean_unbox_usize(v_i_1530_);
lean_dec(v_i_1530_);
v_res_1536_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(v_init_1523_, v___x_1524_, v___x_1525_, v___x_1526_, v_val_36042__boxed_1533_, v_as_1528_, v_sz_boxed_1534_, v_i_boxed_1535_, v_b_1531_);
lean_dec_ref(v_as_1528_);
lean_dec(v___x_1525_);
lean_dec_ref(v_init_1523_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4___boxed(lean_object* v_init_1537_, lean_object* v___x_1538_, lean_object* v___x_1539_, lean_object* v___x_1540_, lean_object* v_val_1541_, lean_object* v_n_1542_, lean_object* v_b_1543_, lean_object* v___y_1544_){
_start:
{
uint8_t v_val_36058__boxed_1545_; lean_object* v_res_1546_; 
v_val_36058__boxed_1545_ = lean_unbox(v_val_1541_);
v_res_1546_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1537_, v___x_1538_, v___x_1539_, v___x_1540_, v_val_36058__boxed_1545_, v_n_1542_, v_b_1543_);
lean_dec_ref(v_n_1542_);
lean_dec(v___x_1539_);
lean_dec_ref(v_init_1537_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(lean_object* v___x_1547_, lean_object* v___x_1548_, lean_object* v___x_1549_, uint8_t v_val_1550_, lean_object* v_as_1551_, size_t v_sz_1552_, size_t v_i_1553_, lean_object* v_b_1554_){
_start:
{
uint8_t v___x_1556_; 
v___x_1556_ = lean_usize_dec_lt(v_i_1553_, v_sz_1552_);
if (v___x_1556_ == 0)
{
lean_dec_ref(v___x_1549_);
lean_dec_ref(v___x_1547_);
return v_b_1554_;
}
else
{
lean_object* v_snd_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1575_; 
v_snd_1557_ = lean_ctor_get(v_b_1554_, 1);
v_isSharedCheck_1575_ = !lean_is_exclusive(v_b_1554_);
if (v_isSharedCheck_1575_ == 0)
{
lean_object* v_unused_1576_; 
v_unused_1576_ = lean_ctor_get(v_b_1554_, 0);
lean_dec(v_unused_1576_);
v___x_1559_ = v_b_1554_;
v_isShared_1560_ = v_isSharedCheck_1575_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_snd_1557_);
lean_dec(v_b_1554_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1575_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v_a_1561_; lean_object* v_msg_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; uint8_t v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1570_; 
v_a_1561_ = lean_array_uget_borrowed(v_as_1551_, v_i_1553_);
v_msg_1562_ = lean_ctor_get(v_a_1561_, 1);
v___x_1563_ = lean_box(0);
lean_inc_ref(v___x_1547_);
v___x_1564_ = l_Lean_FileMap_toPosition(v___x_1547_, v___x_1548_);
v___x_1565_ = 0;
v___x_1566_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1562_);
lean_inc_ref(v___x_1549_);
v___x_1567_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1567_, 0, v___x_1549_);
lean_ctor_set(v___x_1567_, 1, v___x_1564_);
lean_ctor_set(v___x_1567_, 2, v___x_1563_);
lean_ctor_set(v___x_1567_, 3, v___x_1566_);
lean_ctor_set(v___x_1567_, 4, v_msg_1562_);
lean_ctor_set_uint8(v___x_1567_, sizeof(void*)*5, v_val_1550_);
lean_ctor_set_uint8(v___x_1567_, sizeof(void*)*5 + 1, v___x_1565_);
lean_ctor_set_uint8(v___x_1567_, sizeof(void*)*5 + 2, v_val_1550_);
v___x_1568_ = l_Lean_MessageLog_add(v___x_1567_, v_snd_1557_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 1, v___x_1568_);
lean_ctor_set(v___x_1559_, 0, v___x_1563_);
v___x_1570_ = v___x_1559_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v___x_1563_);
lean_ctor_set(v_reuseFailAlloc_1574_, 1, v___x_1568_);
v___x_1570_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
size_t v___x_1571_; size_t v___x_1572_; 
v___x_1571_ = ((size_t)1ULL);
v___x_1572_ = lean_usize_add(v_i_1553_, v___x_1571_);
v_i_1553_ = v___x_1572_;
v_b_1554_ = v___x_1570_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9___boxed(lean_object* v___x_1577_, lean_object* v___x_1578_, lean_object* v___x_1579_, lean_object* v_val_1580_, lean_object* v_as_1581_, lean_object* v_sz_1582_, lean_object* v_i_1583_, lean_object* v_b_1584_, lean_object* v___y_1585_){
_start:
{
uint8_t v_val_36140__boxed_1586_; size_t v_sz_boxed_1587_; size_t v_i_boxed_1588_; lean_object* v_res_1589_; 
v_val_36140__boxed_1586_ = lean_unbox(v_val_1580_);
v_sz_boxed_1587_ = lean_unbox_usize(v_sz_1582_);
lean_dec(v_sz_1582_);
v_i_boxed_1588_ = lean_unbox_usize(v_i_1583_);
lean_dec(v_i_1583_);
v_res_1589_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(v___x_1577_, v___x_1578_, v___x_1579_, v_val_36140__boxed_1586_, v_as_1581_, v_sz_boxed_1587_, v_i_boxed_1588_, v_b_1584_);
lean_dec_ref(v_as_1581_);
lean_dec(v___x_1578_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(lean_object* v___x_1590_, lean_object* v___x_1591_, lean_object* v___x_1592_, uint8_t v_val_1593_, lean_object* v_as_1594_, size_t v_sz_1595_, size_t v_i_1596_, lean_object* v_b_1597_){
_start:
{
uint8_t v___x_1599_; 
v___x_1599_ = lean_usize_dec_lt(v_i_1596_, v_sz_1595_);
if (v___x_1599_ == 0)
{
lean_dec_ref(v___x_1592_);
lean_dec_ref(v___x_1590_);
return v_b_1597_;
}
else
{
lean_object* v_snd_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1618_; 
v_snd_1600_ = lean_ctor_get(v_b_1597_, 1);
v_isSharedCheck_1618_ = !lean_is_exclusive(v_b_1597_);
if (v_isSharedCheck_1618_ == 0)
{
lean_object* v_unused_1619_; 
v_unused_1619_ = lean_ctor_get(v_b_1597_, 0);
lean_dec(v_unused_1619_);
v___x_1602_ = v_b_1597_;
v_isShared_1603_ = v_isSharedCheck_1618_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_snd_1600_);
lean_dec(v_b_1597_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1618_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v_a_1604_; lean_object* v_msg_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; uint8_t v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1613_; 
v_a_1604_ = lean_array_uget_borrowed(v_as_1594_, v_i_1596_);
v_msg_1605_ = lean_ctor_get(v_a_1604_, 1);
v___x_1606_ = lean_box(0);
lean_inc_ref(v___x_1590_);
v___x_1607_ = l_Lean_FileMap_toPosition(v___x_1590_, v___x_1591_);
v___x_1608_ = 0;
v___x_1609_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1605_);
lean_inc_ref(v___x_1592_);
v___x_1610_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1610_, 0, v___x_1592_);
lean_ctor_set(v___x_1610_, 1, v___x_1607_);
lean_ctor_set(v___x_1610_, 2, v___x_1606_);
lean_ctor_set(v___x_1610_, 3, v___x_1609_);
lean_ctor_set(v___x_1610_, 4, v_msg_1605_);
lean_ctor_set_uint8(v___x_1610_, sizeof(void*)*5, v_val_1593_);
lean_ctor_set_uint8(v___x_1610_, sizeof(void*)*5 + 1, v___x_1608_);
lean_ctor_set_uint8(v___x_1610_, sizeof(void*)*5 + 2, v_val_1593_);
v___x_1611_ = l_Lean_MessageLog_add(v___x_1610_, v_snd_1600_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 1, v___x_1611_);
lean_ctor_set(v___x_1602_, 0, v___x_1606_);
v___x_1613_ = v___x_1602_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1606_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v___x_1611_);
v___x_1613_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
size_t v___x_1614_; size_t v___x_1615_; lean_object* v___x_1616_; 
v___x_1614_ = ((size_t)1ULL);
v___x_1615_ = lean_usize_add(v_i_1596_, v___x_1614_);
v___x_1616_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(v___x_1590_, v___x_1591_, v___x_1592_, v_val_1593_, v_as_1594_, v_sz_1595_, v___x_1615_, v___x_1613_);
return v___x_1616_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5___boxed(lean_object* v___x_1620_, lean_object* v___x_1621_, lean_object* v___x_1622_, lean_object* v_val_1623_, lean_object* v_as_1624_, lean_object* v_sz_1625_, lean_object* v_i_1626_, lean_object* v_b_1627_, lean_object* v___y_1628_){
_start:
{
uint8_t v_val_36192__boxed_1629_; size_t v_sz_boxed_1630_; size_t v_i_boxed_1631_; lean_object* v_res_1632_; 
v_val_36192__boxed_1629_ = lean_unbox(v_val_1623_);
v_sz_boxed_1630_ = lean_unbox_usize(v_sz_1625_);
lean_dec(v_sz_1625_);
v_i_boxed_1631_ = lean_unbox_usize(v_i_1626_);
lean_dec(v_i_1626_);
v_res_1632_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(v___x_1620_, v___x_1621_, v___x_1622_, v_val_36192__boxed_1629_, v_as_1624_, v_sz_boxed_1630_, v_i_boxed_1631_, v_b_1627_);
lean_dec_ref(v_as_1624_);
lean_dec(v___x_1621_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(lean_object* v___x_1633_, lean_object* v___x_1634_, lean_object* v___x_1635_, uint8_t v_val_1636_, lean_object* v_t_1637_, lean_object* v_init_1638_){
_start:
{
lean_object* v_root_1640_; lean_object* v_tail_1641_; lean_object* v___x_1642_; 
v_root_1640_ = lean_ctor_get(v_t_1637_, 0);
v_tail_1641_ = lean_ctor_get(v_t_1637_, 1);
lean_inc_ref(v___x_1635_);
lean_inc_ref(v___x_1633_);
lean_inc_ref(v_init_1638_);
v___x_1642_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1638_, v___x_1633_, v___x_1634_, v___x_1635_, v_val_1636_, v_root_1640_, v_init_1638_);
lean_dec_ref(v_init_1638_);
if (lean_ptr_tag(v___x_1642_) == 0)
{
lean_object* v_a_1643_; 
lean_dec_ref(v___x_1635_);
lean_dec_ref(v___x_1633_);
v_a_1643_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_a_1643_);
lean_dec_ref_known(v___x_1642_, 1);
return v_a_1643_;
}
else
{
lean_object* v_a_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; size_t v_sz_1647_; size_t v___x_1648_; lean_object* v___x_1649_; lean_object* v_fst_1650_; 
v_a_1644_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_a_1644_);
lean_dec_ref_known(v___x_1642_, 1);
v___x_1645_ = lean_box(0);
v___x_1646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1646_, 0, v___x_1645_);
lean_ctor_set(v___x_1646_, 1, v_a_1644_);
v_sz_1647_ = lean_array_size(v_tail_1641_);
v___x_1648_ = ((size_t)0ULL);
v___x_1649_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(v___x_1633_, v___x_1634_, v___x_1635_, v_val_1636_, v_tail_1641_, v_sz_1647_, v___x_1648_, v___x_1646_);
v_fst_1650_ = lean_ctor_get(v___x_1649_, 0);
if (!lean_is_scalar(v_fst_1650_))
{
lean_object* v_val_1652_; 
lean_inc_ref(v_fst_1650_);
lean_dec_ref(v___x_1649_);
v_val_1652_ = lean_ctor_get(v_fst_1650_, 0);
lean_inc(v_val_1652_);
lean_dec_ref_known(v_fst_1650_, 1);
return v_val_1652_;
}
else
{
lean_object* v_snd_1651_; 
v_snd_1651_ = lean_ctor_get(v___x_1649_, 1);
lean_inc(v_snd_1651_);
lean_dec_ref(v___x_1649_);
return v_snd_1651_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4___boxed(lean_object* v___x_1653_, lean_object* v___x_1654_, lean_object* v___x_1655_, lean_object* v_val_1656_, lean_object* v_t_1657_, lean_object* v_init_1658_, lean_object* v___y_1659_){
_start:
{
uint8_t v_val_36243__boxed_1660_; lean_object* v_res_1661_; 
v_val_36243__boxed_1660_ = lean_unbox(v_val_1656_);
v_res_1661_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(v___x_1653_, v___x_1654_, v___x_1655_, v_val_36243__boxed_1660_, v_t_1657_, v_init_1658_);
lean_dec_ref(v_t_1657_);
lean_dec(v___x_1654_);
return v_res_1661_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0(void){
_start:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1662_ = lean_unsigned_to_nat(1u);
v___x_1663_ = l_Lean_firstFrontendMacroScope;
v___x_1664_ = lean_nat_add(v___x_1663_, v___x_1662_);
return v___x_1664_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4(void){
_start:
{
lean_object* v___x_1671_; lean_object* v___x_1672_; 
v___x_1671_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_1672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1672_, 0, v___x_1671_);
return v___x_1672_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5(void){
_start:
{
lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1673_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4);
v___x_1674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1673_);
lean_ctor_set(v___x_1674_, 1, v___x_1673_);
return v___x_1674_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3(lean_object* v_a_1675_, lean_object* v_opts_1676_, lean_object* v___x_1677_, lean_object* v___x_1678_, lean_object* v___x_1679_, size_t v___x_1680_, uint8_t v___x_1681_, lean_object* v_env_1682_, lean_object* v___x_1683_, lean_object* v___x_1684_, lean_object* v_pos_1685_, uint8_t v_val_1686_, lean_object* v___x_1687_, lean_object* v___x_1688_, lean_object* v___x_1689_, lean_object* v___x_1690_, lean_object* v___x_1691_, uint8_t v___x_1692_, lean_object* v_x_1693_){
_start:
{
lean_object* v_toProcessingContext_1695_; lean_object* v_fileName_1696_; lean_object* v_fileMap_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; uint16_t v___x_1702_; uint8_t v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v_fileName_1722_; lean_object* v_fileMap_1723_; lean_object* v_currNamespace_1724_; lean_object* v_openDecls_1725_; lean_object* v_initHeartbeats_1726_; lean_object* v_maxHeartbeats_1727_; lean_object* v_quotContext_1728_; lean_object* v_currMacroScope_1729_; lean_object* v_cancelTk_x3f_1730_; lean_object* v_inheritedTraceOptions_1731_; lean_object* v_currRecDepth_1732_; lean_object* v_ref_1733_; uint8_t v_suppressElabErrors_1734_; uint8_t v_checkDeprecated_1735_; uint8_t v_isRecordingDeps_1736_; lean_object* v___x_1753_; lean_object* v___x_1754_; uint8_t v___y_1756_; lean_object* v_env_1777_; uint8_t v___x_1778_; uint16_t v___x_1779_; uint16_t v___x_1780_; uint16_t v___x_1781_; uint8_t v___x_1782_; 
v_toProcessingContext_1695_ = lean_ctor_get(v_a_1675_, 0);
v_fileName_1696_ = lean_ctor_get(v_toProcessingContext_1695_, 1);
v_fileMap_1697_ = lean_ctor_get(v_toProcessingContext_1695_, 2);
v___x_1698_ = lean_box(0);
v___x_1699_ = l_Lean_Core_getMaxHeartbeats(v_opts_1676_);
v___x_1700_ = l_Lean_firstFrontendMacroScope;
v___x_1701_ = lean_box(0);
v___x_1702_ = l_Lean_OptionFlags_ofOptions(v_opts_1676_);
v___x_1703_ = 0;
v___x_1704_ = lean_unsigned_to_nat(1u);
v___x_1705_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_1706_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
lean_inc(v___x_1677_);
v___x_1707_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1677_);
lean_ctor_set(v___x_1707_, 1, v___x_1704_);
lean_ctor_set(v___x_1707_, 2, v___x_1698_);
v___x_1708_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4);
v___x_1709_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5);
v___x_1710_ = lean_mk_empty_array_with_capacity(v___x_1678_);
v___x_1711_ = l_Lean_Options_empty;
lean_inc_n(v___x_1678_, 5);
lean_inc_ref_n(v___x_1710_, 5);
v___x_1712_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1710_);
lean_ctor_set(v___x_1712_, 1, v___x_1711_);
lean_ctor_set(v___x_1712_, 2, v___x_1710_);
lean_ctor_set(v___x_1712_, 3, v___x_1678_);
lean_ctor_set(v___x_1712_, 4, v___x_1678_);
lean_ctor_set(v___x_1712_, 5, v___x_1678_);
lean_ctor_set(v___x_1712_, 6, v___x_1710_);
lean_ctor_set(v___x_1712_, 7, v___x_1710_);
v___x_1713_ = lean_mk_empty_array_with_capacity(v___x_1679_);
lean_inc_ref(v___x_1713_);
v___x_1714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1714_, 0, v___x_1713_);
v___x_1715_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1715_, 0, v___x_1714_);
lean_ctor_set(v___x_1715_, 1, v___x_1713_);
lean_ctor_set(v___x_1715_, 2, v___x_1678_);
lean_ctor_set(v___x_1715_, 3, v___x_1678_);
lean_ctor_set_usize(v___x_1715_, 4, v___x_1680_);
v___x_1716_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_1715_, 2);
v___x_1717_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1717_, 0, v___x_1715_);
lean_ctor_set(v___x_1717_, 1, v___x_1715_);
lean_ctor_set(v___x_1717_, 2, v___x_1716_);
v___x_1718_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1718_, 0, v___x_1708_);
lean_ctor_set(v___x_1718_, 1, v___x_1708_);
lean_ctor_set(v___x_1718_, 2, v___x_1715_);
lean_ctor_set_uint8(v___x_1718_, sizeof(void*)*3, v___x_1681_);
lean_inc_ref(v___x_1683_);
v___x_1719_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1719_, 0, v_env_1682_);
lean_ctor_set(v___x_1719_, 1, v___x_1705_);
lean_ctor_set(v___x_1719_, 2, v___x_1706_);
lean_ctor_set(v___x_1719_, 3, v___x_1707_);
lean_ctor_set(v___x_1719_, 4, v___x_1683_);
lean_ctor_set(v___x_1719_, 5, v___x_1709_);
lean_ctor_set(v___x_1719_, 6, v___x_1712_);
lean_ctor_set(v___x_1719_, 7, v___x_1717_);
lean_ctor_set(v___x_1719_, 8, v___x_1718_);
lean_ctor_set(v___x_1719_, 9, v___x_1710_);
v___x_1720_ = lean_st_mk_ref(v___x_1719_);
v___x_1753_ = lean_st_ref_get(v___x_1690_);
v___x_1754_ = lean_st_ref_get(v___x_1720_);
v_env_1777_ = lean_ctor_get(v___x_1754_, 0);
lean_inc_ref(v_env_1777_);
lean_dec(v___x_1754_);
v___x_1778_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1777_);
lean_dec_ref(v_env_1777_);
v___x_1779_ = 512;
v___x_1780_ = lean_uint16_land(v___x_1702_, v___x_1779_);
v___x_1781_ = 0;
v___x_1782_ = lean_uint16_dec_eq(v___x_1780_, v___x_1781_);
if (v___x_1782_ == 0)
{
if (v___x_1778_ == 0)
{
v___y_1756_ = v___x_1692_;
goto v___jp_1755_;
}
else
{
lean_inc(v___x_1678_);
lean_inc(v___x_1677_);
lean_inc_ref(v_fileMap_1697_);
lean_inc_ref(v_fileName_1696_);
v_fileName_1722_ = v_fileName_1696_;
v_fileMap_1723_ = v_fileMap_1697_;
v_currNamespace_1724_ = v___x_1677_;
v_openDecls_1725_ = v___x_1698_;
v_initHeartbeats_1726_ = v___x_1678_;
v_maxHeartbeats_1727_ = v___x_1699_;
v_quotContext_1728_ = v___x_1677_;
v_currMacroScope_1729_ = v___x_1700_;
v_cancelTk_x3f_1730_ = v___x_1691_;
v_inheritedTraceOptions_1731_ = v___x_1753_;
v_currRecDepth_1732_ = v___x_1678_;
v_ref_1733_ = v___x_1701_;
v_suppressElabErrors_1734_ = v_val_1686_;
v_checkDeprecated_1735_ = v___x_1703_;
v_isRecordingDeps_1736_ = v_val_1686_;
goto v___jp_1721_;
}
}
else
{
if (v___x_1778_ == 0)
{
lean_inc(v___x_1678_);
lean_inc(v___x_1677_);
lean_inc_ref(v_fileMap_1697_);
lean_inc_ref(v_fileName_1696_);
v_fileName_1722_ = v_fileName_1696_;
v_fileMap_1723_ = v_fileMap_1697_;
v_currNamespace_1724_ = v___x_1677_;
v_openDecls_1725_ = v___x_1698_;
v_initHeartbeats_1726_ = v___x_1678_;
v_maxHeartbeats_1727_ = v___x_1699_;
v_quotContext_1728_ = v___x_1677_;
v_currMacroScope_1729_ = v___x_1700_;
v_cancelTk_x3f_1730_ = v___x_1691_;
v_inheritedTraceOptions_1731_ = v___x_1753_;
v_currRecDepth_1732_ = v___x_1678_;
v_ref_1733_ = v___x_1701_;
v_suppressElabErrors_1734_ = v_val_1686_;
v_checkDeprecated_1735_ = v___x_1703_;
v_isRecordingDeps_1736_ = v_val_1686_;
goto v___jp_1721_;
}
else
{
v___y_1756_ = v_val_1686_;
goto v___jp_1755_;
}
}
v___jp_1721_:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1737_ = l_Lean_maxRecDepth;
v___x_1738_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(v_opts_1676_, v___x_1737_);
lean_inc(v_currMacroScope_1729_);
lean_inc(v_openDecls_1725_);
v___x_1739_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1739_, 0, v_fileName_1722_);
lean_ctor_set(v___x_1739_, 1, v_fileMap_1723_);
lean_ctor_set(v___x_1739_, 2, v_opts_1676_);
lean_ctor_set(v___x_1739_, 3, v___x_1738_);
lean_ctor_set(v___x_1739_, 4, v_currNamespace_1724_);
lean_ctor_set(v___x_1739_, 5, v_openDecls_1725_);
lean_ctor_set(v___x_1739_, 6, v_initHeartbeats_1726_);
lean_ctor_set(v___x_1739_, 7, v_maxHeartbeats_1727_);
lean_ctor_set(v___x_1739_, 8, v_quotContext_1728_);
lean_ctor_set(v___x_1739_, 9, v_currMacroScope_1729_);
lean_ctor_set(v___x_1739_, 10, v_cancelTk_x3f_1730_);
lean_ctor_set(v___x_1739_, 11, v_inheritedTraceOptions_1731_);
lean_inc(v_ref_1733_);
v___x_1740_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
lean_ctor_set(v___x_1740_, 1, v_currRecDepth_1732_);
lean_ctor_set(v___x_1740_, 2, v_ref_1733_);
lean_ctor_set_uint16(v___x_1740_, sizeof(void*)*3, v___x_1702_);
lean_ctor_set_uint8(v___x_1740_, sizeof(void*)*3 + 2, v_suppressElabErrors_1734_);
lean_ctor_set_uint8(v___x_1740_, sizeof(void*)*3 + 3, v_checkDeprecated_1735_);
lean_ctor_set_uint8(v___x_1740_, sizeof(void*)*3 + 4, v_isRecordingDeps_1736_);
v___x_1741_ = l_Lean_Language_SnapshotTree_trace(v___x_1684_, v___x_1740_, v___x_1720_);
lean_dec_ref_known(v___x_1740_, 3);
if (lean_ptr_tag(v___x_1741_) == 0)
{
lean_object* v___x_1742_; lean_object* v_traceState_1743_; lean_object* v_traces_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
lean_dec_ref_known(v___x_1741_, 1);
lean_dec_ref(v___x_1689_);
v___x_1742_ = lean_st_ref_get(v___x_1720_);
lean_dec(v___x_1720_);
v_traceState_1743_ = lean_ctor_get(v___x_1742_, 4);
lean_inc_ref(v_traceState_1743_);
lean_dec(v___x_1742_);
v_traces_1744_ = lean_ctor_get(v_traceState_1743_, 0);
lean_inc_ref(v_traces_1744_);
lean_dec_ref(v_traceState_1743_);
v___x_1745_ = l_Lean_MessageLog_empty;
lean_inc_ref(v_fileName_1696_);
lean_inc_ref(v_fileMap_1697_);
v___x_1746_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(v_fileMap_1697_, v_pos_1685_, v_fileName_1696_, v_val_1686_, v_traces_1744_, v___x_1745_);
lean_dec_ref(v_traces_1744_);
v___x_1747_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v___x_1746_);
v___x_1748_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1748_, 0, v___x_1687_);
lean_ctor_set(v___x_1748_, 1, v___x_1747_);
lean_ctor_set(v___x_1748_, 2, v___x_1688_);
lean_ctor_set(v___x_1748_, 3, v___x_1683_);
lean_ctor_set_uint8(v___x_1748_, sizeof(void*)*4, v_val_1686_);
v___x_1749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1748_);
lean_ctor_set(v___x_1749_, 1, v___x_1710_);
v___x_1750_ = lean_task_pure(v___x_1749_);
return v___x_1750_;
}
else
{
lean_object* v___x_1751_; lean_object* v___x_1752_; 
lean_dec_ref_known(v___x_1741_, 1);
lean_dec(v___x_1720_);
lean_dec(v___x_1688_);
lean_dec_ref(v___x_1687_);
lean_dec_ref(v___x_1683_);
v___x_1751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1689_);
lean_ctor_set(v___x_1751_, 1, v___x_1710_);
v___x_1752_ = lean_task_pure(v___x_1751_);
return v___x_1752_;
}
}
v___jp_1755_:
{
lean_object* v___x_1757_; lean_object* v_env_1758_; lean_object* v_nextMacroScope_1759_; lean_object* v_ngen_1760_; lean_object* v_auxDeclNGen_1761_; lean_object* v_traceState_1762_; lean_object* v_recordedDeps_1763_; lean_object* v_messages_1764_; lean_object* v_infoState_1765_; lean_object* v_snapshotTasks_1766_; lean_object* v___x_1768_; uint8_t v_isShared_1769_; uint8_t v_isSharedCheck_1775_; 
v___x_1757_ = lean_st_ref_take(v___x_1720_);
v_env_1758_ = lean_ctor_get(v___x_1757_, 0);
v_nextMacroScope_1759_ = lean_ctor_get(v___x_1757_, 1);
v_ngen_1760_ = lean_ctor_get(v___x_1757_, 2);
v_auxDeclNGen_1761_ = lean_ctor_get(v___x_1757_, 3);
v_traceState_1762_ = lean_ctor_get(v___x_1757_, 4);
v_recordedDeps_1763_ = lean_ctor_get(v___x_1757_, 6);
v_messages_1764_ = lean_ctor_get(v___x_1757_, 7);
v_infoState_1765_ = lean_ctor_get(v___x_1757_, 8);
v_snapshotTasks_1766_ = lean_ctor_get(v___x_1757_, 9);
v_isSharedCheck_1775_ = !lean_is_exclusive(v___x_1757_);
if (v_isSharedCheck_1775_ == 0)
{
lean_object* v_unused_1776_; 
v_unused_1776_ = lean_ctor_get(v___x_1757_, 5);
lean_dec(v_unused_1776_);
v___x_1768_ = v___x_1757_;
v_isShared_1769_ = v_isSharedCheck_1775_;
goto v_resetjp_1767_;
}
else
{
lean_inc(v_snapshotTasks_1766_);
lean_inc(v_infoState_1765_);
lean_inc(v_messages_1764_);
lean_inc(v_recordedDeps_1763_);
lean_inc(v_traceState_1762_);
lean_inc(v_auxDeclNGen_1761_);
lean_inc(v_ngen_1760_);
lean_inc(v_nextMacroScope_1759_);
lean_inc(v_env_1758_);
lean_dec(v___x_1757_);
v___x_1768_ = lean_box(0);
v_isShared_1769_ = v_isSharedCheck_1775_;
goto v_resetjp_1767_;
}
v_resetjp_1767_:
{
lean_object* v___x_1770_; lean_object* v___x_1772_; 
v___x_1770_ = l_Lean_Kernel_enableDiag(v_env_1758_, v___y_1756_);
if (v_isShared_1769_ == 0)
{
lean_ctor_set(v___x_1768_, 5, v___x_1709_);
lean_ctor_set(v___x_1768_, 0, v___x_1770_);
v___x_1772_ = v___x_1768_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v___x_1770_);
lean_ctor_set(v_reuseFailAlloc_1774_, 1, v_nextMacroScope_1759_);
lean_ctor_set(v_reuseFailAlloc_1774_, 2, v_ngen_1760_);
lean_ctor_set(v_reuseFailAlloc_1774_, 3, v_auxDeclNGen_1761_);
lean_ctor_set(v_reuseFailAlloc_1774_, 4, v_traceState_1762_);
lean_ctor_set(v_reuseFailAlloc_1774_, 5, v___x_1709_);
lean_ctor_set(v_reuseFailAlloc_1774_, 6, v_recordedDeps_1763_);
lean_ctor_set(v_reuseFailAlloc_1774_, 7, v_messages_1764_);
lean_ctor_set(v_reuseFailAlloc_1774_, 8, v_infoState_1765_);
lean_ctor_set(v_reuseFailAlloc_1774_, 9, v_snapshotTasks_1766_);
v___x_1772_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
lean_object* v___x_1773_; 
v___x_1773_ = lean_st_ref_put(v___x_1720_, v___x_1772_);
lean_inc(v___x_1678_);
lean_inc(v___x_1677_);
lean_inc_ref(v_fileMap_1697_);
lean_inc_ref(v_fileName_1696_);
v_fileName_1722_ = v_fileName_1696_;
v_fileMap_1723_ = v_fileMap_1697_;
v_currNamespace_1724_ = v___x_1677_;
v_openDecls_1725_ = v___x_1698_;
v_initHeartbeats_1726_ = v___x_1678_;
v_maxHeartbeats_1727_ = v___x_1699_;
v_quotContext_1728_ = v___x_1677_;
v_currMacroScope_1729_ = v___x_1700_;
v_cancelTk_x3f_1730_ = v___x_1691_;
v_inheritedTraceOptions_1731_ = v___x_1753_;
v_currRecDepth_1732_ = v___x_1678_;
v_ref_1733_ = v___x_1701_;
v_suppressElabErrors_1734_ = v_val_1686_;
v_checkDeprecated_1735_ = v___x_1703_;
v_isRecordingDeps_1736_ = v_val_1686_;
goto v___jp_1721_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed(lean_object** _args){
lean_object* v_a_1783_ = _args[0];
lean_object* v_opts_1784_ = _args[1];
lean_object* v___x_1785_ = _args[2];
lean_object* v___x_1786_ = _args[3];
lean_object* v___x_1787_ = _args[4];
lean_object* v___x_1788_ = _args[5];
lean_object* v___x_1789_ = _args[6];
lean_object* v_env_1790_ = _args[7];
lean_object* v___x_1791_ = _args[8];
lean_object* v___x_1792_ = _args[9];
lean_object* v_pos_1793_ = _args[10];
lean_object* v_val_1794_ = _args[11];
lean_object* v___x_1795_ = _args[12];
lean_object* v___x_1796_ = _args[13];
lean_object* v___x_1797_ = _args[14];
lean_object* v___x_1798_ = _args[15];
lean_object* v___x_1799_ = _args[16];
lean_object* v___x_1800_ = _args[17];
lean_object* v_x_1801_ = _args[18];
lean_object* v___y_1802_ = _args[19];
_start:
{
size_t v___x_36303__boxed_1803_; uint8_t v___x_36304__boxed_1804_; uint8_t v_val_36307__boxed_1805_; uint8_t v___x_36313__boxed_1806_; lean_object* v_res_1807_; 
v___x_36303__boxed_1803_ = lean_unbox_usize(v___x_1788_);
lean_dec(v___x_1788_);
v___x_36304__boxed_1804_ = lean_unbox(v___x_1789_);
v_val_36307__boxed_1805_ = lean_unbox(v_val_1794_);
v___x_36313__boxed_1806_ = lean_unbox(v___x_1800_);
v_res_1807_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3(v_a_1783_, v_opts_1784_, v___x_1785_, v___x_1786_, v___x_1787_, v___x_36303__boxed_1803_, v___x_36304__boxed_1804_, v_env_1790_, v___x_1791_, v___x_1792_, v_pos_1793_, v_val_36307__boxed_1805_, v___x_1795_, v___x_1796_, v___x_1797_, v___x_1798_, v___x_1799_, v___x_36313__boxed_1806_, v_x_1801_);
lean_dec(v___x_1798_);
lean_dec(v_pos_1793_);
lean_dec(v___x_1787_);
lean_dec_ref(v_a_1783_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2(lean_object* v_a_1808_, lean_object* v___x_1809_, lean_object* v_parserState_1810_, lean_object* v_x_1811_){
_start:
{
lean_object* v_toProcessingContext_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; 
v_toProcessingContext_1812_ = lean_ctor_get(v_a_1808_, 0);
v___x_1813_ = l_Lean_MessageLog_empty;
lean_inc_ref(v_toProcessingContext_1812_);
v___x_1814_ = l_Lean_Parser_parseCommand(v_toProcessingContext_1812_, v___x_1809_, v_parserState_1810_, v___x_1813_);
return v___x_1814_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2___boxed(lean_object* v_a_1815_, lean_object* v___x_1816_, lean_object* v_parserState_1817_, lean_object* v_x_1818_){
_start:
{
lean_object* v_res_1819_; 
v_res_1819_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2(v_a_1815_, v___x_1816_, v_parserState_1817_, v_x_1818_);
lean_dec_ref(v_a_1815_);
return v_res_1819_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(lean_object* v_as_1821_, size_t v_i_1822_, size_t v_stop_1823_, lean_object* v_b_1824_){
_start:
{
uint8_t v___x_1826_; 
v___x_1826_ = lean_usize_dec_eq(v_i_1822_, v_stop_1823_);
if (v___x_1826_ == 0)
{
lean_object* v___f_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; size_t v___x_1830_; size_t v___x_1831_; 
v___f_1827_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___closed__0));
v___x_1828_ = lean_array_uget_borrowed(v_as_1821_, v_i_1822_);
lean_inc(v___x_1828_);
v___x_1829_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___f_1827_, v___x_1828_);
v___x_1830_ = ((size_t)1ULL);
v___x_1831_ = lean_usize_add(v_i_1822_, v___x_1830_);
v_i_1822_ = v___x_1831_;
v_b_1824_ = v___x_1829_;
goto _start;
}
else
{
return v_b_1824_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___boxed(lean_object* v_as_1833_, lean_object* v_i_1834_, lean_object* v_stop_1835_, lean_object* v_b_1836_, lean_object* v___y_1837_){
_start:
{
size_t v_i_boxed_1838_; size_t v_stop_boxed_1839_; lean_object* v_res_1840_; 
v_i_boxed_1838_ = lean_unbox_usize(v_i_1834_);
lean_dec(v_i_1834_);
v_stop_boxed_1839_ = lean_unbox_usize(v_stop_1835_);
lean_dec(v_stop_1835_);
v_res_1840_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_as_1833_, v_i_boxed_1838_, v_stop_boxed_1839_, v_b_1836_);
lean_dec_ref(v_as_1833_);
return v_res_1840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0___boxed(lean_object* v_oldResult_1841_, lean_object* v_stx_1842_, lean_object* v_revCmds_1843_, lean_object* v_newParserState_1844_, lean_object* v_val_1845_, lean_object* v_sync_1846_, lean_object* v_val_1847_, lean_object* v_a_1848_, lean_object* v_oldNext_1849_, lean_object* v___y_1850_){
_start:
{
uint8_t v_sync_boxed_1851_; lean_object* v_res_1852_; 
v_sync_boxed_1851_ = lean_unbox(v_sync_1846_);
v_res_1852_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0(v_oldResult_1841_, v_stx_1842_, v_revCmds_1843_, v_newParserState_1844_, v_val_1845_, v_sync_boxed_1851_, v_val_1847_, v_a_1848_, v_oldNext_1849_);
lean_dec_ref(v_a_1848_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1(lean_object* v_val_1853_, lean_object* v_stx_1854_, lean_object* v_revCmds_1855_, lean_object* v_newParserState_1856_, lean_object* v_val_1857_, uint8_t v_sync_1858_, lean_object* v_val_1859_, lean_object* v_a_1860_, lean_object* v_oldResult_1861_){
_start:
{
lean_object* v_task_1863_; lean_object* v___x_1864_; lean_object* v___f_1865_; lean_object* v___x_1866_; uint8_t v___x_1867_; lean_object* v___x_1868_; 
v_task_1863_ = lean_ctor_get(v_val_1853_, 3);
lean_inc_ref(v_task_1863_);
lean_dec_ref(v_val_1853_);
v___x_1864_ = lean_box(v_sync_1858_);
lean_inc_ref(v_a_1860_);
v___f_1865_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0___boxed), 10, 8);
lean_closure_set(v___f_1865_, 0, v_oldResult_1861_);
lean_closure_set(v___f_1865_, 1, v_stx_1854_);
lean_closure_set(v___f_1865_, 2, v_revCmds_1855_);
lean_closure_set(v___f_1865_, 3, v_newParserState_1856_);
lean_closure_set(v___f_1865_, 4, v_val_1857_);
lean_closure_set(v___f_1865_, 5, v___x_1864_);
lean_closure_set(v___f_1865_, 6, v_val_1859_);
lean_closure_set(v___f_1865_, 7, v_a_1860_);
v___x_1866_ = lean_unsigned_to_nat(0u);
v___x_1867_ = 1;
v___x_1868_ = l_BaseIO_chainTask___redArg(v_task_1863_, v___f_1865_, v___x_1866_, v___x_1867_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1___boxed(lean_object* v_val_1869_, lean_object* v_stx_1870_, lean_object* v_revCmds_1871_, lean_object* v_newParserState_1872_, lean_object* v_val_1873_, lean_object* v_sync_1874_, lean_object* v_val_1875_, lean_object* v_a_1876_, lean_object* v_oldResult_1877_, lean_object* v___y_1878_){
_start:
{
uint8_t v_sync_boxed_1879_; lean_object* v_res_1880_; 
v_sync_boxed_1879_ = lean_unbox(v_sync_1874_);
v_res_1880_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1(v_val_1869_, v_stx_1870_, v_revCmds_1871_, v_newParserState_1872_, v_val_1873_, v_sync_boxed_1879_, v_val_1875_, v_a_1876_, v_oldResult_1877_);
lean_dec_ref(v_a_1876_);
return v_res_1880_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2(void){
_start:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1888_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__1));
v___x_1889_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1890_ = l_Lean_Name_append(v___x_1889_, v___x_1888_);
return v___x_1890_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3(void){
_start:
{
lean_object* v___x_1891_; lean_object* v___x_1892_; 
v___x_1891_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_1892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1892_, 0, v___x_1891_);
return v___x_1892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(lean_object* v___x_1894_, lean_object* v_val_1895_, lean_object* v_fst_1896_, lean_object* v_revCmds_1897_, lean_object* v_fst_1898_, uint8_t v_val_1899_, lean_object* v_a_1900_, lean_object* v_snd_1901_, lean_object* v___x_1902_, uint8_t v___x_1903_, lean_object* v_fst_1904_, lean_object* v_val_1905_, lean_object* v_val_1906_, lean_object* v___x_1907_, lean_object* v___f_1908_, lean_object* v___f_1909_, lean_object* v___f_1910_, lean_object* v_pos_1911_, lean_object* v_cmdState_1912_, lean_object* v_val_1913_, lean_object* v___x_1914_, lean_object* v_opts_1915_, lean_object* v___x_1916_, lean_object* v_snd_1917_, lean_object* v_prom_1918_, lean_object* v_old_x3f_1919_, lean_object* v_parseCancelTk_1920_, lean_object* v_next_x3f_1921_){
_start:
{
lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v_snapshotTasks_1929_; lean_object* v_traceTask_1930_; lean_object* v___y_1941_; lean_object* v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1944_; lean_object* v___y_1945_; lean_object* v___y_1946_; size_t v___y_1952_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v___y_1963_; lean_object* v___y_1964_; lean_object* v___y_1965_; lean_object* v___y_1966_; lean_object* v___y_1967_; lean_object* v___y_1968_; lean_object* v_env_1969_; lean_object* v_messages_1970_; lean_object* v_scopes_1971_; lean_object* v_infoState_1972_; lean_object* v_traceState_1973_; lean_object* v_snapshotTasks_1974_; lean_object* v_codeQualityEntryTasks_1975_; lean_object* v___y_1976_; lean_object* v___y_1977_; lean_object* v___y_1978_; lean_object* v___y_1979_; lean_object* v___y_1980_; lean_object* v_reportedCmdState_1981_; size_t v___y_2016_; lean_object* v___y_2017_; lean_object* v___y_2018_; lean_object* v___y_2019_; lean_object* v___y_2020_; lean_object* v___y_2021_; lean_object* v___y_2022_; lean_object* v___y_2023_; lean_object* v___y_2024_; lean_object* v___y_2025_; lean_object* v___y_2026_; lean_object* v___y_2027_; lean_object* v___y_2028_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2031_; lean_object* v___y_2032_; lean_object* v___y_2033_; lean_object* v___y_2034_; lean_object* v___y_2035_; lean_object* v___y_2036_; lean_object* v___y_2037_; lean_object* v_reportedCmdState_2038_; size_t v___y_2047_; lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v___y_2050_; lean_object* v___y_2051_; lean_object* v___y_2052_; lean_object* v___y_2053_; lean_object* v___y_2054_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; lean_object* v___y_2059_; lean_object* v___y_2060_; lean_object* v___y_2061_; lean_object* v___y_2062_; lean_object* v___y_2096_; 
if (!lean_is_scalar(v_next_x3f_1921_))
{
lean_object* v_toProcessingContext_2150_; lean_object* v_val_2151_; lean_object* v_pos_2152_; lean_object* v_endPos_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
v_toProcessingContext_2150_ = lean_ctor_get(v_a_1900_, 0);
v_val_2151_ = lean_ctor_get(v_next_x3f_1921_, 0);
v_pos_2152_ = lean_ctor_get(v_fst_1898_, 0);
v_endPos_2153_ = lean_ctor_get(v_toProcessingContext_2150_, 3);
v___x_2154_ = lean_box(0);
lean_inc(v_endPos_2153_);
lean_inc(v_pos_2152_);
v___x_2155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2155_, 0, v_pos_2152_);
lean_ctor_set(v___x_2155_, 1, v_endPos_2153_);
v___x_2156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
v___x_2157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2157_, 0, v_parseCancelTk_1920_);
v___x_2158_ = l_IO_Promise_result_x21___redArg(v_val_2151_);
v___x_2159_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2154_);
lean_ctor_set(v___x_2159_, 1, v___x_2156_);
lean_ctor_set(v___x_2159_, 2, v___x_2157_);
lean_ctor_set(v___x_2159_, 3, v___x_2158_);
v___x_2160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2160_, 0, v___x_2159_);
v___y_2096_ = v___x_2160_;
goto v___jp_2095_;
}
else
{
lean_object* v___x_2149_; 
lean_dec_ref(v_parseCancelTk_1920_);
v___x_2149_ = lean_box(0);
v___y_2096_ = v___x_2149_;
goto v___jp_2095_;
}
v___jp_1923_:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; 
v___x_1931_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1931_, 0, v___y_1924_);
lean_ctor_set(v___x_1931_, 1, v___x_1894_);
lean_ctor_set(v___x_1931_, 2, v___y_1926_);
lean_ctor_set(v___x_1931_, 3, v_traceTask_1930_);
v___x_1932_ = lean_array_push(v_snapshotTasks_1929_, v___x_1931_);
v___x_1933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1933_, 0, v___y_1927_);
lean_ctor_set(v___x_1933_, 1, v___x_1932_);
v___x_1934_ = lean_io_promise_resolve(v___x_1933_, v_val_1895_);
if (lean_obj_tag(v_next_x3f_1921_) == 1)
{
lean_object* v_val_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; 
v_val_1935_ = lean_ctor_get(v_next_x3f_1921_, 0);
lean_inc(v_val_1935_);
lean_dec_ref_known(v_next_x3f_1921_, 1);
v___x_1936_ = lean_box(0);
v___x_1937_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1937_, 0, v_fst_1896_);
lean_ctor_set(v___x_1937_, 1, v_revCmds_1897_);
v___x_1938_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_1936_, v_fst_1898_, v___y_1928_, v_val_1935_, v_val_1899_, v___y_1925_, v___x_1937_, v_a_1900_);
return v___x_1938_;
}
else
{
lean_object* v___x_1939_; 
lean_dec_ref(v___y_1928_);
lean_dec_ref(v___y_1925_);
lean_dec(v_next_x3f_1921_);
lean_dec_ref(v_fst_1898_);
lean_dec(v_revCmds_1897_);
lean_dec(v_fst_1896_);
v___x_1939_ = lean_box(0);
return v___x_1939_;
}
}
v___jp_1940_:
{
lean_object* v_snapshotTasks_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; 
v_snapshotTasks_1947_ = lean_ctor_get(v___y_1946_, 10);
lean_inc_ref(v_snapshotTasks_1947_);
v___x_1948_ = lean_mk_empty_array_with_capacity(v___y_1942_);
lean_dec(v___y_1942_);
lean_inc_ref(v___y_1945_);
v___x_1949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1949_, 0, v___y_1945_);
lean_ctor_set(v___x_1949_, 1, v___x_1948_);
v___x_1950_ = lean_task_pure(v___x_1949_);
v___y_1924_ = v___y_1941_;
v___y_1925_ = v___y_1943_;
v___y_1926_ = v___y_1944_;
v___y_1927_ = v___y_1945_;
v___y_1928_ = v___y_1946_;
v_snapshotTasks_1929_ = v_snapshotTasks_1947_;
v_traceTask_1930_ = v___x_1950_;
goto v___jp_1923_;
}
v___jp_1951_:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v_opts_1991_; uint8_t v_hasTrace_1992_; 
v___x_1982_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_messages_1970_);
v___x_1983_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1983_, 0, v___y_1966_);
lean_ctor_set(v___x_1983_, 1, v___x_1982_);
lean_ctor_set(v___x_1983_, 2, v___y_1976_);
lean_ctor_set(v___x_1983_, 3, v_traceState_1973_);
lean_ctor_set_uint8(v___x_1983_, sizeof(void*)*4, v_val_1899_);
v___x_1984_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1983_);
lean_ctor_set(v___x_1984_, 1, v_reportedCmdState_1981_);
lean_ctor_set(v___x_1984_, 2, v_codeQualityEntryTasks_1975_);
v___x_1985_ = lean_io_promise_resolve(v___x_1984_, v_val_1906_);
v___x_1986_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_1972_);
lean_inc(v___y_1979_);
v___x_1987_ = l_BaseIO_chainTask___redArg(v___x_1986_, v___y_1962_, v___y_1979_, v___x_1903_);
v___x_1988_ = l_Lean_inheritedTraceOptions;
v___x_1989_ = lean_st_ref_get(v___x_1988_);
v___x_1990_ = l_List_head_x21___redArg(v___x_1907_, v_scopes_1971_);
lean_dec(v_scopes_1971_);
lean_dec_ref(v___x_1907_);
v_opts_1991_ = lean_ctor_get(v___x_1990_, 1);
lean_inc_ref(v_opts_1991_);
lean_dec(v___x_1990_);
v_hasTrace_1992_ = lean_ctor_get_uint8(v_opts_1991_, sizeof(void*)*1);
if (v_hasTrace_1992_ == 0)
{
lean_dec_ref(v_opts_1991_);
lean_dec(v___x_1989_);
lean_dec(v___y_1980_);
lean_dec_ref(v___y_1978_);
lean_dec_ref(v___y_1977_);
lean_dec_ref(v_snapshotTasks_1974_);
lean_dec_ref(v_env_1969_);
lean_dec_ref(v___y_1963_);
lean_dec(v___y_1961_);
lean_dec(v___y_1959_);
lean_dec(v___y_1958_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
lean_dec(v___y_1953_);
lean_dec(v_pos_1911_);
lean_dec_ref(v___f_1910_);
lean_dec_ref(v___f_1909_);
lean_dec_ref(v___f_1908_);
lean_dec(v___x_1902_);
v___y_1941_ = v___y_1960_;
v___y_1942_ = v___y_1979_;
v___y_1943_ = v___y_1964_;
v___y_1944_ = v___y_1965_;
v___y_1945_ = v___y_1967_;
v___y_1946_ = v___y_1968_;
goto v___jp_1940_;
}
else
{
lean_object* v___x_1993_; uint8_t v___x_1994_; 
v___x_1993_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2);
v___x_1994_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1989_, v_opts_1991_, v___x_1993_);
lean_dec(v___x_1989_);
if (v___x_1994_ == 0)
{
lean_dec_ref(v_opts_1991_);
lean_dec(v___y_1980_);
lean_dec_ref(v___y_1978_);
lean_dec_ref(v___y_1977_);
lean_dec_ref(v_snapshotTasks_1974_);
lean_dec_ref(v_env_1969_);
lean_dec_ref(v___y_1963_);
lean_dec(v___y_1961_);
lean_dec(v___y_1959_);
lean_dec(v___y_1958_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
lean_dec(v___y_1953_);
lean_dec(v_pos_1911_);
lean_dec_ref(v___f_1910_);
lean_dec_ref(v___f_1909_);
lean_dec_ref(v___f_1908_);
lean_dec(v___x_1902_);
v___y_1941_ = v___y_1960_;
v___y_1942_ = v___y_1979_;
v___y_1943_ = v___y_1964_;
v___y_1944_ = v___y_1965_;
v___y_1945_ = v___y_1967_;
v___y_1946_ = v___y_1968_;
goto v___jp_1940_;
}
else
{
lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___f_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; 
lean_inc_n(v___y_1979_, 3);
v___x_1995_ = lean_task_map(v___f_1908_, v___y_1977_, v___y_1979_, v___x_1903_);
lean_inc_n(v___y_1965_, 3);
lean_inc_n(v___y_1961_, 2);
lean_inc_n(v___y_1980_, 2);
v___x_1996_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1996_, 0, v___y_1980_);
lean_ctor_set(v___x_1996_, 1, v___y_1961_);
lean_ctor_set(v___x_1996_, 2, v___y_1965_);
lean_ctor_set(v___x_1996_, 3, v___x_1995_);
v___x_1997_ = lean_task_map(v___f_1909_, v___y_1963_, v___y_1979_, v___x_1903_);
v___x_1998_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1998_, 0, v___y_1980_);
lean_ctor_set(v___x_1998_, 1, v___y_1961_);
lean_ctor_set(v___x_1998_, 2, v___y_1965_);
lean_ctor_set(v___x_1998_, 3, v___x_1997_);
v___x_1999_ = lean_task_map(v___f_1910_, v___y_1978_, v___y_1979_, v___x_1903_);
v___x_2000_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2000_, 0, v___y_1980_);
lean_ctor_set(v___x_2000_, 1, v___y_1961_);
lean_ctor_set(v___x_2000_, 2, v___y_1965_);
lean_ctor_set(v___x_2000_, 3, v___x_1999_);
v___x_2001_ = lean_unsigned_to_nat(3u);
v___x_2002_ = lean_mk_empty_array_with_capacity(v___x_2001_);
v___x_2003_ = lean_array_push(v___x_2002_, v___x_1996_);
v___x_2004_ = lean_array_push(v___x_2003_, v___x_1998_);
v___x_2005_ = lean_array_push(v___x_2004_, v___x_2000_);
v___x_2006_ = l_Array_append___redArg(v___x_2005_, v_snapshotTasks_1974_);
lean_inc_ref(v___y_1967_);
v___x_2007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2007_, 0, v___y_1967_);
lean_ctor_set(v___x_2007_, 1, v___x_2006_);
v___x_2008_ = lean_box_usize(v___y_1952_);
v___x_2009_ = lean_box(v___x_1903_);
v___x_2010_ = lean_box(v_val_1899_);
v___x_2011_ = lean_box(v___x_1994_);
lean_inc_ref(v___x_2007_);
lean_inc_ref(v___y_1954_);
lean_inc_ref(v_a_1900_);
v___f_2012_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed), 20, 18);
lean_closure_set(v___f_2012_, 0, v_a_1900_);
lean_closure_set(v___f_2012_, 1, v_opts_1991_);
lean_closure_set(v___f_2012_, 2, v___x_1902_);
lean_closure_set(v___f_2012_, 3, v___y_1953_);
lean_closure_set(v___f_2012_, 4, v___y_1959_);
lean_closure_set(v___f_2012_, 5, v___x_2008_);
lean_closure_set(v___f_2012_, 6, v___x_2009_);
lean_closure_set(v___f_2012_, 7, v_env_1969_);
lean_closure_set(v___f_2012_, 8, v___y_1954_);
lean_closure_set(v___f_2012_, 9, v___x_2007_);
lean_closure_set(v___f_2012_, 10, v_pos_1911_);
lean_closure_set(v___f_2012_, 11, v___x_2010_);
lean_closure_set(v___f_2012_, 12, v___y_1955_);
lean_closure_set(v___f_2012_, 13, v___y_1958_);
lean_closure_set(v___f_2012_, 14, v___y_1957_);
lean_closure_set(v___f_2012_, 15, v___x_1988_);
lean_closure_set(v___f_2012_, 16, v___y_1956_);
lean_closure_set(v___f_2012_, 17, v___x_2011_);
v___x_2013_ = l_Lean_Language_SnapshotTree_waitAll(v___x_2007_);
v___x_2014_ = lean_io_bind_task(v___x_2013_, v___f_2012_, v___y_1979_, v_val_1899_);
v___y_1924_ = v___y_1960_;
v___y_1925_ = v___y_1964_;
v___y_1926_ = v___y_1965_;
v___y_1927_ = v___y_1967_;
v___y_1928_ = v___y_1968_;
v_snapshotTasks_1929_ = v_snapshotTasks_1974_;
v_traceTask_1930_ = v___x_2014_;
goto v___jp_1923_;
}
}
}
v___jp_2015_:
{
lean_object* v_env_2039_; lean_object* v_messages_2040_; lean_object* v_scopes_2041_; lean_object* v_infoState_2042_; lean_object* v_traceState_2043_; lean_object* v_snapshotTasks_2044_; lean_object* v_codeQualityEntryTasks_2045_; 
v_env_2039_ = lean_ctor_get(v___y_2032_, 0);
lean_inc_ref(v_env_2039_);
v_messages_2040_ = lean_ctor_get(v___y_2032_, 1);
lean_inc_ref(v_messages_2040_);
v_scopes_2041_ = lean_ctor_get(v___y_2032_, 2);
lean_inc(v_scopes_2041_);
v_infoState_2042_ = lean_ctor_get(v___y_2032_, 8);
lean_inc_ref(v_infoState_2042_);
v_traceState_2043_ = lean_ctor_get(v___y_2032_, 9);
lean_inc_ref(v_traceState_2043_);
v_snapshotTasks_2044_ = lean_ctor_get(v___y_2032_, 10);
lean_inc_ref(v_snapshotTasks_2044_);
v_codeQualityEntryTasks_2045_ = lean_ctor_get(v___y_2032_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2045_);
v___y_1952_ = v___y_2016_;
v___y_1953_ = v___y_2017_;
v___y_1954_ = v___y_2018_;
v___y_1955_ = v___y_2019_;
v___y_1956_ = v___y_2021_;
v___y_1957_ = v___y_2020_;
v___y_1958_ = v___y_2022_;
v___y_1959_ = v___y_2023_;
v___y_1960_ = v___y_2024_;
v___y_1961_ = v___y_2025_;
v___y_1962_ = v___y_2026_;
v___y_1963_ = v___y_2027_;
v___y_1964_ = v___y_2028_;
v___y_1965_ = v___y_2029_;
v___y_1966_ = v___y_2030_;
v___y_1967_ = v___y_2031_;
v___y_1968_ = v___y_2032_;
v_env_1969_ = v_env_2039_;
v_messages_1970_ = v_messages_2040_;
v_scopes_1971_ = v_scopes_2041_;
v_infoState_1972_ = v_infoState_2042_;
v_traceState_1973_ = v_traceState_2043_;
v_snapshotTasks_1974_ = v_snapshotTasks_2044_;
v_codeQualityEntryTasks_1975_ = v_codeQualityEntryTasks_2045_;
v___y_1976_ = v___y_2033_;
v___y_1977_ = v___y_2034_;
v___y_1978_ = v___y_2035_;
v___y_1979_ = v___y_2036_;
v___y_1980_ = v___y_2037_;
v_reportedCmdState_1981_ = v_reportedCmdState_2038_;
goto v___jp_1951_;
}
v___jp_2046_:
{
lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___f_2067_; uint8_t v___x_2068_; 
v___x_2063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2063_, 0, v___y_2062_);
lean_ctor_set(v___x_2063_, 1, v_val_1905_);
lean_inc_ref(v___y_2050_);
lean_inc_n(v_pos_1911_, 2);
lean_inc(v_revCmds_1897_);
lean_inc(v_fst_1896_);
v___x_2064_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_fst_1896_, v_revCmds_1897_, v_cmdState_1912_, v_pos_1911_, v___x_2063_, v___y_2050_, v_a_1900_);
v___x_2065_ = lean_box(v_val_1899_);
v___x_2066_ = lean_box(v___x_1903_);
lean_inc(v___y_2049_);
lean_inc_ref(v_a_1900_);
lean_inc_ref(v___x_1907_);
lean_inc_ref(v___x_2064_);
lean_inc_ref(v___y_2052_);
lean_inc_ref(v___y_2053_);
v___f_2067_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed), 13, 11);
lean_closure_set(v___f_2067_, 0, v___y_2053_);
lean_closure_set(v___f_2067_, 1, v___y_2052_);
lean_closure_set(v___f_2067_, 2, v___x_2065_);
lean_closure_set(v___f_2067_, 3, v_val_1913_);
lean_closure_set(v___f_2067_, 4, v___x_2064_);
lean_closure_set(v___f_2067_, 5, v___x_1907_);
lean_closure_set(v___f_2067_, 6, v___x_2066_);
lean_closure_set(v___f_2067_, 7, v_a_1900_);
lean_closure_set(v___f_2067_, 8, v_pos_1911_);
lean_closure_set(v___f_2067_, 9, v___y_2049_);
lean_closure_set(v___f_2067_, 10, v___x_1914_);
v___x_2068_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1915_, v___x_1916_);
if (v___x_2068_ == 0)
{
lean_inc_ref(v___x_2064_);
lean_inc(v___y_2056_);
lean_inc(v___y_2055_);
lean_inc_ref(v___y_2054_);
lean_inc_ref(v___y_2053_);
lean_inc(v___y_2049_);
v___y_2016_ = v___y_2047_;
v___y_2017_ = v___y_2049_;
v___y_2018_ = v___y_2052_;
v___y_2019_ = v___y_2053_;
v___y_2020_ = v___y_2054_;
v___y_2021_ = v___y_2055_;
v___y_2022_ = v___y_2056_;
v___y_2023_ = v___y_2057_;
v___y_2024_ = v___y_2059_;
v___y_2025_ = v___y_2058_;
v___y_2026_ = v___f_2067_;
v___y_2027_ = v___y_2060_;
v___y_2028_ = v___y_2050_;
v___y_2029_ = v___y_2055_;
v___y_2030_ = v___y_2053_;
v___y_2031_ = v___y_2054_;
v___y_2032_ = v___x_2064_;
v___y_2033_ = v___y_2056_;
v___y_2034_ = v___y_2051_;
v___y_2035_ = v___y_2061_;
v___y_2036_ = v___y_2049_;
v___y_2037_ = v___y_2048_;
v_reportedCmdState_2038_ = v___x_2064_;
goto v___jp_2015_;
}
else
{
uint8_t v___x_2069_; 
lean_inc(v_fst_1896_);
v___x_2069_ = l_Lean_Parser_isTerminalCommand(v_fst_1896_);
if (v___x_2069_ == 0)
{
lean_object* v_env_2070_; lean_object* v_messages_2071_; lean_object* v_scopes_2072_; lean_object* v_infoState_2073_; lean_object* v_traceState_2074_; lean_object* v_snapshotTasks_2075_; lean_object* v_codeQualityEntryTasks_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v_env_2070_ = lean_ctor_get(v___x_2064_, 0);
lean_inc_ref_n(v_env_2070_, 2);
v_messages_2071_ = lean_ctor_get(v___x_2064_, 1);
lean_inc_ref(v_messages_2071_);
v_scopes_2072_ = lean_ctor_get(v___x_2064_, 2);
lean_inc(v_scopes_2072_);
v_infoState_2073_ = lean_ctor_get(v___x_2064_, 8);
lean_inc_ref(v_infoState_2073_);
v_traceState_2074_ = lean_ctor_get(v___x_2064_, 9);
lean_inc_ref(v_traceState_2074_);
v_snapshotTasks_2075_ = lean_ctor_get(v___x_2064_, 10);
lean_inc_ref(v_snapshotTasks_2075_);
v_codeQualityEntryTasks_2076_ = lean_ctor_get(v___x_2064_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2076_);
v___x_2077_ = lean_mk_empty_array_with_capacity(v___y_2057_);
lean_inc_ref(v___x_2077_);
v___x_2078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2077_);
lean_inc_n(v___y_2049_, 4);
v___x_2079_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2079_, 0, v___x_2078_);
lean_ctor_set(v___x_2079_, 1, v___x_2077_);
lean_ctor_set(v___x_2079_, 2, v___y_2049_);
lean_ctor_set(v___x_2079_, 3, v___y_2049_);
lean_ctor_set_usize(v___x_2079_, 4, v___y_2047_);
v___x_2080_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_2079_, 2);
v___x_2081_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2081_, 0, v___x_2079_);
lean_ctor_set(v___x_2081_, 1, v___x_2079_);
lean_ctor_set(v___x_2081_, 2, v___x_2080_);
v___x_2082_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2083_ = l_Lean_Options_empty;
v___x_2084_ = lean_box(0);
v___x_2085_ = lean_mk_empty_array_with_capacity(v___y_2049_);
lean_inc_ref_n(v___x_2085_, 3);
lean_inc_n(v___x_1902_, 2);
v___x_2086_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v___x_2086_, 0, v___x_2082_);
lean_ctor_set(v___x_2086_, 1, v___x_2083_);
lean_ctor_set(v___x_2086_, 2, v___x_1902_);
lean_ctor_set(v___x_2086_, 3, v___x_2084_);
lean_ctor_set(v___x_2086_, 4, v___x_2084_);
lean_ctor_set(v___x_2086_, 5, v___x_2085_);
lean_ctor_set(v___x_2086_, 6, v___x_2085_);
lean_ctor_set(v___x_2086_, 7, v___x_2084_);
lean_ctor_set(v___x_2086_, 8, v___x_2084_);
lean_ctor_set(v___x_2086_, 9, v___x_2084_);
lean_ctor_set_uint8(v___x_2086_, sizeof(void*)*10, v_val_1899_);
lean_ctor_set_uint8(v___x_2086_, sizeof(void*)*10 + 1, v_val_1899_);
lean_ctor_set_uint8(v___x_2086_, sizeof(void*)*10 + 2, v_val_1899_);
v___x_2087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2086_);
lean_ctor_set(v___x_2087_, 1, v___x_2084_);
v___x_2088_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_2089_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
v___x_2090_ = l_Lean_DeclNameGenerator_ofPrefix(v___x_1902_);
v___x_2091_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2092_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
lean_ctor_set(v___x_2092_, 2, v___x_2079_);
lean_ctor_set_uint8(v___x_2092_, sizeof(void*)*3, v___x_1903_);
v___x_2093_ = lean_box(0);
lean_inc_ref(v___y_2052_);
v___x_2094_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2094_, 0, v_env_2070_);
lean_ctor_set(v___x_2094_, 1, v___x_2081_);
lean_ctor_set(v___x_2094_, 2, v___x_2087_);
lean_ctor_set(v___x_2094_, 3, v___x_2080_);
lean_ctor_set(v___x_2094_, 4, v___x_2088_);
lean_ctor_set(v___x_2094_, 5, v___y_2049_);
lean_ctor_set(v___x_2094_, 6, v___x_2089_);
lean_ctor_set(v___x_2094_, 7, v___x_2090_);
lean_ctor_set(v___x_2094_, 8, v___x_2092_);
lean_ctor_set(v___x_2094_, 9, v___y_2052_);
lean_ctor_set(v___x_2094_, 10, v___x_2085_);
lean_ctor_set(v___x_2094_, 11, v___x_2093_);
lean_ctor_set(v___x_2094_, 12, v___x_2085_);
lean_inc(v___y_2056_);
lean_inc_ref(v___y_2054_);
lean_inc(v___y_2055_);
lean_inc_ref(v___y_2053_);
v___y_1952_ = v___y_2047_;
v___y_1953_ = v___y_2049_;
v___y_1954_ = v___y_2052_;
v___y_1955_ = v___y_2053_;
v___y_1956_ = v___y_2055_;
v___y_1957_ = v___y_2054_;
v___y_1958_ = v___y_2056_;
v___y_1959_ = v___y_2057_;
v___y_1960_ = v___y_2059_;
v___y_1961_ = v___y_2058_;
v___y_1962_ = v___f_2067_;
v___y_1963_ = v___y_2060_;
v___y_1964_ = v___y_2050_;
v___y_1965_ = v___y_2055_;
v___y_1966_ = v___y_2053_;
v___y_1967_ = v___y_2054_;
v___y_1968_ = v___x_2064_;
v_env_1969_ = v_env_2070_;
v_messages_1970_ = v_messages_2071_;
v_scopes_1971_ = v_scopes_2072_;
v_infoState_1972_ = v_infoState_2073_;
v_traceState_1973_ = v_traceState_2074_;
v_snapshotTasks_1974_ = v_snapshotTasks_2075_;
v_codeQualityEntryTasks_1975_ = v_codeQualityEntryTasks_2076_;
v___y_1976_ = v___y_2056_;
v___y_1977_ = v___y_2051_;
v___y_1978_ = v___y_2061_;
v___y_1979_ = v___y_2049_;
v___y_1980_ = v___y_2048_;
v_reportedCmdState_1981_ = v___x_2094_;
goto v___jp_1951_;
}
else
{
lean_inc_ref(v___x_2064_);
lean_inc(v___y_2056_);
lean_inc(v___y_2055_);
lean_inc_ref(v___y_2054_);
lean_inc_ref(v___y_2053_);
lean_inc(v___y_2049_);
v___y_2016_ = v___y_2047_;
v___y_2017_ = v___y_2049_;
v___y_2018_ = v___y_2052_;
v___y_2019_ = v___y_2053_;
v___y_2020_ = v___y_2054_;
v___y_2021_ = v___y_2055_;
v___y_2022_ = v___y_2056_;
v___y_2023_ = v___y_2057_;
v___y_2024_ = v___y_2059_;
v___y_2025_ = v___y_2058_;
v___y_2026_ = v___f_2067_;
v___y_2027_ = v___y_2060_;
v___y_2028_ = v___y_2050_;
v___y_2029_ = v___y_2055_;
v___y_2030_ = v___y_2053_;
v___y_2031_ = v___y_2054_;
v___y_2032_ = v___x_2064_;
v___y_2033_ = v___y_2056_;
v___y_2034_ = v___y_2051_;
v___y_2035_ = v___y_2061_;
v___y_2036_ = v___y_2049_;
v___y_2037_ = v___y_2048_;
v_reportedCmdState_2038_ = v___x_2064_;
goto v___jp_2015_;
}
}
}
v___jp_2095_:
{
lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; size_t v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; 
v___x_2097_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_1901_);
v___x_2098_ = l_IO_CancelToken_new();
v___x_2099_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
lean_inc(v___x_1902_);
v___x_2100_ = l_Lean_Name_str___override(v___x_1902_, v___x_2099_);
v___x_2101_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2102_ = l_Lean_Name_str___override(v___x_2100_, v___x_2101_);
v___x_2103_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2104_ = l_Lean_Name_str___override(v___x_2102_, v___x_2103_);
v___x_2105_ = l_Lean_Name_str___override(v___x_2104_, v___x_2101_);
v___x_2106_ = lean_unsigned_to_nat(0u);
v___x_2107_ = l_Lean_Name_num___override(v___x_2105_, v___x_2106_);
v___x_2108_ = l_Lean_Name_str___override(v___x_2107_, v___x_2101_);
v___x_2109_ = l_Lean_Name_str___override(v___x_2108_, v___x_2103_);
v___x_2110_ = l_Lean_Name_str___override(v___x_2109_, v___x_2101_);
v___x_2111_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2112_ = l_Lean_Name_str___override(v___x_2110_, v___x_2111_);
v___x_2113_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2114_ = l_Lean_Name_str___override(v___x_2112_, v___x_2113_);
v___x_2115_ = l_Lean_Name_toString(v___x_2114_, v___x_1903_);
v___x_2116_ = lean_box(0);
v___x_2117_ = lean_unsigned_to_nat(32u);
v___x_2118_ = ((size_t)5ULL);
v___x_2119_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
lean_inc_ref_n(v___x_2115_, 2);
v___x_2120_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2120_, 0, v___x_2115_);
lean_ctor_set(v___x_2120_, 1, v___x_2097_);
lean_ctor_set(v___x_2120_, 2, v___x_2116_);
lean_ctor_set(v___x_2120_, 3, v___x_2119_);
lean_ctor_set_uint8(v___x_2120_, sizeof(void*)*4, v_val_1899_);
v___x_2121_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2122_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2122_, 0, v___x_2115_);
lean_ctor_set(v___x_2122_, 1, v___x_2121_);
lean_ctor_set(v___x_2122_, 2, v___x_2116_);
lean_ctor_set(v___x_2122_, 3, v___x_2119_);
lean_ctor_set_uint8(v___x_2122_, sizeof(void*)*4, v_val_1899_);
lean_inc(v_fst_1904_);
v___x_2123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2123_, 0, v_fst_1904_);
v___x_2124_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2123_);
lean_inc_ref(v___x_2098_);
v___x_2125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2098_);
v___x_2126_ = l_IO_Promise_result_x21___redArg(v_val_1905_);
lean_inc_ref(v___x_2126_);
lean_inc(v___x_2124_);
lean_inc_ref_n(v___x_2123_, 3);
v___x_2127_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2123_);
lean_ctor_set(v___x_2127_, 1, v___x_2124_);
lean_ctor_set(v___x_2127_, 2, v___x_2125_);
lean_ctor_set(v___x_2127_, 3, v___x_2126_);
v___x_2128_ = l_IO_Promise_result_x21___redArg(v_val_1906_);
lean_inc_ref(v___x_2128_);
lean_inc_n(v___x_1894_, 3);
v___x_2129_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2123_);
lean_ctor_set(v___x_2129_, 1, v___x_1894_);
lean_ctor_set(v___x_2129_, 2, v___x_2116_);
lean_ctor_set(v___x_2129_, 3, v___x_2128_);
v___x_2130_ = l_IO_Promise_result_x21___redArg(v_val_1913_);
lean_inc_ref(v___x_2130_);
v___x_2131_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2123_);
lean_ctor_set(v___x_2131_, 1, v___x_1894_);
lean_ctor_set(v___x_2131_, 2, v___x_2116_);
lean_ctor_set(v___x_2131_, 3, v___x_2130_);
v___x_2132_ = l_IO_Promise_result_x21___redArg(v_val_1895_);
v___x_2133_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2116_);
lean_ctor_set(v___x_2133_, 1, v___x_1894_);
lean_ctor_set(v___x_2133_, 2, v___x_2116_);
lean_ctor_set(v___x_2133_, 3, v___x_2132_);
lean_inc_ref(v___x_2122_);
v___x_2134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2134_, 0, v___x_2122_);
lean_ctor_set(v___x_2134_, 1, v___x_2127_);
lean_ctor_set(v___x_2134_, 2, v___x_2129_);
lean_ctor_set(v___x_2134_, 3, v___x_2131_);
lean_ctor_set(v___x_2134_, 4, v___x_2133_);
v___x_2135_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2120_);
lean_ctor_set(v___x_2135_, 1, v_fst_1904_);
lean_ctor_set(v___x_2135_, 2, v_snd_1917_);
lean_ctor_set(v___x_2135_, 3, v___x_2134_);
lean_ctor_set(v___x_2135_, 4, v___y_2096_);
v___x_2136_ = lean_io_promise_resolve(v___x_2135_, v_prom_1918_);
if (!lean_is_scalar(v_old_x3f_1919_))
{
lean_object* v_val_2137_; lean_object* v___x_2139_; uint8_t v_isShared_2140_; uint8_t v_isSharedCheck_2148_; 
v_val_2137_ = lean_ctor_get(v_old_x3f_1919_, 0);
v_isSharedCheck_2148_ = !lean_is_exclusive(v_old_x3f_1919_);
if (v_isSharedCheck_2148_ == 0)
{
v___x_2139_ = v_old_x3f_1919_;
v_isShared_2140_ = v_isSharedCheck_2148_;
goto v_resetjp_2138_;
}
else
{
lean_inc(v_val_2137_);
lean_dec(v_old_x3f_1919_);
v___x_2139_ = lean_box(0);
v_isShared_2140_ = v_isSharedCheck_2148_;
goto v_resetjp_2138_;
}
v_resetjp_2138_:
{
lean_object* v_elabSnap_2141_; lean_object* v_stx_2142_; lean_object* v_elabSnap_2143_; lean_object* v___x_2144_; lean_object* v___x_2146_; 
v_elabSnap_2141_ = lean_ctor_get(v_val_2137_, 3);
lean_inc_ref(v_elabSnap_2141_);
v_stx_2142_ = lean_ctor_get(v_val_2137_, 1);
lean_inc(v_stx_2142_);
lean_dec(v_val_2137_);
v_elabSnap_2143_ = lean_ctor_get(v_elabSnap_2141_, 1);
lean_inc_ref(v_elabSnap_2143_);
lean_dec_ref(v_elabSnap_2141_);
v___x_2144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2144_, 0, v_stx_2142_);
lean_ctor_set(v___x_2144_, 1, v_elabSnap_2143_);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 0, v___x_2144_);
v___x_2146_ = v___x_2139_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v___x_2144_);
v___x_2146_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
v___y_2047_ = v___x_2118_;
v___y_2048_ = v___x_2123_;
v___y_2049_ = v___x_2106_;
v___y_2050_ = v___x_2098_;
v___y_2051_ = v___x_2126_;
v___y_2052_ = v___x_2119_;
v___y_2053_ = v___x_2115_;
v___y_2054_ = v___x_2122_;
v___y_2055_ = v___x_2116_;
v___y_2056_ = v___x_2116_;
v___y_2057_ = v___x_2117_;
v___y_2058_ = v___x_2124_;
v___y_2059_ = v___x_2116_;
v___y_2060_ = v___x_2128_;
v___y_2061_ = v___x_2130_;
v___y_2062_ = v___x_2146_;
goto v___jp_2046_;
}
}
}
else
{
v___y_2047_ = v___x_2118_;
v___y_2048_ = v___x_2123_;
v___y_2049_ = v___x_2106_;
v___y_2050_ = v___x_2098_;
v___y_2051_ = v___x_2126_;
v___y_2052_ = v___x_2119_;
v___y_2053_ = v___x_2115_;
v___y_2054_ = v___x_2122_;
v___y_2055_ = v___x_2116_;
v___y_2056_ = v___x_2116_;
v___y_2057_ = v___x_2117_;
v___y_2058_ = v___x_2124_;
v___y_2059_ = v___x_2116_;
v___y_2060_ = v___x_2128_;
v___y_2061_ = v___x_2130_;
v___y_2062_ = v___x_2116_;
goto v___jp_2046_;
}
}
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3(void){
_start:
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2161_ = l_Lean_Language_instInhabitedDynamicSnapshot;
v___x_2162_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2161_);
return v___x_2162_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5(void){
_start:
{
lean_object* v___x_2165_; lean_object* v___x_2166_; 
v___x_2165_ = l_Lean_Language_instInhabitedSnapshotTree_default;
v___x_2166_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2165_);
return v___x_2166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8(lean_object* v_fst_2167_, lean_object* v_revCmds_2168_, lean_object* v_fst_2169_, uint8_t v_val_2170_, lean_object* v_a_2171_, lean_object* v_snd_2172_, lean_object* v___x_2173_, uint8_t v___x_2174_, lean_object* v___x_2175_, lean_object* v___f_2176_, lean_object* v___f_2177_, lean_object* v___f_2178_, lean_object* v_pos_2179_, lean_object* v_cmdState_2180_, lean_object* v___x_2181_, lean_object* v_opts_2182_, lean_object* v_prom_2183_, lean_object* v_old_x3f_2184_, lean_object* v_parseCancelTk_2185_){
_start:
{
lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___y_2192_; lean_object* v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2195_; lean_object* v___y_2196_; lean_object* v___y_2197_; lean_object* v___y_2198_; lean_object* v_snapshotTasks_2199_; lean_object* v_traceTask_2200_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2213_; lean_object* v___y_2214_; lean_object* v___y_2215_; lean_object* v___y_2216_; lean_object* v___y_2217_; lean_object* v___y_2218_; lean_object* v___y_2224_; size_t v___y_2225_; lean_object* v___y_2226_; lean_object* v___y_2227_; lean_object* v___y_2228_; lean_object* v___y_2229_; lean_object* v___y_2230_; lean_object* v___y_2231_; lean_object* v___y_2232_; lean_object* v___y_2233_; lean_object* v___y_2234_; lean_object* v___y_2235_; lean_object* v___y_2236_; lean_object* v___y_2237_; lean_object* v_env_2238_; lean_object* v_messages_2239_; lean_object* v_scopes_2240_; lean_object* v_infoState_2241_; lean_object* v_traceState_2242_; lean_object* v_snapshotTasks_2243_; lean_object* v_codeQualityEntryTasks_2244_; lean_object* v___y_2245_; lean_object* v___y_2246_; lean_object* v___y_2247_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; lean_object* v___y_2252_; lean_object* v___y_2253_; lean_object* v___y_2254_; lean_object* v_reportedCmdState_2255_; size_t v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2294_; lean_object* v___y_2295_; lean_object* v___y_2296_; lean_object* v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v_reportedCmdState_2314_; lean_object* v___x_2322_; size_t v___y_2324_; lean_object* v___y_2325_; lean_object* v___y_2326_; lean_object* v___y_2327_; lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v___y_2336_; lean_object* v___y_2337_; lean_object* v___y_2338_; lean_object* v___y_2339_; lean_object* v___y_2340_; lean_object* v___y_2341_; lean_object* v___y_2375_; lean_object* v___y_2376_; lean_object* v___y_2377_; lean_object* v___y_2378_; lean_object* v___y_2379_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v_fst_2453_; lean_object* v_snd_2454_; uint8_t v___x_2466_; 
v___x_2187_ = lean_io_promise_new();
v___x_2188_ = lean_io_promise_new();
v___x_2189_ = lean_io_promise_new();
v___x_2190_ = lean_io_promise_new();
v___x_2322_ = l_Lean_internal_cmdlineSnapshots;
v___x_2466_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2182_, v___x_2322_);
if (v___x_2466_ == 0)
{
lean_inc_ref(v_fst_2169_);
lean_inc(v_fst_2167_);
v_fst_2453_ = v_fst_2167_;
v_snd_2454_ = v_fst_2169_;
goto v___jp_2452_;
}
else
{
uint8_t v___x_2467_; 
lean_inc(v_fst_2167_);
v___x_2467_ = l_Lean_Parser_isTerminalCommand(v_fst_2167_);
if (v___x_2467_ == 0)
{
lean_object* v___x_2468_; lean_object* v___x_2469_; 
v___x_2468_ = lean_box(0);
v___x_2469_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v_fst_2453_ = v___x_2468_;
v_snd_2454_ = v___x_2469_;
goto v___jp_2452_;
}
else
{
lean_inc_ref(v_fst_2169_);
lean_inc(v_fst_2167_);
v_fst_2453_ = v_fst_2167_;
v_snd_2454_ = v_fst_2169_;
goto v___jp_2452_;
}
}
v___jp_2191_:
{
lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2201_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2201_, 0, v___y_2192_);
lean_ctor_set(v___x_2201_, 1, v___y_2193_);
lean_ctor_set(v___x_2201_, 2, v___y_2196_);
lean_ctor_set(v___x_2201_, 3, v_traceTask_2200_);
v___x_2202_ = lean_array_push(v_snapshotTasks_2199_, v___x_2201_);
v___x_2203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2203_, 0, v___y_2194_);
lean_ctor_set(v___x_2203_, 1, v___x_2202_);
v___x_2204_ = lean_io_promise_resolve(v___x_2203_, v___x_2190_);
lean_dec(v___x_2190_);
if (lean_obj_tag(v___y_2195_) == 1)
{
lean_object* v_val_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v_val_2205_ = lean_ctor_get(v___y_2195_, 0);
lean_inc(v_val_2205_);
lean_dec_ref_known(v___y_2195_, 1);
v___x_2206_ = lean_box(0);
v___x_2207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2207_, 0, v_fst_2167_);
lean_ctor_set(v___x_2207_, 1, v_revCmds_2168_);
v___x_2208_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2206_, v_fst_2169_, v___y_2198_, v_val_2205_, v_val_2170_, v___y_2197_, v___x_2207_, v_a_2171_);
return v___x_2208_;
}
else
{
lean_object* v___x_2209_; 
lean_dec_ref(v___y_2198_);
lean_dec_ref(v___y_2197_);
lean_dec(v___y_2195_);
lean_dec_ref(v_fst_2169_);
lean_dec(v_revCmds_2168_);
lean_dec(v_fst_2167_);
v___x_2209_ = lean_box(0);
return v___x_2209_;
}
}
v___jp_2210_:
{
lean_object* v_snapshotTasks_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v_snapshotTasks_2219_ = lean_ctor_get(v___y_2217_, 10);
lean_inc_ref(v_snapshotTasks_2219_);
v___x_2220_ = lean_mk_empty_array_with_capacity(v___y_2211_);
lean_dec(v___y_2211_);
lean_inc_ref(v___y_2214_);
v___x_2221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2221_, 0, v___y_2214_);
lean_ctor_set(v___x_2221_, 1, v___x_2220_);
v___x_2222_ = lean_task_pure(v___x_2221_);
v___y_2192_ = v___y_2212_;
v___y_2193_ = v___y_2213_;
v___y_2194_ = v___y_2214_;
v___y_2195_ = v___y_2216_;
v___y_2196_ = v___y_2215_;
v___y_2197_ = v___y_2218_;
v___y_2198_ = v___y_2217_;
v_snapshotTasks_2199_ = v_snapshotTasks_2219_;
v_traceTask_2200_ = v___x_2222_;
goto v___jp_2191_;
}
v___jp_2223_:
{
lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v_opts_2265_; uint8_t v_hasTrace_2266_; 
v___x_2256_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_messages_2239_);
v___x_2257_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2257_, 0, v___y_2249_);
lean_ctor_set(v___x_2257_, 1, v___x_2256_);
lean_ctor_set(v___x_2257_, 2, v___y_2236_);
lean_ctor_set(v___x_2257_, 3, v_traceState_2242_);
lean_ctor_set_uint8(v___x_2257_, sizeof(void*)*4, v_val_2170_);
v___x_2258_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2257_);
lean_ctor_set(v___x_2258_, 1, v_reportedCmdState_2255_);
lean_ctor_set(v___x_2258_, 2, v_codeQualityEntryTasks_2244_);
v___x_2259_ = lean_io_promise_resolve(v___x_2258_, v___x_2188_);
lean_dec(v___x_2188_);
v___x_2260_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_2241_);
lean_inc(v___y_2247_);
v___x_2261_ = l_BaseIO_chainTask___redArg(v___x_2260_, v___y_2252_, v___y_2247_, v___x_2174_);
v___x_2262_ = l_Lean_inheritedTraceOptions;
v___x_2263_ = lean_st_ref_get(v___x_2262_);
v___x_2264_ = l_List_head_x21___redArg(v___x_2175_, v_scopes_2240_);
lean_dec(v_scopes_2240_);
lean_dec_ref(v___x_2175_);
v_opts_2265_ = lean_ctor_get(v___x_2264_, 1);
lean_inc_ref(v_opts_2265_);
lean_dec(v___x_2264_);
v_hasTrace_2266_ = lean_ctor_get_uint8(v_opts_2265_, sizeof(void*)*1);
if (v_hasTrace_2266_ == 0)
{
lean_dec_ref(v_opts_2265_);
lean_dec(v___x_2263_);
lean_dec_ref(v___y_2248_);
lean_dec_ref(v___y_2246_);
lean_dec_ref(v_snapshotTasks_2243_);
lean_dec_ref(v_env_2238_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v___y_2233_);
lean_dec(v___y_2230_);
lean_dec_ref(v___y_2229_);
lean_dec(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec_ref(v___y_2226_);
lean_dec(v___y_2224_);
lean_dec(v_pos_2179_);
lean_dec_ref(v___f_2178_);
lean_dec_ref(v___f_2177_);
lean_dec_ref(v___f_2176_);
lean_dec(v___x_2173_);
v___y_2211_ = v___y_2247_;
v___y_2212_ = v___y_2232_;
v___y_2213_ = v___y_2250_;
v___y_2214_ = v___y_2251_;
v___y_2215_ = v___y_2253_;
v___y_2216_ = v___y_2254_;
v___y_2217_ = v___y_2237_;
v___y_2218_ = v___y_2245_;
goto v___jp_2210_;
}
else
{
lean_object* v___x_2267_; uint8_t v___x_2268_; 
v___x_2267_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2);
v___x_2268_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_2263_, v_opts_2265_, v___x_2267_);
lean_dec(v___x_2263_);
if (v___x_2268_ == 0)
{
lean_dec_ref(v_opts_2265_);
lean_dec_ref(v___y_2248_);
lean_dec_ref(v___y_2246_);
lean_dec_ref(v_snapshotTasks_2243_);
lean_dec_ref(v_env_2238_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v___y_2233_);
lean_dec(v___y_2230_);
lean_dec_ref(v___y_2229_);
lean_dec(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec_ref(v___y_2226_);
lean_dec(v___y_2224_);
lean_dec(v_pos_2179_);
lean_dec_ref(v___f_2178_);
lean_dec_ref(v___f_2177_);
lean_dec_ref(v___f_2176_);
lean_dec(v___x_2173_);
v___y_2211_ = v___y_2247_;
v___y_2212_ = v___y_2232_;
v___y_2213_ = v___y_2250_;
v___y_2214_ = v___y_2251_;
v___y_2215_ = v___y_2253_;
v___y_2216_ = v___y_2254_;
v___y_2217_ = v___y_2237_;
v___y_2218_ = v___y_2245_;
goto v___jp_2210_;
}
else
{
lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___f_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; 
lean_inc_n(v___y_2247_, 3);
v___x_2269_ = lean_task_map(v___f_2176_, v___y_2248_, v___y_2247_, v___x_2174_);
lean_inc_n(v___y_2253_, 3);
lean_inc_n(v___y_2235_, 2);
lean_inc_n(v___y_2233_, 2);
v___x_2270_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2270_, 0, v___y_2233_);
lean_ctor_set(v___x_2270_, 1, v___y_2235_);
lean_ctor_set(v___x_2270_, 2, v___y_2253_);
lean_ctor_set(v___x_2270_, 3, v___x_2269_);
v___x_2271_ = lean_task_map(v___f_2177_, v___y_2234_, v___y_2247_, v___x_2174_);
v___x_2272_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2272_, 0, v___y_2233_);
lean_ctor_set(v___x_2272_, 1, v___y_2235_);
lean_ctor_set(v___x_2272_, 2, v___y_2253_);
lean_ctor_set(v___x_2272_, 3, v___x_2271_);
v___x_2273_ = lean_task_map(v___f_2178_, v___y_2246_, v___y_2247_, v___x_2174_);
v___x_2274_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2274_, 0, v___y_2233_);
lean_ctor_set(v___x_2274_, 1, v___y_2235_);
lean_ctor_set(v___x_2274_, 2, v___y_2253_);
lean_ctor_set(v___x_2274_, 3, v___x_2273_);
v___x_2275_ = lean_unsigned_to_nat(3u);
v___x_2276_ = lean_mk_empty_array_with_capacity(v___x_2275_);
v___x_2277_ = lean_array_push(v___x_2276_, v___x_2270_);
v___x_2278_ = lean_array_push(v___x_2277_, v___x_2272_);
v___x_2279_ = lean_array_push(v___x_2278_, v___x_2274_);
v___x_2280_ = l_Array_append___redArg(v___x_2279_, v_snapshotTasks_2243_);
lean_inc_ref(v___y_2251_);
v___x_2281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2281_, 0, v___y_2251_);
lean_ctor_set(v___x_2281_, 1, v___x_2280_);
v___x_2282_ = lean_box_usize(v___y_2225_);
v___x_2283_ = lean_box(v___x_2174_);
v___x_2284_ = lean_box(v_val_2170_);
v___x_2285_ = lean_box(v___x_2268_);
lean_inc_ref(v___x_2281_);
lean_inc_ref(v___y_2231_);
lean_inc_ref(v_a_2171_);
v___f_2286_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed), 20, 18);
lean_closure_set(v___f_2286_, 0, v_a_2171_);
lean_closure_set(v___f_2286_, 1, v_opts_2265_);
lean_closure_set(v___f_2286_, 2, v___x_2173_);
lean_closure_set(v___f_2286_, 3, v___y_2228_);
lean_closure_set(v___f_2286_, 4, v___y_2230_);
lean_closure_set(v___f_2286_, 5, v___x_2282_);
lean_closure_set(v___f_2286_, 6, v___x_2283_);
lean_closure_set(v___f_2286_, 7, v_env_2238_);
lean_closure_set(v___f_2286_, 8, v___y_2231_);
lean_closure_set(v___f_2286_, 9, v___x_2281_);
lean_closure_set(v___f_2286_, 10, v_pos_2179_);
lean_closure_set(v___f_2286_, 11, v___x_2284_);
lean_closure_set(v___f_2286_, 12, v___y_2229_);
lean_closure_set(v___f_2286_, 13, v___y_2227_);
lean_closure_set(v___f_2286_, 14, v___y_2226_);
lean_closure_set(v___f_2286_, 15, v___x_2262_);
lean_closure_set(v___f_2286_, 16, v___y_2224_);
lean_closure_set(v___f_2286_, 17, v___x_2285_);
v___x_2287_ = l_Lean_Language_SnapshotTree_waitAll(v___x_2281_);
v___x_2288_ = lean_io_bind_task(v___x_2287_, v___f_2286_, v___y_2247_, v_val_2170_);
v___y_2192_ = v___y_2232_;
v___y_2193_ = v___y_2250_;
v___y_2194_ = v___y_2251_;
v___y_2195_ = v___y_2254_;
v___y_2196_ = v___y_2253_;
v___y_2197_ = v___y_2245_;
v___y_2198_ = v___y_2237_;
v_snapshotTasks_2199_ = v_snapshotTasks_2243_;
v_traceTask_2200_ = v___x_2288_;
goto v___jp_2191_;
}
}
}
v___jp_2289_:
{
lean_object* v_env_2315_; lean_object* v_messages_2316_; lean_object* v_scopes_2317_; lean_object* v_infoState_2318_; lean_object* v_traceState_2319_; lean_object* v_snapshotTasks_2320_; lean_object* v_codeQualityEntryTasks_2321_; 
v_env_2315_ = lean_ctor_get(v___y_2303_, 0);
lean_inc_ref(v_env_2315_);
v_messages_2316_ = lean_ctor_get(v___y_2303_, 1);
lean_inc_ref(v_messages_2316_);
v_scopes_2317_ = lean_ctor_get(v___y_2303_, 2);
lean_inc(v_scopes_2317_);
v_infoState_2318_ = lean_ctor_get(v___y_2303_, 8);
lean_inc_ref(v_infoState_2318_);
v_traceState_2319_ = lean_ctor_get(v___y_2303_, 9);
lean_inc_ref(v_traceState_2319_);
v_snapshotTasks_2320_ = lean_ctor_get(v___y_2303_, 10);
lean_inc_ref(v_snapshotTasks_2320_);
v_codeQualityEntryTasks_2321_ = lean_ctor_get(v___y_2303_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2321_);
v___y_2224_ = v___y_2291_;
v___y_2225_ = v___y_2290_;
v___y_2226_ = v___y_2292_;
v___y_2227_ = v___y_2293_;
v___y_2228_ = v___y_2294_;
v___y_2229_ = v___y_2296_;
v___y_2230_ = v___y_2295_;
v___y_2231_ = v___y_2297_;
v___y_2232_ = v___y_2298_;
v___y_2233_ = v___y_2299_;
v___y_2234_ = v___y_2300_;
v___y_2235_ = v___y_2301_;
v___y_2236_ = v___y_2302_;
v___y_2237_ = v___y_2303_;
v_env_2238_ = v_env_2315_;
v_messages_2239_ = v_messages_2316_;
v_scopes_2240_ = v_scopes_2317_;
v_infoState_2241_ = v_infoState_2318_;
v_traceState_2242_ = v_traceState_2319_;
v_snapshotTasks_2243_ = v_snapshotTasks_2320_;
v_codeQualityEntryTasks_2244_ = v_codeQualityEntryTasks_2321_;
v___y_2245_ = v___y_2304_;
v___y_2246_ = v___y_2305_;
v___y_2247_ = v___y_2306_;
v___y_2248_ = v___y_2307_;
v___y_2249_ = v___y_2308_;
v___y_2250_ = v___y_2309_;
v___y_2251_ = v___y_2310_;
v___y_2252_ = v___y_2311_;
v___y_2253_ = v___y_2312_;
v___y_2254_ = v___y_2313_;
v_reportedCmdState_2255_ = v_reportedCmdState_2314_;
goto v___jp_2223_;
}
v___jp_2323_:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___f_2346_; uint8_t v___x_2347_; 
v___x_2342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2342_, 0, v___y_2341_);
lean_ctor_set(v___x_2342_, 1, v___x_2187_);
lean_inc_ref(v___y_2329_);
lean_inc_n(v_pos_2179_, 2);
lean_inc(v_revCmds_2168_);
lean_inc(v_fst_2167_);
v___x_2343_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_fst_2167_, v_revCmds_2168_, v_cmdState_2180_, v_pos_2179_, v___x_2342_, v___y_2329_, v_a_2171_);
v___x_2344_ = lean_box(v_val_2170_);
v___x_2345_ = lean_box(v___x_2174_);
lean_inc(v___y_2330_);
lean_inc_ref(v_a_2171_);
lean_inc_ref(v___x_2175_);
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___y_2335_);
lean_inc_ref(v___y_2334_);
v___f_2346_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed), 13, 11);
lean_closure_set(v___f_2346_, 0, v___y_2334_);
lean_closure_set(v___f_2346_, 1, v___y_2335_);
lean_closure_set(v___f_2346_, 2, v___x_2344_);
lean_closure_set(v___f_2346_, 3, v___x_2189_);
lean_closure_set(v___f_2346_, 4, v___x_2343_);
lean_closure_set(v___f_2346_, 5, v___x_2175_);
lean_closure_set(v___f_2346_, 6, v___x_2345_);
lean_closure_set(v___f_2346_, 7, v_a_2171_);
lean_closure_set(v___f_2346_, 8, v_pos_2179_);
lean_closure_set(v___f_2346_, 9, v___y_2330_);
lean_closure_set(v___f_2346_, 10, v___x_2181_);
v___x_2347_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2182_, v___x_2322_);
if (v___x_2347_ == 0)
{
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___y_2334_);
lean_inc(v___y_2330_);
lean_inc(v___y_2328_);
lean_inc_ref(v___y_2327_);
lean_inc(v___y_2325_);
v___y_2290_ = v___y_2324_;
v___y_2291_ = v___y_2325_;
v___y_2292_ = v___y_2327_;
v___y_2293_ = v___y_2328_;
v___y_2294_ = v___y_2330_;
v___y_2295_ = v___y_2333_;
v___y_2296_ = v___y_2334_;
v___y_2297_ = v___y_2335_;
v___y_2298_ = v___y_2336_;
v___y_2299_ = v___y_2331_;
v___y_2300_ = v___y_2337_;
v___y_2301_ = v___y_2332_;
v___y_2302_ = v___y_2328_;
v___y_2303_ = v___x_2343_;
v___y_2304_ = v___y_2329_;
v___y_2305_ = v___y_2338_;
v___y_2306_ = v___y_2330_;
v___y_2307_ = v___y_2326_;
v___y_2308_ = v___y_2334_;
v___y_2309_ = v___y_2339_;
v___y_2310_ = v___y_2327_;
v___y_2311_ = v___f_2346_;
v___y_2312_ = v___y_2325_;
v___y_2313_ = v___y_2340_;
v_reportedCmdState_2314_ = v___x_2343_;
goto v___jp_2289_;
}
else
{
uint8_t v___x_2348_; 
lean_inc(v_fst_2167_);
v___x_2348_ = l_Lean_Parser_isTerminalCommand(v_fst_2167_);
if (v___x_2348_ == 0)
{
lean_object* v_env_2349_; lean_object* v_messages_2350_; lean_object* v_scopes_2351_; lean_object* v_infoState_2352_; lean_object* v_traceState_2353_; lean_object* v_snapshotTasks_2354_; lean_object* v_codeQualityEntryTasks_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; 
v_env_2349_ = lean_ctor_get(v___x_2343_, 0);
lean_inc_ref_n(v_env_2349_, 2);
v_messages_2350_ = lean_ctor_get(v___x_2343_, 1);
lean_inc_ref(v_messages_2350_);
v_scopes_2351_ = lean_ctor_get(v___x_2343_, 2);
lean_inc(v_scopes_2351_);
v_infoState_2352_ = lean_ctor_get(v___x_2343_, 8);
lean_inc_ref(v_infoState_2352_);
v_traceState_2353_ = lean_ctor_get(v___x_2343_, 9);
lean_inc_ref(v_traceState_2353_);
v_snapshotTasks_2354_ = lean_ctor_get(v___x_2343_, 10);
lean_inc_ref(v_snapshotTasks_2354_);
v_codeQualityEntryTasks_2355_ = lean_ctor_get(v___x_2343_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2355_);
v___x_2356_ = lean_mk_empty_array_with_capacity(v___y_2333_);
lean_inc_ref(v___x_2356_);
v___x_2357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2357_, 0, v___x_2356_);
lean_inc_n(v___y_2330_, 4);
v___x_2358_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2358_, 0, v___x_2357_);
lean_ctor_set(v___x_2358_, 1, v___x_2356_);
lean_ctor_set(v___x_2358_, 2, v___y_2330_);
lean_ctor_set(v___x_2358_, 3, v___y_2330_);
lean_ctor_set_usize(v___x_2358_, 4, v___y_2324_);
v___x_2359_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_2358_, 2);
v___x_2360_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2360_, 0, v___x_2358_);
lean_ctor_set(v___x_2360_, 1, v___x_2358_);
lean_ctor_set(v___x_2360_, 2, v___x_2359_);
v___x_2361_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2362_ = l_Lean_Options_empty;
v___x_2363_ = lean_box(0);
v___x_2364_ = lean_mk_empty_array_with_capacity(v___y_2330_);
lean_inc_ref_n(v___x_2364_, 3);
lean_inc_n(v___x_2173_, 2);
v___x_2365_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v___x_2365_, 0, v___x_2361_);
lean_ctor_set(v___x_2365_, 1, v___x_2362_);
lean_ctor_set(v___x_2365_, 2, v___x_2173_);
lean_ctor_set(v___x_2365_, 3, v___x_2363_);
lean_ctor_set(v___x_2365_, 4, v___x_2363_);
lean_ctor_set(v___x_2365_, 5, v___x_2364_);
lean_ctor_set(v___x_2365_, 6, v___x_2364_);
lean_ctor_set(v___x_2365_, 7, v___x_2363_);
lean_ctor_set(v___x_2365_, 8, v___x_2363_);
lean_ctor_set(v___x_2365_, 9, v___x_2363_);
lean_ctor_set_uint8(v___x_2365_, sizeof(void*)*10, v_val_2170_);
lean_ctor_set_uint8(v___x_2365_, sizeof(void*)*10 + 1, v_val_2170_);
lean_ctor_set_uint8(v___x_2365_, sizeof(void*)*10 + 2, v_val_2170_);
v___x_2366_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2366_, 0, v___x_2365_);
lean_ctor_set(v___x_2366_, 1, v___x_2363_);
v___x_2367_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_2368_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
v___x_2369_ = l_Lean_DeclNameGenerator_ofPrefix(v___x_2173_);
v___x_2370_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2371_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2371_, 0, v___x_2370_);
lean_ctor_set(v___x_2371_, 1, v___x_2370_);
lean_ctor_set(v___x_2371_, 2, v___x_2358_);
lean_ctor_set_uint8(v___x_2371_, sizeof(void*)*3, v___x_2174_);
v___x_2372_ = lean_box(0);
lean_inc_ref(v___y_2335_);
v___x_2373_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2373_, 0, v_env_2349_);
lean_ctor_set(v___x_2373_, 1, v___x_2360_);
lean_ctor_set(v___x_2373_, 2, v___x_2366_);
lean_ctor_set(v___x_2373_, 3, v___x_2359_);
lean_ctor_set(v___x_2373_, 4, v___x_2367_);
lean_ctor_set(v___x_2373_, 5, v___y_2330_);
lean_ctor_set(v___x_2373_, 6, v___x_2368_);
lean_ctor_set(v___x_2373_, 7, v___x_2369_);
lean_ctor_set(v___x_2373_, 8, v___x_2371_);
lean_ctor_set(v___x_2373_, 9, v___y_2335_);
lean_ctor_set(v___x_2373_, 10, v___x_2364_);
lean_ctor_set(v___x_2373_, 11, v___x_2372_);
lean_ctor_set(v___x_2373_, 12, v___x_2364_);
lean_inc_ref(v___y_2334_);
lean_inc(v___y_2328_);
lean_inc_ref(v___y_2327_);
lean_inc(v___y_2325_);
v___y_2224_ = v___y_2325_;
v___y_2225_ = v___y_2324_;
v___y_2226_ = v___y_2327_;
v___y_2227_ = v___y_2328_;
v___y_2228_ = v___y_2330_;
v___y_2229_ = v___y_2334_;
v___y_2230_ = v___y_2333_;
v___y_2231_ = v___y_2335_;
v___y_2232_ = v___y_2336_;
v___y_2233_ = v___y_2331_;
v___y_2234_ = v___y_2337_;
v___y_2235_ = v___y_2332_;
v___y_2236_ = v___y_2328_;
v___y_2237_ = v___x_2343_;
v_env_2238_ = v_env_2349_;
v_messages_2239_ = v_messages_2350_;
v_scopes_2240_ = v_scopes_2351_;
v_infoState_2241_ = v_infoState_2352_;
v_traceState_2242_ = v_traceState_2353_;
v_snapshotTasks_2243_ = v_snapshotTasks_2354_;
v_codeQualityEntryTasks_2244_ = v_codeQualityEntryTasks_2355_;
v___y_2245_ = v___y_2329_;
v___y_2246_ = v___y_2338_;
v___y_2247_ = v___y_2330_;
v___y_2248_ = v___y_2326_;
v___y_2249_ = v___y_2334_;
v___y_2250_ = v___y_2339_;
v___y_2251_ = v___y_2327_;
v___y_2252_ = v___f_2346_;
v___y_2253_ = v___y_2325_;
v___y_2254_ = v___y_2340_;
v_reportedCmdState_2255_ = v___x_2373_;
goto v___jp_2223_;
}
else
{
lean_inc_ref(v___x_2343_);
lean_inc_ref(v___y_2334_);
lean_inc(v___y_2330_);
lean_inc(v___y_2328_);
lean_inc_ref(v___y_2327_);
lean_inc(v___y_2325_);
v___y_2290_ = v___y_2324_;
v___y_2291_ = v___y_2325_;
v___y_2292_ = v___y_2327_;
v___y_2293_ = v___y_2328_;
v___y_2294_ = v___y_2330_;
v___y_2295_ = v___y_2333_;
v___y_2296_ = v___y_2334_;
v___y_2297_ = v___y_2335_;
v___y_2298_ = v___y_2336_;
v___y_2299_ = v___y_2331_;
v___y_2300_ = v___y_2337_;
v___y_2301_ = v___y_2332_;
v___y_2302_ = v___y_2328_;
v___y_2303_ = v___x_2343_;
v___y_2304_ = v___y_2329_;
v___y_2305_ = v___y_2338_;
v___y_2306_ = v___y_2330_;
v___y_2307_ = v___y_2326_;
v___y_2308_ = v___y_2334_;
v___y_2309_ = v___y_2339_;
v___y_2310_ = v___y_2327_;
v___y_2311_ = v___f_2346_;
v___y_2312_ = v___y_2325_;
v___y_2313_ = v___y_2340_;
v_reportedCmdState_2314_ = v___x_2343_;
goto v___jp_2289_;
}
}
}
v___jp_2374_:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; size_t v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; 
v___x_2380_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_2172_);
v___x_2381_ = l_IO_CancelToken_new();
v___x_2382_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
lean_inc(v___x_2173_);
v___x_2383_ = l_Lean_Name_str___override(v___x_2173_, v___x_2382_);
v___x_2384_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2385_ = l_Lean_Name_str___override(v___x_2383_, v___x_2384_);
v___x_2386_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2387_ = l_Lean_Name_str___override(v___x_2385_, v___x_2386_);
v___x_2388_ = l_Lean_Name_str___override(v___x_2387_, v___x_2384_);
v___x_2389_ = lean_unsigned_to_nat(0u);
v___x_2390_ = l_Lean_Name_num___override(v___x_2388_, v___x_2389_);
v___x_2391_ = l_Lean_Name_str___override(v___x_2390_, v___x_2384_);
v___x_2392_ = l_Lean_Name_str___override(v___x_2391_, v___x_2386_);
v___x_2393_ = l_Lean_Name_str___override(v___x_2392_, v___x_2384_);
v___x_2394_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2395_ = l_Lean_Name_str___override(v___x_2393_, v___x_2394_);
v___x_2396_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2397_ = l_Lean_Name_str___override(v___x_2395_, v___x_2396_);
v___x_2398_ = l_Lean_Name_toString(v___x_2397_, v___x_2174_);
v___x_2399_ = lean_box(0);
v___x_2400_ = lean_unsigned_to_nat(32u);
v___x_2401_ = lean_mk_empty_array_with_capacity(v___x_2400_);
lean_dec_ref(v___x_2401_);
v___x_2402_ = ((size_t)5ULL);
v___x_2403_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
lean_inc_ref_n(v___x_2398_, 2);
v___x_2404_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2404_, 0, v___x_2398_);
lean_ctor_set(v___x_2404_, 1, v___x_2380_);
lean_ctor_set(v___x_2404_, 2, v___x_2399_);
lean_ctor_set(v___x_2404_, 3, v___x_2403_);
lean_ctor_set_uint8(v___x_2404_, sizeof(void*)*4, v_val_2170_);
v___x_2405_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2406_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2406_, 0, v___x_2398_);
lean_ctor_set(v___x_2406_, 1, v___x_2405_);
lean_ctor_set(v___x_2406_, 2, v___x_2399_);
lean_ctor_set(v___x_2406_, 3, v___x_2403_);
lean_ctor_set_uint8(v___x_2406_, sizeof(void*)*4, v_val_2170_);
lean_inc(v___y_2376_);
v___x_2407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2407_, 0, v___y_2376_);
v___x_2408_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2407_);
lean_inc_ref(v___x_2381_);
v___x_2409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2409_, 0, v___x_2381_);
v___x_2410_ = l_IO_Promise_result_x21___redArg(v___x_2187_);
lean_inc_ref(v___x_2410_);
lean_inc(v___x_2408_);
lean_inc_ref_n(v___x_2407_, 3);
v___x_2411_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2407_);
lean_ctor_set(v___x_2411_, 1, v___x_2408_);
lean_ctor_set(v___x_2411_, 2, v___x_2409_);
lean_ctor_set(v___x_2411_, 3, v___x_2410_);
v___x_2412_ = l_IO_Promise_result_x21___redArg(v___x_2188_);
lean_inc_ref(v___x_2412_);
lean_inc_n(v___y_2375_, 3);
v___x_2413_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2407_);
lean_ctor_set(v___x_2413_, 1, v___y_2375_);
lean_ctor_set(v___x_2413_, 2, v___x_2399_);
lean_ctor_set(v___x_2413_, 3, v___x_2412_);
v___x_2414_ = l_IO_Promise_result_x21___redArg(v___x_2189_);
lean_inc_ref(v___x_2414_);
v___x_2415_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2407_);
lean_ctor_set(v___x_2415_, 1, v___y_2375_);
lean_ctor_set(v___x_2415_, 2, v___x_2399_);
lean_ctor_set(v___x_2415_, 3, v___x_2414_);
v___x_2416_ = l_IO_Promise_result_x21___redArg(v___x_2190_);
v___x_2417_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2399_);
lean_ctor_set(v___x_2417_, 1, v___y_2375_);
lean_ctor_set(v___x_2417_, 2, v___x_2399_);
lean_ctor_set(v___x_2417_, 3, v___x_2416_);
lean_inc_ref(v___x_2406_);
v___x_2418_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2418_, 0, v___x_2406_);
lean_ctor_set(v___x_2418_, 1, v___x_2411_);
lean_ctor_set(v___x_2418_, 2, v___x_2413_);
lean_ctor_set(v___x_2418_, 3, v___x_2415_);
lean_ctor_set(v___x_2418_, 4, v___x_2417_);
v___x_2419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2404_);
lean_ctor_set(v___x_2419_, 1, v___y_2376_);
lean_ctor_set(v___x_2419_, 2, v___y_2377_);
lean_ctor_set(v___x_2419_, 3, v___x_2418_);
lean_ctor_set(v___x_2419_, 4, v___y_2379_);
v___x_2420_ = lean_io_promise_resolve(v___x_2419_, v_prom_2183_);
if (!lean_is_scalar(v_old_x3f_2184_))
{
lean_object* v_val_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2432_; 
v_val_2421_ = lean_ctor_get(v_old_x3f_2184_, 0);
v_isSharedCheck_2432_ = !lean_is_exclusive(v_old_x3f_2184_);
if (v_isSharedCheck_2432_ == 0)
{
v___x_2423_ = v_old_x3f_2184_;
v_isShared_2424_ = v_isSharedCheck_2432_;
goto v_resetjp_2422_;
}
else
{
lean_inc(v_val_2421_);
lean_dec(v_old_x3f_2184_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2432_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v_elabSnap_2425_; lean_object* v_stx_2426_; lean_object* v_elabSnap_2427_; lean_object* v___x_2428_; lean_object* v___x_2430_; 
v_elabSnap_2425_ = lean_ctor_get(v_val_2421_, 3);
lean_inc_ref(v_elabSnap_2425_);
v_stx_2426_ = lean_ctor_get(v_val_2421_, 1);
lean_inc(v_stx_2426_);
lean_dec(v_val_2421_);
v_elabSnap_2427_ = lean_ctor_get(v_elabSnap_2425_, 1);
lean_inc_ref(v_elabSnap_2427_);
lean_dec_ref(v_elabSnap_2425_);
v___x_2428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2428_, 0, v_stx_2426_);
lean_ctor_set(v___x_2428_, 1, v_elabSnap_2427_);
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 0, v___x_2428_);
v___x_2430_ = v___x_2423_;
goto v_reusejp_2429_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v___x_2428_);
v___x_2430_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2429_;
}
v_reusejp_2429_:
{
v___y_2324_ = v___x_2402_;
v___y_2325_ = v___x_2399_;
v___y_2326_ = v___x_2410_;
v___y_2327_ = v___x_2406_;
v___y_2328_ = v___x_2399_;
v___y_2329_ = v___x_2381_;
v___y_2330_ = v___x_2389_;
v___y_2331_ = v___x_2407_;
v___y_2332_ = v___x_2408_;
v___y_2333_ = v___x_2400_;
v___y_2334_ = v___x_2398_;
v___y_2335_ = v___x_2403_;
v___y_2336_ = v___x_2399_;
v___y_2337_ = v___x_2412_;
v___y_2338_ = v___x_2414_;
v___y_2339_ = v___y_2375_;
v___y_2340_ = v___y_2378_;
v___y_2341_ = v___x_2430_;
goto v___jp_2323_;
}
}
}
else
{
v___y_2324_ = v___x_2402_;
v___y_2325_ = v___x_2399_;
v___y_2326_ = v___x_2410_;
v___y_2327_ = v___x_2406_;
v___y_2328_ = v___x_2399_;
v___y_2329_ = v___x_2381_;
v___y_2330_ = v___x_2389_;
v___y_2331_ = v___x_2407_;
v___y_2332_ = v___x_2408_;
v___y_2333_ = v___x_2400_;
v___y_2334_ = v___x_2398_;
v___y_2335_ = v___x_2403_;
v___y_2336_ = v___x_2399_;
v___y_2337_ = v___x_2412_;
v___y_2338_ = v___x_2414_;
v___y_2339_ = v___y_2375_;
v___y_2340_ = v___y_2378_;
v___y_2341_ = v___x_2399_;
goto v___jp_2323_;
}
}
v___jp_2433_:
{
lean_object* v___x_2437_; uint8_t v___x_2438_; 
v___x_2437_ = l_Lean_Language_SnapshotTask_ReportingRange_ofOptionInheriting(v___y_2436_);
lean_inc(v_fst_2167_);
v___x_2438_ = l_Lean_Parser_isTerminalCommand(v_fst_2167_);
if (v___x_2438_ == 0)
{
lean_object* v___x_2439_; lean_object* v_toProcessingContext_2440_; lean_object* v_pos_2441_; lean_object* v_endPos_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; 
v___x_2439_ = lean_io_promise_new();
v_toProcessingContext_2440_ = lean_ctor_get(v_a_2171_, 0);
v_pos_2441_ = lean_ctor_get(v_fst_2169_, 0);
v_endPos_2442_ = lean_ctor_get(v_toProcessingContext_2440_, 3);
lean_inc(v___x_2439_);
v___x_2443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2439_);
v___x_2444_ = lean_box(0);
lean_inc(v_endPos_2442_);
lean_inc(v_pos_2441_);
v___x_2445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2445_, 0, v_pos_2441_);
lean_ctor_set(v___x_2445_, 1, v_endPos_2442_);
v___x_2446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2446_, 0, v___x_2445_);
v___x_2447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2447_, 0, v_parseCancelTk_2185_);
v___x_2448_ = l_IO_Promise_result_x21___redArg(v___x_2439_);
lean_dec(v___x_2439_);
v___x_2449_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2449_, 0, v___x_2444_);
lean_ctor_set(v___x_2449_, 1, v___x_2446_);
lean_ctor_set(v___x_2449_, 2, v___x_2447_);
lean_ctor_set(v___x_2449_, 3, v___x_2448_);
v___x_2450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2450_, 0, v___x_2449_);
v___y_2375_ = v___x_2437_;
v___y_2376_ = v___y_2434_;
v___y_2377_ = v___y_2435_;
v___y_2378_ = v___x_2443_;
v___y_2379_ = v___x_2450_;
goto v___jp_2374_;
}
else
{
lean_object* v___x_2451_; 
lean_dec_ref(v_parseCancelTk_2185_);
v___x_2451_ = lean_box(0);
v___y_2375_ = v___x_2437_;
v___y_2376_ = v___y_2434_;
v___y_2377_ = v___y_2435_;
v___y_2378_ = v___x_2451_;
v___y_2379_ = v___x_2451_;
goto v___jp_2374_;
}
}
v___jp_2452_:
{
lean_object* v___x_2455_; 
lean_inc(v_fst_2167_);
v___x_2455_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(v_fst_2167_);
if (!lean_is_scalar(v___x_2455_))
{
lean_object* v_val_2457_; lean_object* v___x_2459_; uint8_t v_isShared_2460_; uint8_t v_isSharedCheck_2465_; 
v_val_2457_ = lean_ctor_get(v___x_2455_, 0);
v_isSharedCheck_2465_ = !lean_is_exclusive(v___x_2455_);
if (v_isSharedCheck_2465_ == 0)
{
v___x_2459_ = v___x_2455_;
v_isShared_2460_ = v_isSharedCheck_2465_;
goto v_resetjp_2458_;
}
else
{
lean_inc(v_val_2457_);
lean_dec(v___x_2455_);
v___x_2459_ = lean_box(0);
v_isShared_2460_ = v_isSharedCheck_2465_;
goto v_resetjp_2458_;
}
v_resetjp_2458_:
{
lean_object* v___x_2461_; lean_object* v___x_2463_; 
lean_inc(v_val_2457_);
v___x_2461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2461_, 0, v_val_2457_);
lean_ctor_set(v___x_2461_, 1, v_val_2457_);
if (v_isShared_2460_ == 0)
{
lean_ctor_set(v___x_2459_, 0, v___x_2461_);
v___x_2463_ = v___x_2459_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2464_; 
v_reuseFailAlloc_2464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2464_, 0, v___x_2461_);
v___x_2463_ = v_reuseFailAlloc_2464_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
v___y_2434_ = v_fst_2453_;
v___y_2435_ = v_snd_2454_;
v___y_2436_ = v___x_2463_;
goto v___jp_2433_;
}
}
}
else
{
lean_object* v___x_2456_; 
v___x_2456_ = lean_box(0);
v___y_2434_ = v_fst_2453_;
v___y_2435_ = v_snd_2454_;
v___y_2436_ = v___x_2456_;
goto v___jp_2433_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8___boxed(lean_object** _args){
lean_object* v_fst_2470_ = _args[0];
lean_object* v_revCmds_2471_ = _args[1];
lean_object* v_fst_2472_ = _args[2];
lean_object* v_val_2473_ = _args[3];
lean_object* v_a_2474_ = _args[4];
lean_object* v_snd_2475_ = _args[5];
lean_object* v___x_2476_ = _args[6];
lean_object* v___x_2477_ = _args[7];
lean_object* v___x_2478_ = _args[8];
lean_object* v___f_2479_ = _args[9];
lean_object* v___f_2480_ = _args[10];
lean_object* v___f_2481_ = _args[11];
lean_object* v_pos_2482_ = _args[12];
lean_object* v_cmdState_2483_ = _args[13];
lean_object* v___x_2484_ = _args[14];
lean_object* v_opts_2485_ = _args[15];
lean_object* v_prom_2486_ = _args[16];
lean_object* v_old_x3f_2487_ = _args[17];
lean_object* v_parseCancelTk_2488_ = _args[18];
lean_object* v___y_2489_ = _args[19];
_start:
{
uint8_t v_val_37138__boxed_2490_; uint8_t v___x_37141__boxed_2491_; lean_object* v_res_2492_; 
v_val_37138__boxed_2490_ = lean_unbox(v_val_2473_);
v___x_37141__boxed_2491_ = lean_unbox(v___x_2477_);
v_res_2492_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8(v_fst_2470_, v_revCmds_2471_, v_fst_2472_, v_val_37138__boxed_2490_, v_a_2474_, v_snd_2475_, v___x_2476_, v___x_37141__boxed_2491_, v___x_2478_, v___f_2479_, v___f_2480_, v___f_2481_, v_pos_2482_, v_cmdState_2483_, v___x_2484_, v_opts_2485_, v_prom_2486_, v_old_x3f_2487_, v_parseCancelTk_2488_);
lean_dec(v_prom_2486_);
lean_dec_ref(v_opts_2485_);
lean_dec_ref(v_a_2474_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(lean_object* v_old_x3f_2495_, lean_object* v_parserState_2496_, lean_object* v_cmdState_2497_, lean_object* v_prom_2498_, uint8_t v_sync_2499_, lean_object* v_parseCancelTk_2500_, lean_object* v_revCmds_2501_, lean_object* v_a_2502_){
_start:
{
lean_object* v_toSnapshot_2505_; lean_object* v_stx_2506_; lean_object* v_parserState_2507_; lean_object* v_elabSnap_2508_; lean_object* v_val_2509_; lean_object* v_newParserState_2510_; lean_object* v___y_2544_; lean_object* v___f_2545_; lean_object* v___f_2546_; lean_object* v___f_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___y_2551_; lean_object* v___y_2552_; lean_object* v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; uint8_t v___y_2556_; lean_object* v___y_2557_; lean_object* v___y_2558_; lean_object* v___y_2559_; lean_object* v___y_2560_; lean_object* v___y_2561_; uint8_t v___y_2562_; lean_object* v___y_2563_; lean_object* v___y_2564_; lean_object* v___y_2565_; lean_object* v___y_2566_; lean_object* v___y_2567_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2579_; uint8_t v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; uint8_t v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v_fst_2590_; lean_object* v_snd_2591_; lean_object* v___y_2604_; uint8_t v___y_2605_; lean_object* v___y_2606_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___x_2677_; 
v___f_2545_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__0));
v___f_2546_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__1));
v___f_2547_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__2));
v___x_2548_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2549_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_2677_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__6));
if (lean_obj_tag(v_old_x3f_2495_) == 1)
{
lean_object* v_val_2710_; lean_object* v_nextCmdSnap_x3f_2711_; 
v_val_2710_ = lean_ctor_get(v_old_x3f_2495_, 0);
v_nextCmdSnap_x3f_2711_ = lean_ctor_get(v_val_2710_, 4);
if (!lean_is_scalar(v_nextCmdSnap_x3f_2711_))
{
lean_object* v_toSnapshot_2712_; lean_object* v_stx_2713_; lean_object* v_parserState_2714_; lean_object* v_elabSnap_2715_; lean_object* v_val_2716_; lean_object* v___x_2717_; 
v_toSnapshot_2712_ = lean_ctor_get(v_val_2710_, 0);
v_stx_2713_ = lean_ctor_get(v_val_2710_, 1);
v_parserState_2714_ = lean_ctor_get(v_val_2710_, 2);
v_elabSnap_2715_ = lean_ctor_get(v_val_2710_, 3);
v_val_2716_ = lean_ctor_get(v_nextCmdSnap_x3f_2711_, 0);
lean_inc(v_val_2716_);
v___x_2717_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_2716_);
if (lean_obj_tag(v___x_2717_) == 1)
{
lean_object* v_val_2718_; lean_object* v_nextCmdSnap_x3f_2719_; 
v_val_2718_ = lean_ctor_get(v___x_2717_, 0);
lean_inc(v_val_2718_);
lean_dec_ref_known(v___x_2717_, 1);
v_nextCmdSnap_x3f_2719_ = lean_ctor_get(v_val_2718_, 4);
lean_inc(v_nextCmdSnap_x3f_2719_);
lean_dec(v_val_2718_);
if (!lean_is_scalar(v_nextCmdSnap_x3f_2719_))
{
lean_object* v_val_2720_; lean_object* v___x_2721_; 
v_val_2720_ = lean_ctor_get(v_nextCmdSnap_x3f_2719_, 0);
lean_inc(v_val_2720_);
lean_dec_ref_known(v_nextCmdSnap_x3f_2719_, 1);
v___x_2721_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_2720_);
if (lean_obj_tag(v___x_2721_) == 1)
{
lean_object* v_val_2722_; lean_object* v_parserState_2723_; lean_object* v_pos_2724_; uint8_t v___x_2725_; 
v_val_2722_ = lean_ctor_get(v___x_2721_, 0);
lean_inc(v_val_2722_);
lean_dec_ref_known(v___x_2721_, 1);
v_parserState_2723_ = lean_ctor_get(v_val_2722_, 2);
lean_inc_ref(v_parserState_2723_);
lean_dec(v_val_2722_);
v_pos_2724_ = lean_ctor_get(v_parserState_2723_, 0);
lean_inc(v_pos_2724_);
lean_dec_ref(v_parserState_2723_);
v___x_2725_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_2724_, v_a_2502_);
lean_dec(v_pos_2724_);
if (v___x_2725_ == 0)
{
goto v___jp_2678_;
}
else
{
lean_inc(v_val_2716_);
lean_inc_ref(v_elabSnap_2715_);
lean_inc_ref_n(v_parserState_2714_, 2);
lean_inc(v_stx_2713_);
lean_inc_ref(v_toSnapshot_2712_);
lean_dec_ref_known(v_old_x3f_2495_, 1);
lean_dec_ref(v_parseCancelTk_2500_);
lean_dec_ref(v_cmdState_2497_);
lean_dec_ref(v_parserState_2496_);
v_toSnapshot_2505_ = v_toSnapshot_2712_;
v_stx_2506_ = v_stx_2713_;
v_parserState_2507_ = v_parserState_2714_;
v_elabSnap_2508_ = v_elabSnap_2715_;
v_val_2509_ = v_val_2716_;
v_newParserState_2510_ = v_parserState_2714_;
goto v___jp_2504_;
}
}
else
{
lean_dec(v___x_2721_);
goto v___jp_2678_;
}
}
else
{
goto v___jp_2678_;
}
}
else
{
lean_dec(v___x_2717_);
goto v___jp_2678_;
}
}
else
{
goto v___jp_2678_;
}
}
else
{
goto v___jp_2678_;
}
v___jp_2504_:
{
lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v_resultSnap_2513_; lean_object* v_task_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2537_; 
v___x_2511_ = lean_io_promise_new();
v___x_2512_ = l_IO_CancelToken_new();
v_resultSnap_2513_ = lean_ctor_get(v_elabSnap_2508_, 2);
lean_inc_ref(v_resultSnap_2513_);
v_task_2514_ = lean_ctor_get(v_resultSnap_2513_, 3);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_resultSnap_2513_);
if (v_isSharedCheck_2537_ == 0)
{
lean_object* v_unused_2538_; lean_object* v_unused_2539_; lean_object* v_unused_2540_; 
v_unused_2538_ = lean_ctor_get(v_resultSnap_2513_, 2);
lean_dec(v_unused_2538_);
v_unused_2539_ = lean_ctor_get(v_resultSnap_2513_, 1);
lean_dec(v_unused_2539_);
v_unused_2540_ = lean_ctor_get(v_resultSnap_2513_, 0);
lean_dec(v_unused_2540_);
v___x_2516_ = v_resultSnap_2513_;
v_isShared_2517_ = v_isSharedCheck_2537_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_task_2514_);
lean_dec(v_resultSnap_2513_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2537_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v___x_2518_; lean_object* v___f_2519_; lean_object* v___x_2520_; uint8_t v___x_2521_; lean_object* v___x_2522_; lean_object* v_toProcessingContext_2523_; lean_object* v_pos_2524_; lean_object* v_endPos_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2532_; 
v___x_2518_ = lean_box(v_sync_2499_);
lean_inc_ref(v_a_2502_);
lean_inc_ref(v___x_2512_);
lean_inc(v___x_2511_);
lean_inc_ref(v_newParserState_2510_);
lean_inc(v_stx_2506_);
v___f_2519_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1___boxed), 10, 8);
lean_closure_set(v___f_2519_, 0, v_val_2509_);
lean_closure_set(v___f_2519_, 1, v_stx_2506_);
lean_closure_set(v___f_2519_, 2, v_revCmds_2501_);
lean_closure_set(v___f_2519_, 3, v_newParserState_2510_);
lean_closure_set(v___f_2519_, 4, v___x_2511_);
lean_closure_set(v___f_2519_, 5, v___x_2518_);
lean_closure_set(v___f_2519_, 6, v___x_2512_);
lean_closure_set(v___f_2519_, 7, v_a_2502_);
v___x_2520_ = lean_unsigned_to_nat(0u);
v___x_2521_ = 1;
v___x_2522_ = l_BaseIO_chainTask___redArg(v_task_2514_, v___f_2519_, v___x_2520_, v___x_2521_);
v_toProcessingContext_2523_ = lean_ctor_get(v_a_2502_, 0);
v_pos_2524_ = lean_ctor_get(v_newParserState_2510_, 0);
lean_inc(v_pos_2524_);
lean_dec_ref(v_newParserState_2510_);
v_endPos_2525_ = lean_ctor_get(v_toProcessingContext_2523_, 3);
v___x_2526_ = lean_box(0);
lean_inc(v_endPos_2525_);
v___x_2527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2527_, 0, v_pos_2524_);
lean_ctor_set(v___x_2527_, 1, v_endPos_2525_);
v___x_2528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2528_, 0, v___x_2527_);
v___x_2529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2512_);
v___x_2530_ = l_IO_Promise_result_x21___redArg(v___x_2511_);
lean_dec(v___x_2511_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 3, v___x_2530_);
lean_ctor_set(v___x_2516_, 2, v___x_2529_);
lean_ctor_set(v___x_2516_, 1, v___x_2528_);
lean_ctor_set(v___x_2516_, 0, v___x_2526_);
v___x_2532_ = v___x_2516_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v___x_2526_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v___x_2528_);
lean_ctor_set(v_reuseFailAlloc_2536_, 2, v___x_2529_);
lean_ctor_set(v_reuseFailAlloc_2536_, 3, v___x_2530_);
v___x_2532_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; 
v___x_2533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2532_);
v___x_2534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2534_, 0, v_toSnapshot_2505_);
lean_ctor_set(v___x_2534_, 1, v_stx_2506_);
lean_ctor_set(v___x_2534_, 2, v_parserState_2507_);
lean_ctor_set(v___x_2534_, 3, v_elabSnap_2508_);
lean_ctor_set(v___x_2534_, 4, v___x_2533_);
v___x_2535_ = lean_io_promise_resolve(v___x_2534_, v_prom_2498_);
lean_dec(v_prom_2498_);
return v___x_2535_;
}
}
}
v___jp_2541_:
{
lean_object* v___x_2542_; 
v___x_2542_ = lean_box(0);
return v___x_2542_;
}
v___jp_2543_:
{
goto v___jp_2541_;
}
v___jp_2550_:
{
lean_object* v___x_2568_; uint8_t v___x_2569_; 
v___x_2568_ = l_Lean_Language_SnapshotTask_ReportingRange_ofOptionInheriting(v___y_2567_);
v___x_2569_ = l_Lean_Parser_isTerminalCommand(v___y_2565_);
if (v___x_2569_ == 0)
{
lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; 
v___x_2570_ = lean_io_promise_new();
v___x_2571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2571_, 0, v___x_2570_);
v___x_2572_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2568_, v___y_2558_, v___y_2551_, v_revCmds_2501_, v___y_2554_, v___y_2556_, v_a_2502_, v___y_2560_, v___y_2566_, v___y_2562_, v___y_2555_, v___y_2561_, v___y_2552_, v___x_2548_, v___f_2547_, v___f_2546_, v___f_2545_, v___y_2563_, v_cmdState_2497_, v___y_2553_, v___x_2549_, v___y_2557_, v___y_2559_, v___y_2564_, v_prom_2498_, v_old_x3f_2495_, v_parseCancelTk_2500_, v___x_2571_);
lean_dec(v_prom_2498_);
lean_dec_ref(v___y_2557_);
lean_dec(v___y_2552_);
lean_dec(v___y_2558_);
v___y_2544_ = v___x_2572_;
goto v___jp_2543_;
}
else
{
lean_object* v___x_2573_; lean_object* v___x_2574_; 
v___x_2573_ = lean_box(0);
v___x_2574_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2568_, v___y_2558_, v___y_2551_, v_revCmds_2501_, v___y_2554_, v___y_2556_, v_a_2502_, v___y_2560_, v___y_2566_, v___y_2562_, v___y_2555_, v___y_2561_, v___y_2552_, v___x_2548_, v___f_2547_, v___f_2546_, v___f_2545_, v___y_2563_, v_cmdState_2497_, v___y_2553_, v___x_2549_, v___y_2557_, v___y_2559_, v___y_2564_, v_prom_2498_, v_old_x3f_2495_, v_parseCancelTk_2500_, v___x_2573_);
lean_dec(v_prom_2498_);
lean_dec_ref(v___y_2557_);
lean_dec(v___y_2552_);
lean_dec(v___y_2558_);
v___y_2544_ = v___x_2574_;
goto v___jp_2543_;
}
}
v___jp_2575_:
{
lean_object* v___x_2592_; 
lean_inc(v___y_2589_);
v___x_2592_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(v___y_2589_);
if (!lean_is_scalar(v___x_2592_))
{
lean_object* v_val_2594_; lean_object* v___x_2596_; uint8_t v_isShared_2597_; uint8_t v_isSharedCheck_2602_; 
v_val_2594_ = lean_ctor_get(v___x_2592_, 0);
v_isSharedCheck_2602_ = !lean_is_exclusive(v___x_2592_);
if (v_isSharedCheck_2602_ == 0)
{
v___x_2596_ = v___x_2592_;
v_isShared_2597_ = v_isSharedCheck_2602_;
goto v_resetjp_2595_;
}
else
{
lean_inc(v_val_2594_);
lean_dec(v___x_2592_);
v___x_2596_ = lean_box(0);
v_isShared_2597_ = v_isSharedCheck_2602_;
goto v_resetjp_2595_;
}
v_resetjp_2595_:
{
lean_object* v___x_2598_; lean_object* v___x_2600_; 
lean_inc(v_val_2594_);
v___x_2598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2598_, 0, v_val_2594_);
lean_ctor_set(v___x_2598_, 1, v_val_2594_);
if (v_isShared_2597_ == 0)
{
lean_ctor_set(v___x_2596_, 0, v___x_2598_);
v___x_2600_ = v___x_2596_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v___x_2598_);
v___x_2600_ = v_reuseFailAlloc_2601_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
v___y_2551_ = v___y_2576_;
v___y_2552_ = v___y_2577_;
v___y_2553_ = v___y_2578_;
v___y_2554_ = v___y_2579_;
v___y_2555_ = v_fst_2590_;
v___y_2556_ = v___y_2580_;
v___y_2557_ = v___y_2581_;
v___y_2558_ = v___y_2582_;
v___y_2559_ = v___y_2583_;
v___y_2560_ = v___y_2584_;
v___y_2561_ = v___y_2585_;
v___y_2562_ = v___y_2586_;
v___y_2563_ = v___y_2587_;
v___y_2564_ = v_snd_2591_;
v___y_2565_ = v___y_2589_;
v___y_2566_ = v___y_2588_;
v___y_2567_ = v___x_2600_;
goto v___jp_2550_;
}
}
}
else
{
lean_object* v___x_2593_; 
v___x_2593_ = lean_box(0);
v___y_2551_ = v___y_2576_;
v___y_2552_ = v___y_2577_;
v___y_2553_ = v___y_2578_;
v___y_2554_ = v___y_2579_;
v___y_2555_ = v_fst_2590_;
v___y_2556_ = v___y_2580_;
v___y_2557_ = v___y_2581_;
v___y_2558_ = v___y_2582_;
v___y_2559_ = v___y_2583_;
v___y_2560_ = v___y_2584_;
v___y_2561_ = v___y_2585_;
v___y_2562_ = v___y_2586_;
v___y_2563_ = v___y_2587_;
v___y_2564_ = v_snd_2591_;
v___y_2565_ = v___y_2589_;
v___y_2566_ = v___y_2588_;
v___y_2567_ = v___x_2593_;
goto v___jp_2550_;
}
}
v___jp_2603_:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; uint8_t v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; 
v___x_2607_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
v___x_2608_ = l_Lean_Name_str___override(v___y_2606_, v___x_2607_);
v___x_2609_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2610_ = l_Lean_Name_str___override(v___x_2608_, v___x_2609_);
v___x_2611_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2612_ = l_Lean_Name_str___override(v___x_2610_, v___x_2611_);
v___x_2613_ = l_Lean_Name_str___override(v___x_2612_, v___x_2609_);
v___x_2614_ = lean_unsigned_to_nat(0u);
v___x_2615_ = l_Lean_Name_num___override(v___x_2613_, v___x_2614_);
v___x_2616_ = l_Lean_Name_str___override(v___x_2615_, v___x_2609_);
v___x_2617_ = l_Lean_Name_str___override(v___x_2616_, v___x_2611_);
v___x_2618_ = l_Lean_Name_str___override(v___x_2617_, v___x_2609_);
v___x_2619_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2620_ = l_Lean_Name_str___override(v___x_2618_, v___x_2619_);
v___x_2621_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2622_ = l_Lean_Name_str___override(v___x_2620_, v___x_2621_);
v___x_2623_ = l_Lean_Name_toString(v___x_2622_, v___y_2605_);
v___x_2624_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2625_ = lean_box(0);
v___x_2626_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_2627_ = 0;
v___x_2628_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2628_, 0, v___x_2623_);
lean_ctor_set(v___x_2628_, 1, v___x_2624_);
lean_ctor_set(v___x_2628_, 2, v___x_2625_);
lean_ctor_set(v___x_2628_, 3, v___x_2626_);
lean_ctor_set_uint8(v___x_2628_, sizeof(void*)*4, v___x_2627_);
v___x_2629_ = lean_box(0);
v___x_2630_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3);
v___x_2631_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4));
lean_inc_ref_n(v___x_2628_, 3);
v___x_2632_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2628_);
lean_ctor_set(v___x_2632_, 1, v_cmdState_2497_);
lean_ctor_set(v___x_2632_, 2, v___x_2631_);
v___x_2633_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_2625_, v___x_2632_);
v___x_2634_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_2625_, v___x_2628_);
v___x_2635_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5);
v___x_2636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2636_, 0, v___x_2628_);
lean_ctor_set(v___x_2636_, 1, v___x_2630_);
lean_ctor_set(v___x_2636_, 2, v___x_2633_);
lean_ctor_set(v___x_2636_, 3, v___x_2634_);
lean_ctor_set(v___x_2636_, 4, v___x_2635_);
v___x_2637_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2628_);
lean_ctor_set(v___x_2637_, 1, v___x_2629_);
lean_ctor_set(v___x_2637_, 2, v___y_2604_);
lean_ctor_set(v___x_2637_, 3, v___x_2636_);
lean_ctor_set(v___x_2637_, 4, v___x_2625_);
v___x_2638_ = lean_io_promise_resolve(v___x_2637_, v_prom_2498_);
lean_dec(v_prom_2498_);
v___x_2639_ = lean_box(0);
return v___x_2639_;
}
v___jp_2640_:
{
uint8_t v___x_2651_; uint8_t v___x_2652_; 
v___x_2651_ = l_IO_CancelToken_isSet(v_parseCancelTk_2500_);
v___x_2652_ = 1;
if (v___x_2651_ == 0)
{
lean_dec(v___y_2650_);
if (v_sync_2499_ == 0)
{
lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; uint8_t v___x_2658_; 
v___x_2653_ = lean_io_promise_new();
v___x_2654_ = lean_io_promise_new();
v___x_2655_ = lean_io_promise_new();
v___x_2656_ = lean_io_promise_new();
v___x_2657_ = l_Lean_internal_cmdlineSnapshots;
v___x_2658_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v___y_2649_, v___x_2657_);
lean_dec_ref(v___y_2649_);
if (v___x_2658_ == 0)
{
lean_inc(v___y_2647_);
v___y_2576_ = v___y_2641_;
v___y_2577_ = v___x_2654_;
v___y_2578_ = v___x_2655_;
v___y_2579_ = v___y_2642_;
v___y_2580_ = v___x_2651_;
v___y_2581_ = v___y_2643_;
v___y_2582_ = v___x_2656_;
v___y_2583_ = v___x_2657_;
v___y_2584_ = v___y_2644_;
v___y_2585_ = v___x_2653_;
v___y_2586_ = v___x_2652_;
v___y_2587_ = v___y_2645_;
v___y_2588_ = v___y_2646_;
v___y_2589_ = v___y_2647_;
v_fst_2590_ = v___y_2647_;
v_snd_2591_ = v___y_2648_;
goto v___jp_2575_;
}
else
{
uint8_t v___x_2659_; 
lean_inc(v___y_2647_);
v___x_2659_ = l_Lean_Parser_isTerminalCommand(v___y_2647_);
if (v___x_2659_ == 0)
{
lean_object* v___x_2660_; lean_object* v___x_2661_; 
lean_dec_ref(v___y_2648_);
v___x_2660_ = lean_box(0);
v___x_2661_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v___y_2576_ = v___y_2641_;
v___y_2577_ = v___x_2654_;
v___y_2578_ = v___x_2655_;
v___y_2579_ = v___y_2642_;
v___y_2580_ = v___x_2651_;
v___y_2581_ = v___y_2643_;
v___y_2582_ = v___x_2656_;
v___y_2583_ = v___x_2657_;
v___y_2584_ = v___y_2644_;
v___y_2585_ = v___x_2653_;
v___y_2586_ = v___x_2652_;
v___y_2587_ = v___y_2645_;
v___y_2588_ = v___y_2646_;
v___y_2589_ = v___y_2647_;
v_fst_2590_ = v___x_2660_;
v_snd_2591_ = v___x_2661_;
goto v___jp_2575_;
}
else
{
lean_inc(v___y_2647_);
v___y_2576_ = v___y_2641_;
v___y_2577_ = v___x_2654_;
v___y_2578_ = v___x_2655_;
v___y_2579_ = v___y_2642_;
v___y_2580_ = v___x_2651_;
v___y_2581_ = v___y_2643_;
v___y_2582_ = v___x_2656_;
v___y_2583_ = v___x_2657_;
v___y_2584_ = v___y_2644_;
v___y_2585_ = v___x_2653_;
v___y_2586_ = v___x_2652_;
v___y_2587_ = v___y_2645_;
v___y_2588_ = v___y_2646_;
v___y_2589_ = v___y_2647_;
v_fst_2590_ = v___y_2647_;
v_snd_2591_ = v___y_2648_;
goto v___jp_2575_;
}
}
}
else
{
lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___f_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; 
lean_dec_ref(v___y_2649_);
lean_dec_ref(v___y_2648_);
lean_dec(v___y_2647_);
v___x_2662_ = lean_box(v___x_2651_);
v___x_2663_ = lean_box(v___x_2652_);
lean_inc_ref(v_a_2502_);
v___f_2664_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8___boxed), 20, 19);
lean_closure_set(v___f_2664_, 0, v___y_2641_);
lean_closure_set(v___f_2664_, 1, v_revCmds_2501_);
lean_closure_set(v___f_2664_, 2, v___y_2642_);
lean_closure_set(v___f_2664_, 3, v___x_2662_);
lean_closure_set(v___f_2664_, 4, v_a_2502_);
lean_closure_set(v___f_2664_, 5, v___y_2644_);
lean_closure_set(v___f_2664_, 6, v___y_2646_);
lean_closure_set(v___f_2664_, 7, v___x_2663_);
lean_closure_set(v___f_2664_, 8, v___x_2548_);
lean_closure_set(v___f_2664_, 9, v___f_2547_);
lean_closure_set(v___f_2664_, 10, v___f_2546_);
lean_closure_set(v___f_2664_, 11, v___f_2545_);
lean_closure_set(v___f_2664_, 12, v___y_2645_);
lean_closure_set(v___f_2664_, 13, v_cmdState_2497_);
lean_closure_set(v___f_2664_, 14, v___x_2549_);
lean_closure_set(v___f_2664_, 15, v___y_2643_);
lean_closure_set(v___f_2664_, 16, v_prom_2498_);
lean_closure_set(v___f_2664_, 17, v_old_x3f_2495_);
lean_closure_set(v___f_2664_, 18, v_parseCancelTk_2500_);
v___x_2665_ = lean_unsigned_to_nat(0u);
v___x_2666_ = lean_io_as_task(v___f_2664_, v___x_2665_);
lean_dec_ref(v___x_2666_);
goto v___jp_2541_;
}
}
else
{
lean_dec_ref(v___y_2649_);
lean_dec(v___y_2647_);
lean_dec(v___y_2646_);
lean_dec(v___y_2645_);
lean_dec_ref(v___y_2644_);
lean_dec_ref(v___y_2643_);
lean_dec_ref(v___y_2642_);
lean_dec(v___y_2641_);
lean_dec(v_revCmds_2501_);
lean_dec_ref(v_parseCancelTk_2500_);
if (lean_obj_tag(v_old_x3f_2495_) == 1)
{
lean_object* v_val_2667_; lean_object* v___x_2668_; lean_object* v_children_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; uint8_t v___x_2672_; 
v_val_2667_ = lean_ctor_get(v_old_x3f_2495_, 0);
lean_inc(v_val_2667_);
lean_dec_ref_known(v_old_x3f_2495_, 1);
v___x_2668_ = l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__5(v_val_2667_);
v_children_2669_ = lean_ctor_get(v___x_2668_, 1);
lean_inc_ref(v_children_2669_);
lean_dec_ref(v___x_2668_);
v___x_2670_ = lean_unsigned_to_nat(0u);
v___x_2671_ = lean_array_get_size(v_children_2669_);
v___x_2672_ = lean_nat_dec_lt(v___x_2670_, v___x_2671_);
if (v___x_2672_ == 0)
{
lean_dec_ref(v_children_2669_);
v___y_2604_ = v___y_2648_;
v___y_2605_ = v___x_2652_;
v___y_2606_ = v___y_2650_;
goto v___jp_2603_;
}
else
{
lean_object* v___x_2673_; size_t v___x_2674_; size_t v___x_2675_; lean_object* v___x_2676_; 
v___x_2673_ = lean_box(0);
v___x_2674_ = ((size_t)0ULL);
v___x_2675_ = lean_usize_of_nat(v___x_2671_);
v___x_2676_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_children_2669_, v___x_2674_, v___x_2675_, v___x_2673_);
lean_dec_ref(v_children_2669_);
v___y_2604_ = v___y_2648_;
v___y_2605_ = v___x_2652_;
v___y_2606_ = v___y_2650_;
goto v___jp_2603_;
}
}
else
{
lean_dec(v_old_x3f_2495_);
v___y_2604_ = v___y_2648_;
v___y_2605_ = v___x_2652_;
v___y_2606_ = v___y_2650_;
goto v___jp_2603_;
}
}
}
v___jp_2678_:
{
lean_object* v_env_2679_; lean_object* v_scopes_2680_; lean_object* v___x_2681_; lean_object* v_opts_2682_; lean_object* v_currNamespace_2683_; lean_object* v_openDecls_2684_; lean_object* v___x_2685_; lean_object* v___f_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v_snd_2690_; 
v_env_2679_ = lean_ctor_get(v_cmdState_2497_, 0);
v_scopes_2680_ = lean_ctor_get(v_cmdState_2497_, 2);
v___x_2681_ = l_List_head_x21___redArg(v___x_2548_, v_scopes_2680_);
v_opts_2682_ = lean_ctor_get(v___x_2681_, 1);
lean_inc_ref_n(v_opts_2682_, 2);
v_currNamespace_2683_ = lean_ctor_get(v___x_2681_, 2);
lean_inc(v_currNamespace_2683_);
v_openDecls_2684_ = lean_ctor_get(v___x_2681_, 3);
lean_inc(v_openDecls_2684_);
lean_dec(v___x_2681_);
lean_inc_ref(v_env_2679_);
v___x_2685_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2685_, 0, v_env_2679_);
lean_ctor_set(v___x_2685_, 1, v_opts_2682_);
lean_ctor_set(v___x_2685_, 2, v_currNamespace_2683_);
lean_ctor_set(v___x_2685_, 3, v_openDecls_2684_);
lean_inc_ref(v_parserState_2496_);
lean_inc_ref(v_a_2502_);
v___f_2686_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2686_, 0, v_a_2502_);
lean_closure_set(v___f_2686_, 1, v___x_2685_);
lean_closure_set(v___f_2686_, 2, v_parserState_2496_);
v___x_2687_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__7));
v___x_2688_ = lean_box(0);
v___x_2689_ = lean_profileit(v___x_2687_, v_opts_2682_, v___f_2686_, v___x_2688_);
v_snd_2690_ = lean_ctor_get(v___x_2689_, 1);
lean_inc(v_snd_2690_);
if (lean_obj_tag(v_old_x3f_2495_) == 1)
{
lean_object* v_val_2691_; lean_object* v_fst_2692_; lean_object* v_fst_2693_; lean_object* v_snd_2694_; lean_object* v_pos_2695_; lean_object* v_toSnapshot_2696_; lean_object* v_stx_2697_; lean_object* v_parserState_2698_; lean_object* v_elabSnap_2699_; lean_object* v_nextCmdSnap_x3f_2700_; uint8_t v___x_2701_; 
v_val_2691_ = lean_ctor_get(v_old_x3f_2495_, 0);
v_fst_2692_ = lean_ctor_get(v___x_2689_, 0);
lean_inc_n(v_fst_2692_, 2);
lean_dec(v___x_2689_);
v_fst_2693_ = lean_ctor_get(v_snd_2690_, 0);
lean_inc(v_fst_2693_);
v_snd_2694_ = lean_ctor_get(v_snd_2690_, 1);
lean_inc(v_snd_2694_);
lean_dec(v_snd_2690_);
v_pos_2695_ = lean_ctor_get(v_parserState_2496_, 0);
lean_inc(v_pos_2695_);
lean_dec_ref(v_parserState_2496_);
v_toSnapshot_2696_ = lean_ctor_get(v_val_2691_, 0);
v_stx_2697_ = lean_ctor_get(v_val_2691_, 1);
v_parserState_2698_ = lean_ctor_get(v_val_2691_, 2);
v_elabSnap_2699_ = lean_ctor_get(v_val_2691_, 3);
v_nextCmdSnap_x3f_2700_ = lean_ctor_get(v_val_2691_, 4);
lean_inc(v_stx_2697_);
v___x_2701_ = l_Lean_Syntax_eqWithInfo(v_fst_2692_, v_stx_2697_);
if (v___x_2701_ == 0)
{
if (!lean_is_scalar(v_nextCmdSnap_x3f_2700_))
{
lean_object* v_val_2702_; lean_object* v___x_2703_; 
v_val_2702_ = lean_ctor_get(v_nextCmdSnap_x3f_2700_, 0);
lean_inc(v_val_2702_);
v___x_2703_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___x_2677_, v_val_2702_);
lean_inc_ref(v_opts_2682_);
lean_inc(v_fst_2693_);
lean_inc(v_fst_2692_);
v___y_2641_ = v_fst_2692_;
v___y_2642_ = v_fst_2693_;
v___y_2643_ = v_opts_2682_;
v___y_2644_ = v_snd_2694_;
v___y_2645_ = v_pos_2695_;
v___y_2646_ = v___x_2688_;
v___y_2647_ = v_fst_2692_;
v___y_2648_ = v_fst_2693_;
v___y_2649_ = v_opts_2682_;
v___y_2650_ = v___x_2688_;
goto v___jp_2640_;
}
else
{
lean_inc_ref(v_opts_2682_);
lean_inc(v_fst_2693_);
lean_inc(v_fst_2692_);
v___y_2641_ = v_fst_2692_;
v___y_2642_ = v_fst_2693_;
v___y_2643_ = v_opts_2682_;
v___y_2644_ = v_snd_2694_;
v___y_2645_ = v_pos_2695_;
v___y_2646_ = v___x_2688_;
v___y_2647_ = v_fst_2692_;
v___y_2648_ = v_fst_2693_;
v___y_2649_ = v_opts_2682_;
v___y_2650_ = v___x_2688_;
goto v___jp_2640_;
}
}
else
{
lean_inc(v_val_2691_);
lean_dec(v_pos_2695_);
lean_dec(v_snd_2694_);
lean_dec(v_fst_2692_);
lean_dec_ref_known(v_old_x3f_2495_, 1);
lean_dec_ref(v_opts_2682_);
lean_dec_ref(v_parseCancelTk_2500_);
lean_dec_ref(v_cmdState_2497_);
if (lean_obj_tag(v_nextCmdSnap_x3f_2700_) == 1)
{
lean_object* v_val_2704_; 
lean_inc_ref(v_nextCmdSnap_x3f_2700_);
lean_inc_ref(v_elabSnap_2699_);
lean_inc_ref(v_parserState_2698_);
lean_inc(v_stx_2697_);
lean_inc_ref(v_toSnapshot_2696_);
lean_dec(v_val_2691_);
v_val_2704_ = lean_ctor_get(v_nextCmdSnap_x3f_2700_, 0);
lean_inc(v_val_2704_);
lean_dec_ref_known(v_nextCmdSnap_x3f_2700_, 1);
v_toSnapshot_2505_ = v_toSnapshot_2696_;
v_stx_2506_ = v_stx_2697_;
v_parserState_2507_ = v_parserState_2698_;
v_elabSnap_2508_ = v_elabSnap_2699_;
v_val_2509_ = v_val_2704_;
v_newParserState_2510_ = v_fst_2693_;
goto v___jp_2504_;
}
else
{
lean_object* v___x_2705_; 
lean_dec(v_fst_2693_);
lean_dec(v_revCmds_2501_);
v___x_2705_ = lean_io_promise_resolve(v_val_2691_, v_prom_2498_);
lean_dec(v_prom_2498_);
return v___x_2705_;
}
}
}
else
{
lean_object* v_fst_2706_; lean_object* v_fst_2707_; lean_object* v_snd_2708_; lean_object* v_pos_2709_; 
v_fst_2706_ = lean_ctor_get(v___x_2689_, 0);
lean_inc_n(v_fst_2706_, 2);
lean_dec(v___x_2689_);
v_fst_2707_ = lean_ctor_get(v_snd_2690_, 0);
lean_inc_n(v_fst_2707_, 2);
v_snd_2708_ = lean_ctor_get(v_snd_2690_, 1);
lean_inc(v_snd_2708_);
lean_dec(v_snd_2690_);
v_pos_2709_ = lean_ctor_get(v_parserState_2496_, 0);
lean_inc(v_pos_2709_);
lean_dec_ref(v_parserState_2496_);
lean_inc_ref(v_opts_2682_);
v___y_2641_ = v_fst_2706_;
v___y_2642_ = v_fst_2707_;
v___y_2643_ = v_opts_2682_;
v___y_2644_ = v_snd_2708_;
v___y_2645_ = v_pos_2709_;
v___y_2646_ = v___x_2688_;
v___y_2647_ = v_fst_2706_;
v___y_2648_ = v_fst_2707_;
v___y_2649_ = v_opts_2682_;
v___y_2650_ = v___x_2688_;
goto v___jp_2640_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0(lean_object* v_oldResult_2726_, lean_object* v_stx_2727_, lean_object* v_revCmds_2728_, lean_object* v_newParserState_2729_, lean_object* v_val_2730_, uint8_t v_sync_2731_, lean_object* v_val_2732_, lean_object* v_a_2733_, lean_object* v_oldNext_2734_){
_start:
{
lean_object* v_cmdState_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
v_cmdState_2736_ = lean_ctor_get(v_oldResult_2726_, 1);
lean_inc_ref(v_cmdState_2736_);
lean_dec_ref(v_oldResult_2726_);
v___x_2737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2737_, 0, v_oldNext_2734_);
v___x_2738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2738_, 0, v_stx_2727_);
lean_ctor_set(v___x_2738_, 1, v_revCmds_2728_);
v___x_2739_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2737_, v_newParserState_2729_, v_cmdState_2736_, v_val_2730_, v_sync_2731_, v_val_2732_, v___x_2738_, v_a_2733_);
return v___x_2739_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___boxed(lean_object** _args){
lean_object* v___x_2740_ = _args[0];
lean_object* v_val_2741_ = _args[1];
lean_object* v_fst_2742_ = _args[2];
lean_object* v_revCmds_2743_ = _args[3];
lean_object* v_fst_2744_ = _args[4];
lean_object* v_val_2745_ = _args[5];
lean_object* v_a_2746_ = _args[6];
lean_object* v_snd_2747_ = _args[7];
lean_object* v___x_2748_ = _args[8];
lean_object* v___x_2749_ = _args[9];
lean_object* v_fst_2750_ = _args[10];
lean_object* v_val_2751_ = _args[11];
lean_object* v_val_2752_ = _args[12];
lean_object* v___x_2753_ = _args[13];
lean_object* v___f_2754_ = _args[14];
lean_object* v___f_2755_ = _args[15];
lean_object* v___f_2756_ = _args[16];
lean_object* v_pos_2757_ = _args[17];
lean_object* v_cmdState_2758_ = _args[18];
lean_object* v_val_2759_ = _args[19];
lean_object* v___x_2760_ = _args[20];
lean_object* v_opts_2761_ = _args[21];
lean_object* v___x_2762_ = _args[22];
lean_object* v_snd_2763_ = _args[23];
lean_object* v_prom_2764_ = _args[24];
lean_object* v_old_x3f_2765_ = _args[25];
lean_object* v_parseCancelTk_2766_ = _args[26];
lean_object* v_next_x3f_2767_ = _args[27];
lean_object* v___y_2768_ = _args[28];
_start:
{
uint8_t v_val_36743__boxed_2769_; uint8_t v___x_36746__boxed_2770_; lean_object* v_res_2771_; 
v_val_36743__boxed_2769_ = lean_unbox(v_val_2745_);
v___x_36746__boxed_2770_ = lean_unbox(v___x_2749_);
v_res_2771_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2740_, v_val_2741_, v_fst_2742_, v_revCmds_2743_, v_fst_2744_, v_val_36743__boxed_2769_, v_a_2746_, v_snd_2747_, v___x_2748_, v___x_36746__boxed_2770_, v_fst_2750_, v_val_2751_, v_val_2752_, v___x_2753_, v___f_2754_, v___f_2755_, v___f_2756_, v_pos_2757_, v_cmdState_2758_, v_val_2759_, v___x_2760_, v_opts_2761_, v___x_2762_, v_snd_2763_, v_prom_2764_, v_old_x3f_2765_, v_parseCancelTk_2766_, v_next_x3f_2767_);
lean_dec(v_prom_2764_);
lean_dec_ref(v___x_2762_);
lean_dec_ref(v_opts_2761_);
lean_dec(v_val_2752_);
lean_dec_ref(v_a_2746_);
lean_dec(v_val_2741_);
return v_res_2771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___boxed(lean_object* v_old_x3f_2772_, lean_object* v_parserState_2773_, lean_object* v_cmdState_2774_, lean_object* v_prom_2775_, lean_object* v_sync_2776_, lean_object* v_parseCancelTk_2777_, lean_object* v_revCmds_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_){
_start:
{
uint8_t v_sync_boxed_2781_; lean_object* v_res_2782_; 
v_sync_boxed_2781_ = lean_unbox(v_sync_2776_);
v_res_2782_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v_old_x3f_2772_, v_parserState_2773_, v_cmdState_2774_, v_prom_2775_, v_sync_boxed_2781_, v_parseCancelTk_2777_, v_revCmds_2778_, v_a_2779_);
lean_dec_ref(v_a_2779_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6(lean_object* v_as_2783_, size_t v_i_2784_, size_t v_stop_2785_, lean_object* v_b_2786_, lean_object* v___y_2787_){
_start:
{
lean_object* v___x_2789_; 
v___x_2789_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_as_2783_, v_i_2784_, v_stop_2785_, v_b_2786_);
return v___x_2789_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___boxed(lean_object* v_as_2790_, lean_object* v_i_2791_, lean_object* v_stop_2792_, lean_object* v_b_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_){
_start:
{
size_t v_i_boxed_2796_; size_t v_stop_boxed_2797_; lean_object* v_res_2798_; 
v_i_boxed_2796_ = lean_unbox_usize(v_i_2791_);
lean_dec(v_i_2791_);
v_stop_boxed_2797_ = lean_unbox_usize(v_stop_2792_);
lean_dec(v_stop_2792_);
v_res_2798_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6(v_as_2790_, v_i_boxed_2796_, v_stop_boxed_2797_, v_b_2793_, v___y_2794_);
lean_dec_ref(v___y_2794_);
lean_dec_ref(v_as_2790_);
return v_res_2798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(lean_object* v_opts_2799_, lean_object* v_opt_2800_){
_start:
{
lean_object* v_name_2801_; lean_object* v_map_2802_; lean_object* v___x_2803_; 
v_name_2801_ = lean_ctor_get(v_opt_2800_, 0);
v_map_2802_ = lean_ctor_get(v_opts_2799_, 0);
v___x_2803_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2802_, v_name_2801_);
if (!lean_is_scalar(v___x_2803_))
{
lean_object* v_val_2805_; lean_object* v___x_2807_; uint8_t v_isShared_2808_; uint8_t v_isSharedCheck_2814_; 
v_val_2805_ = lean_ctor_get(v___x_2803_, 0);
v_isSharedCheck_2814_ = !lean_is_exclusive(v___x_2803_);
if (v_isSharedCheck_2814_ == 0)
{
v___x_2807_ = v___x_2803_;
v_isShared_2808_ = v_isSharedCheck_2814_;
goto v_resetjp_2806_;
}
else
{
lean_inc(v_val_2805_);
lean_dec(v___x_2803_);
v___x_2807_ = lean_box(0);
v_isShared_2808_ = v_isSharedCheck_2814_;
goto v_resetjp_2806_;
}
v_resetjp_2806_:
{
if (lean_obj_tag(v_val_2805_) == 0)
{
lean_object* v_v_2809_; lean_object* v___x_2811_; 
v_v_2809_ = lean_ctor_get(v_val_2805_, 0);
lean_inc_ref(v_v_2809_);
lean_dec_ref_known(v_val_2805_, 1);
if (v_isShared_2808_ == 0)
{
lean_ctor_set(v___x_2807_, 0, v_v_2809_);
v___x_2811_ = v___x_2807_;
goto v_reusejp_2810_;
}
else
{
lean_object* v_reuseFailAlloc_2812_; 
v_reuseFailAlloc_2812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2812_, 0, v_v_2809_);
v___x_2811_ = v_reuseFailAlloc_2812_;
goto v_reusejp_2810_;
}
v_reusejp_2810_:
{
return v___x_2811_;
}
}
else
{
lean_object* v___x_2813_; 
lean_del_object(v___x_2807_);
lean_dec(v_val_2805_);
v___x_2813_ = lean_box(0);
return v___x_2813_;
}
}
}
else
{
lean_object* v___x_2804_; 
v___x_2804_ = lean_box(0);
return v___x_2804_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0___boxed(lean_object* v_opts_2815_, lean_object* v_opt_2816_){
_start:
{
lean_object* v_res_2817_; 
v_res_2817_ = l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(v_opts_2815_, v_opt_2816_);
lean_dec_ref(v_opt_2816_);
lean_dec_ref(v_opts_2815_);
return v_res_2817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__0(lean_object* v___x_2818_, lean_object* v_x_2819_){
_start:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; 
v___x_2820_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2818_);
v___x_2821_ = lean_box(0);
v___x_2822_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2822_, 0, v_x_2819_);
lean_ctor_set(v___x_2822_, 1, v___x_2820_);
lean_ctor_set(v___x_2822_, 2, v___x_2821_);
return v___x_2822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(lean_object* v_setupImports_2832_, lean_object* v_stx_2833_, lean_object* v_origStx_2834_, lean_object* v_toProcessingContext_2835_, lean_object* v_fileMap_2836_, lean_object* v_parserState_2837_, lean_object* v_a_2838_, lean_object* v___x_2839_, lean_object* v___x_2840_, lean_object* v___x_2841_, lean_object* v___x_2842_, lean_object* v___y_2843_){
_start:
{
lean_object* v_toProcessingContext_2845_; lean_object* v___x_2846_; 
v_toProcessingContext_2845_ = lean_ctor_get(v___y_2843_, 0);
lean_inc_ref(v_toProcessingContext_2845_);
lean_inc(v_stx_2833_);
v___x_2846_ = lean_apply_3(v_setupImports_2832_, v_stx_2833_, v_toProcessingContext_2845_, lean_box(0));
if (lean_ptr_tag(v___x_2846_) == 0)
{
lean_object* v_a_2847_; lean_object* v___x_2849_; uint8_t v_isShared_2850_; uint8_t v_isSharedCheck_3043_; 
v_a_2847_ = lean_ctor_get(v___x_2846_, 0);
v_isSharedCheck_3043_ = !lean_is_exclusive(v___x_2846_);
if (v_isSharedCheck_3043_ == 0)
{
v___x_2849_ = v___x_2846_;
v_isShared_2850_ = v_isSharedCheck_3043_;
goto v_resetjp_2848_;
}
else
{
lean_inc(v_a_2847_);
lean_dec(v___x_2846_);
v___x_2849_ = lean_box(0);
v_isShared_2850_ = v_isSharedCheck_3043_;
goto v_resetjp_2848_;
}
v_resetjp_2848_:
{
if (lean_obj_tag(v_a_2847_) == 0)
{
lean_object* v_a_2851_; lean_object* v___x_2853_; 
lean_dec_ref(v___x_2842_);
lean_dec(v___x_2840_);
lean_dec(v___x_2839_);
lean_dec_ref(v_parserState_2837_);
lean_dec_ref(v_fileMap_2836_);
lean_dec_ref(v_toProcessingContext_2835_);
lean_dec(v_origStx_2834_);
lean_dec(v_stx_2833_);
v_a_2851_ = lean_ctor_get(v_a_2847_, 0);
lean_inc(v_a_2851_);
lean_dec_ref_known(v_a_2847_, 1);
if (v_isShared_2850_ == 0)
{
lean_ctor_set(v___x_2849_, 0, v_a_2851_);
v___x_2853_ = v___x_2849_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v_a_2851_);
v___x_2853_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
return v___x_2853_;
}
}
else
{
lean_object* v_a_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_3042_; 
v_a_2855_ = lean_ctor_get(v_a_2847_, 0);
v_isSharedCheck_3042_ = !lean_is_exclusive(v_a_2847_);
if (v_isSharedCheck_3042_ == 0)
{
v___x_2857_ = v_a_2847_;
v_isShared_2858_ = v_isSharedCheck_3042_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_a_2855_);
lean_dec(v_a_2847_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_3042_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
lean_object* v___x_2859_; lean_object* v_mainModuleName_2860_; lean_object* v_package_x3f_2861_; uint8_t v_isModule_2862_; lean_object* v_imports_2863_; lean_object* v_opts_2864_; uint32_t v_trustLevel_2865_; lean_object* v_importArts_2866_; lean_object* v_plugins_2867_; double v___x_2868_; double v___x_2869_; double v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; uint8_t v___x_2873_; lean_object* v___x_2875_; 
v___x_2859_ = lean_io_mono_nanos_now();
v_mainModuleName_2860_ = lean_ctor_get(v_a_2855_, 0);
lean_inc(v_mainModuleName_2860_);
v_package_x3f_2861_ = lean_ctor_get(v_a_2855_, 1);
lean_inc(v_package_x3f_2861_);
v_isModule_2862_ = lean_ctor_get_uint8(v_a_2855_, sizeof(void*)*6 + 4);
v_imports_2863_ = lean_ctor_get(v_a_2855_, 2);
lean_inc_ref(v_imports_2863_);
v_opts_2864_ = lean_ctor_get(v_a_2855_, 3);
lean_inc_ref(v_opts_2864_);
v_trustLevel_2865_ = lean_ctor_get_uint32(v_a_2855_, sizeof(void*)*6);
v_importArts_2866_ = lean_ctor_get(v_a_2855_, 4);
lean_inc(v_importArts_2866_);
v_plugins_2867_ = lean_ctor_get(v_a_2855_, 5);
lean_inc_ref(v_plugins_2867_);
lean_dec(v_a_2855_);
v___x_2868_ = lean_float_of_nat(v___x_2859_);
lean_dec(v___x_2859_);
v___x_2869_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2870_ = lean_float_div(v___x_2868_, v___x_2869_);
v___x_2871_ = l_Lean_Elab_HeaderSyntax_startPos(v_stx_2833_);
v___x_2872_ = l_Lean_MessageLog_empty;
v___x_2873_ = 1;
lean_inc(v_stx_2833_);
if (v_isShared_2858_ == 0)
{
lean_ctor_set(v___x_2857_, 0, v_stx_2833_);
v___x_2875_ = v___x_2857_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_3041_; 
v_reuseFailAlloc_3041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3041_, 0, v_stx_2833_);
v___x_2875_ = v_reuseFailAlloc_3041_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
lean_object* v___x_2876_; lean_object* v___x_2877_; 
v___x_2876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2876_, 0, v_origStx_2834_);
lean_inc_ref(v___x_2875_);
lean_inc_ref(v_opts_2864_);
v___x_2877_ = l_Lean_Elab_processHeaderCore(v___x_2871_, v_imports_2863_, v_isModule_2862_, v_opts_2864_, v___x_2872_, v_toProcessingContext_2835_, v_trustLevel_2865_, v_plugins_2867_, v___x_2873_, v_mainModuleName_2860_, v_package_x3f_2861_, v_importArts_2866_, v___x_2875_, v___x_2876_);
if (lean_ptr_tag(v___x_2877_) == 0)
{
lean_object* v_a_2878_; lean_object* v___x_2880_; uint8_t v_isShared_2881_; uint8_t v_isSharedCheck_3032_; 
v_a_2878_ = lean_ctor_get(v___x_2877_, 0);
v_isSharedCheck_3032_ = !lean_is_exclusive(v___x_2877_);
if (v_isSharedCheck_3032_ == 0)
{
v___x_2880_ = v___x_2877_;
v_isShared_2881_ = v_isSharedCheck_3032_;
goto v_resetjp_2879_;
}
else
{
lean_inc(v_a_2878_);
lean_dec(v___x_2877_);
v___x_2880_ = lean_box(0);
v_isShared_2881_ = v_isSharedCheck_3032_;
goto v_resetjp_2879_;
}
v_resetjp_2879_:
{
lean_object* v_fst_2882_; lean_object* v_snd_2883_; lean_object* v___x_2885_; uint8_t v_isShared_2886_; uint8_t v_isSharedCheck_3031_; 
v_fst_2882_ = lean_ctor_get(v_a_2878_, 0);
v_snd_2883_ = lean_ctor_get(v_a_2878_, 1);
v_isSharedCheck_3031_ = !lean_is_exclusive(v_a_2878_);
if (v_isSharedCheck_3031_ == 0)
{
v___x_2885_ = v_a_2878_;
v_isShared_2886_ = v_isSharedCheck_3031_;
goto v_resetjp_2884_;
}
else
{
lean_inc(v_snd_2883_);
lean_inc(v_fst_2882_);
lean_dec(v_a_2878_);
v___x_2885_ = lean_box(0);
v_isShared_2886_ = v_isSharedCheck_3031_;
goto v_resetjp_2884_;
}
v_resetjp_2884_:
{
lean_object* v___x_2887_; double v___x_2888_; double v___x_2889_; lean_object* v___x_2890_; uint8_t v___x_2891_; lean_object* v___y_2893_; lean_object* v___y_2894_; lean_object* v___y_2895_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v_traceState_2907_; 
v___x_2887_ = lean_io_mono_nanos_now();
v___x_2888_ = lean_float_of_nat(v___x_2887_);
lean_dec(v___x_2887_);
v___x_2889_ = lean_float_div(v___x_2888_, v___x_2869_);
lean_inc(v_snd_2883_);
v___x_2890_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_2883_);
v___x_2891_ = l_Lean_MessageLog_hasErrors(v_snd_2883_);
if (v___x_2891_ == 0)
{
lean_object* v___x_3000_; lean_object* v___x_3001_; 
lean_del_object(v___x_2849_);
lean_dec_ref(v___x_2842_);
v___x_3000_ = l_Lean_trace_profiler_output;
v___x_3001_ = l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(v_opts_2864_, v___x_3000_);
if (!lean_is_scalar(v___x_3001_))
{
lean_dec_ref_known(v___x_3001_, 1);
goto v___jp_2984_;
}
else
{
lean_object* v___x_3002_; uint8_t v___x_3003_; 
v___x_3002_ = l_Lean_trace_profiler_serve;
v___x_3003_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2864_, v___x_3002_);
if (v___x_3003_ == 0)
{
lean_object* v___x_3004_; 
v___x_3004_ = l_Lean_instInhabitedTraceState_default;
v_traceState_2907_ = v___x_3004_;
goto v___jp_2906_;
}
else
{
goto v___jp_2984_;
}
}
}
else
{
lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; uint64_t v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; size_t v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3029_; 
lean_del_object(v___x_2885_);
lean_dec(v_snd_2883_);
lean_dec(v_fst_2882_);
lean_del_object(v___x_2880_);
lean_dec_ref(v___x_2875_);
lean_dec_ref(v_opts_2864_);
lean_dec(v___x_2840_);
lean_dec_ref(v_parserState_2837_);
lean_dec_ref(v_fileMap_2836_);
lean_dec(v_stx_2833_);
v___x_3005_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_3006_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3007_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_2839_, 2);
v___x_3008_ = l_Lean_Name_num___override(v___x_3007_, v___x_2839_);
v___x_3009_ = l_Lean_Name_str___override(v___x_3008_, v___x_3005_);
v___x_3010_ = l_Lean_Name_str___override(v___x_3009_, v___x_3006_);
v___x_3011_ = l_Lean_Name_str___override(v___x_3010_, v___x_3005_);
v___x_3012_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3013_ = l_Lean_Name_str___override(v___x_3011_, v___x_3012_);
v___x_3014_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0));
v___x_3015_ = l_Lean_Name_str___override(v___x_3013_, v___x_3014_);
v___x_3016_ = l_Lean_Name_toString(v___x_3015_, v___x_2873_);
v___x_3017_ = lean_box(0);
v___x_3018_ = 0ULL;
v___x_3019_ = lean_unsigned_to_nat(32u);
v___x_3020_ = lean_mk_empty_array_with_capacity(v___x_3019_);
v___x_3021_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3022_ = ((size_t)5ULL);
v___x_3023_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3023_, 0, v___x_3021_);
lean_ctor_set(v___x_3023_, 1, v___x_3020_);
lean_ctor_set(v___x_3023_, 2, v___x_2839_);
lean_ctor_set(v___x_3023_, 3, v___x_2839_);
lean_ctor_set_usize(v___x_3023_, 4, v___x_3022_);
v___x_3024_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3024_, 0, v___x_3023_);
lean_ctor_set_uint64(v___x_3024_, sizeof(void*)*1, v___x_3018_);
v___x_3025_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3025_, 0, v___x_3016_);
lean_ctor_set(v___x_3025_, 1, v___x_2890_);
lean_ctor_set(v___x_3025_, 2, v___x_3017_);
lean_ctor_set(v___x_3025_, 3, v___x_3024_);
lean_ctor_set_uint8(v___x_3025_, sizeof(void*)*4, v___x_2891_);
v___x_3026_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2842_);
v___x_3027_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3027_, 0, v___x_3025_);
lean_ctor_set(v___x_3027_, 1, v___x_3026_);
lean_ctor_set(v___x_3027_, 2, v___x_3017_);
if (v_isShared_2850_ == 0)
{
lean_ctor_set(v___x_2849_, 0, v___x_3027_);
v___x_3029_ = v___x_2849_;
goto v_reusejp_3028_;
}
else
{
lean_object* v_reuseFailAlloc_3030_; 
v_reuseFailAlloc_3030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3030_, 0, v___x_3027_);
v___x_3029_ = v_reuseFailAlloc_3030_;
goto v_reusejp_3028_;
}
v_reusejp_3028_:
{
return v___x_3029_;
}
}
v___jp_2892_:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2904_; 
v___x_2899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2899_, 0, v___y_2898_);
v___x_2900_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2900_, 0, v___y_2893_);
lean_ctor_set(v___x_2900_, 1, v___x_2890_);
lean_ctor_set(v___x_2900_, 2, v___x_2899_);
lean_ctor_set(v___x_2900_, 3, v___y_2897_);
lean_ctor_set_uint8(v___x_2900_, sizeof(void*)*4, v___x_2891_);
v___x_2901_ = l_Lean_Language_SnapshotTask_finished___redArg(v___y_2895_, v___x_2900_);
v___x_2902_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2902_, 0, v___y_2894_);
lean_ctor_set(v___x_2902_, 1, v___x_2901_);
lean_ctor_set(v___x_2902_, 2, v___y_2896_);
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 0, v___x_2902_);
v___x_2904_ = v___x_2880_;
goto v_reusejp_2903_;
}
else
{
lean_object* v_reuseFailAlloc_2905_; 
v_reuseFailAlloc_2905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2905_, 0, v___x_2902_);
v___x_2904_ = v_reuseFailAlloc_2905_;
goto v_reusejp_2903_;
}
v_reusejp_2903_:
{
return v___x_2904_;
}
}
v___jp_2906_:
{
lean_object* v___x_2908_; 
v___x_2908_ = l_Lean_Language_Lean_reparseOptions(v_opts_2864_);
if (lean_ptr_tag(v___x_2908_) == 0)
{
lean_object* v_a_2909_; lean_object* v___x_2910_; lean_object* v_env_2911_; lean_object* v_messages_2912_; lean_object* v_scopes_2913_; lean_object* v_usedQuotCtxts_2914_; lean_object* v_nextMacroScope_2915_; lean_object* v_maxRecDepth_2916_; lean_object* v_ngen_2917_; lean_object* v_auxDeclNGen_2918_; lean_object* v_snapshotTasks_2919_; lean_object* v_prevLinterStates_2920_; lean_object* v_codeQualityEntryTasks_2921_; lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2973_; 
v_a_2909_ = lean_ctor_get(v___x_2908_, 0);
lean_inc(v_a_2909_);
lean_dec_ref_known(v___x_2908_, 1);
lean_inc(v_fst_2882_);
v___x_2910_ = l_Lean_Elab_Command_mkState(v_fst_2882_, v_snd_2883_, v_a_2909_);
v_env_2911_ = lean_ctor_get(v___x_2910_, 0);
v_messages_2912_ = lean_ctor_get(v___x_2910_, 1);
v_scopes_2913_ = lean_ctor_get(v___x_2910_, 2);
v_usedQuotCtxts_2914_ = lean_ctor_get(v___x_2910_, 3);
v_nextMacroScope_2915_ = lean_ctor_get(v___x_2910_, 4);
v_maxRecDepth_2916_ = lean_ctor_get(v___x_2910_, 5);
v_ngen_2917_ = lean_ctor_get(v___x_2910_, 6);
v_auxDeclNGen_2918_ = lean_ctor_get(v___x_2910_, 7);
v_snapshotTasks_2919_ = lean_ctor_get(v___x_2910_, 10);
v_prevLinterStates_2920_ = lean_ctor_get(v___x_2910_, 11);
v_codeQualityEntryTasks_2921_ = lean_ctor_get(v___x_2910_, 12);
v_isSharedCheck_2973_ = !lean_is_exclusive(v___x_2910_);
if (v_isSharedCheck_2973_ == 0)
{
lean_object* v_unused_2974_; lean_object* v_unused_2975_; 
v_unused_2974_ = lean_ctor_get(v___x_2910_, 9);
lean_dec(v_unused_2974_);
v_unused_2975_ = lean_ctor_get(v___x_2910_, 8);
lean_dec(v_unused_2975_);
v___x_2923_ = v___x_2910_;
v_isShared_2924_ = v_isSharedCheck_2973_;
goto v_resetjp_2922_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2921_);
lean_inc(v_prevLinterStates_2920_);
lean_inc(v_snapshotTasks_2919_);
lean_inc(v_auxDeclNGen_2918_);
lean_inc(v_ngen_2917_);
lean_inc(v_maxRecDepth_2916_);
lean_inc(v_nextMacroScope_2915_);
lean_inc(v_usedQuotCtxts_2914_);
lean_inc(v_scopes_2913_);
lean_inc(v_messages_2912_);
lean_inc(v_env_2911_);
lean_dec(v___x_2910_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2973_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2933_; 
v___x_2925_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2926_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(v_fst_2882_, v_fileMap_2836_, v_stx_2833_);
v___x_2927_ = lean_unsigned_to_nat(1u);
v___x_2928_ = lean_mk_empty_array_with_capacity(v___x_2927_);
v___x_2929_ = lean_array_push(v___x_2928_, v___x_2926_);
v___x_2930_ = l_Lean_Array_toPArray_x27___redArg(v___x_2929_);
lean_dec_ref(v___x_2929_);
lean_inc_ref(v___x_2930_);
v___x_2931_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2931_, 0, v___x_2925_);
lean_ctor_set(v___x_2931_, 1, v___x_2925_);
lean_ctor_set(v___x_2931_, 2, v___x_2930_);
lean_ctor_set_uint8(v___x_2931_, sizeof(void*)*3, v___x_2873_);
if (v_isShared_2924_ == 0)
{
lean_ctor_set(v___x_2923_, 9, v_traceState_2907_);
lean_ctor_set(v___x_2923_, 8, v___x_2931_);
v___x_2933_ = v___x_2923_;
goto v_reusejp_2932_;
}
else
{
lean_object* v_reuseFailAlloc_2972_; 
v_reuseFailAlloc_2972_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2972_, 0, v_env_2911_);
lean_ctor_set(v_reuseFailAlloc_2972_, 1, v_messages_2912_);
lean_ctor_set(v_reuseFailAlloc_2972_, 2, v_scopes_2913_);
lean_ctor_set(v_reuseFailAlloc_2972_, 3, v_usedQuotCtxts_2914_);
lean_ctor_set(v_reuseFailAlloc_2972_, 4, v_nextMacroScope_2915_);
lean_ctor_set(v_reuseFailAlloc_2972_, 5, v_maxRecDepth_2916_);
lean_ctor_set(v_reuseFailAlloc_2972_, 6, v_ngen_2917_);
lean_ctor_set(v_reuseFailAlloc_2972_, 7, v_auxDeclNGen_2918_);
lean_ctor_set(v_reuseFailAlloc_2972_, 8, v___x_2931_);
lean_ctor_set(v_reuseFailAlloc_2972_, 9, v_traceState_2907_);
lean_ctor_set(v_reuseFailAlloc_2972_, 10, v_snapshotTasks_2919_);
lean_ctor_set(v_reuseFailAlloc_2972_, 11, v_prevLinterStates_2920_);
lean_ctor_set(v_reuseFailAlloc_2972_, 12, v_codeQualityEntryTasks_2921_);
v___x_2933_ = v_reuseFailAlloc_2972_;
goto v_reusejp_2932_;
}
v_reusejp_2932_:
{
lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; size_t v___x_2946_; lean_object* v___x_2947_; lean_object* v_size_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; uint64_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2965_; 
v___x_2934_ = lean_io_promise_new();
v___x_2935_ = l_IO_CancelToken_new();
v___x_2936_ = lean_box(0);
v___x_2937_ = lean_box(0);
lean_inc_ref(v___x_2935_);
lean_inc(v___x_2934_);
lean_inc_ref(v___x_2933_);
v___x_2938_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2936_, v_parserState_2837_, v___x_2933_, v___x_2934_, v___x_2873_, v___x_2935_, v___x_2937_, v_a_2838_);
v___x_2939_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2940_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2941_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_2839_, 3);
v___x_2942_ = l_Lean_Name_num___override(v___x_2941_, v___x_2839_);
v___x_2943_ = lean_unsigned_to_nat(32u);
v___x_2944_ = lean_mk_empty_array_with_capacity(v___x_2943_);
v___x_2945_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_2946_ = ((size_t)5ULL);
v___x_2947_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2947_, 0, v___x_2945_);
lean_ctor_set(v___x_2947_, 1, v___x_2944_);
lean_ctor_set(v___x_2947_, 2, v___x_2839_);
lean_ctor_set(v___x_2947_, 3, v___x_2839_);
lean_ctor_set_usize(v___x_2947_, 4, v___x_2946_);
v_size_2948_ = lean_ctor_get(v___x_2930_, 2);
v___x_2949_ = l_Lean_Name_str___override(v___x_2942_, v___x_2939_);
v___x_2950_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2840_);
v___x_2951_ = l_Lean_Name_str___override(v___x_2949_, v___x_2940_);
v___x_2952_ = l_Lean_Name_str___override(v___x_2951_, v___x_2939_);
v___x_2953_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2954_ = l_Lean_Name_str___override(v___x_2952_, v___x_2953_);
v___x_2955_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0));
v___x_2956_ = l_Lean_Name_str___override(v___x_2954_, v___x_2955_);
v___x_2957_ = l_Lean_Name_toString(v___x_2956_, v___x_2873_);
v___x_2958_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2959_ = 0ULL;
v___x_2960_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2960_, 0, v___x_2947_);
lean_ctor_set_uint64(v___x_2960_, sizeof(void*)*1, v___x_2959_);
v___x_2961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2961_, 0, v___x_2935_);
v___x_2962_ = l_IO_Promise_result_x21___redArg(v___x_2934_);
lean_dec(v___x_2934_);
v___x_2963_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2963_, 0, v___x_2840_);
lean_ctor_set(v___x_2963_, 1, v___x_2950_);
lean_ctor_set(v___x_2963_, 2, v___x_2961_);
lean_ctor_set(v___x_2963_, 3, v___x_2962_);
if (v_isShared_2886_ == 0)
{
lean_ctor_set(v___x_2885_, 1, v___x_2963_);
lean_ctor_set(v___x_2885_, 0, v___x_2933_);
v___x_2965_ = v___x_2885_;
goto v_reusejp_2964_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v___x_2933_);
lean_ctor_set(v_reuseFailAlloc_2971_, 1, v___x_2963_);
v___x_2965_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2964_;
}
v_reusejp_2964_:
{
lean_object* v___x_2966_; lean_object* v___x_2967_; uint8_t v___x_2968_; 
v___x_2966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2965_);
lean_inc_ref(v___x_2960_);
lean_inc_ref(v___x_2957_);
v___x_2967_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2967_, 0, v___x_2957_);
lean_ctor_set(v___x_2967_, 1, v___x_2958_);
lean_ctor_set(v___x_2967_, 2, v___x_2936_);
lean_ctor_set(v___x_2967_, 3, v___x_2960_);
lean_ctor_set_uint8(v___x_2967_, sizeof(void*)*4, v___x_2891_);
v___x_2968_ = lean_nat_dec_lt(v___x_2839_, v_size_2948_);
if (v___x_2968_ == 0)
{
lean_object* v___x_2969_; 
lean_dec_ref(v___x_2930_);
lean_dec(v___x_2839_);
v___x_2969_ = l_outOfBounds___redArg(v___x_2841_);
v___y_2893_ = v___x_2957_;
v___y_2894_ = v___x_2967_;
v___y_2895_ = v___x_2875_;
v___y_2896_ = v___x_2966_;
v___y_2897_ = v___x_2960_;
v___y_2898_ = v___x_2969_;
goto v___jp_2892_;
}
else
{
lean_object* v___x_2970_; 
v___x_2970_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2841_, v___x_2930_, v___x_2839_);
lean_dec(v___x_2839_);
lean_dec_ref(v___x_2930_);
v___y_2893_ = v___x_2957_;
v___y_2894_ = v___x_2967_;
v___y_2895_ = v___x_2875_;
v___y_2896_ = v___x_2966_;
v___y_2897_ = v___x_2960_;
v___y_2898_ = v___x_2970_;
goto v___jp_2892_;
}
}
}
}
}
else
{
lean_object* v_a_2976_; lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_2983_; 
lean_dec_ref(v_traceState_2907_);
lean_dec_ref(v___x_2890_);
lean_del_object(v___x_2885_);
lean_dec(v_snd_2883_);
lean_dec(v_fst_2882_);
lean_del_object(v___x_2880_);
lean_dec_ref(v___x_2875_);
lean_dec(v___x_2840_);
lean_dec(v___x_2839_);
lean_dec_ref(v_parserState_2837_);
lean_dec_ref(v_fileMap_2836_);
lean_dec(v_stx_2833_);
v_a_2976_ = lean_ctor_get(v___x_2908_, 0);
v_isSharedCheck_2983_ = !lean_is_exclusive(v___x_2908_);
if (v_isSharedCheck_2983_ == 0)
{
v___x_2978_ = v___x_2908_;
v_isShared_2979_ = v_isSharedCheck_2983_;
goto v_resetjp_2977_;
}
else
{
lean_inc(v_a_2976_);
lean_dec(v___x_2908_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_2983_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
lean_object* v___x_2981_; 
if (v_isShared_2979_ == 0)
{
v___x_2981_ = v___x_2978_;
goto v_reusejp_2980_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v_a_2976_);
v___x_2981_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2980_;
}
v_reusejp_2980_:
{
return v___x_2981_;
}
}
}
}
v___jp_2984_:
{
uint64_t v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; 
v___x_2985_ = 0ULL;
v___x_2986_ = lean_box(0);
v___x_2987_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2));
v___x_2988_ = lean_box(0);
v___x_2989_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2990_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2990_, 0, v___x_2987_);
lean_ctor_set(v___x_2990_, 1, v___x_2988_);
lean_ctor_set(v___x_2990_, 2, v___x_2989_);
lean_ctor_set_float(v___x_2990_, sizeof(void*)*3, v___x_2870_);
lean_ctor_set_float(v___x_2990_, sizeof(void*)*3 + 8, v___x_2889_);
lean_ctor_set_uint8(v___x_2990_, sizeof(void*)*3 + 16, v___x_2873_);
v___x_2991_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5));
v___x_2992_ = lean_mk_empty_array_with_capacity(v___x_2839_);
v___x_2993_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2993_, 0, v___x_2990_);
lean_ctor_set(v___x_2993_, 1, v___x_2991_);
lean_ctor_set(v___x_2993_, 2, v___x_2992_);
v___x_2994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2994_, 0, v___x_2986_);
lean_ctor_set(v___x_2994_, 1, v___x_2993_);
v___x_2995_ = lean_unsigned_to_nat(1u);
v___x_2996_ = lean_mk_empty_array_with_capacity(v___x_2995_);
v___x_2997_ = lean_array_push(v___x_2996_, v___x_2994_);
v___x_2998_ = l_Lean_Array_toPArray_x27___redArg(v___x_2997_);
lean_dec_ref(v___x_2997_);
v___x_2999_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2999_, 0, v___x_2998_);
lean_ctor_set_uint64(v___x_2999_, sizeof(void*)*1, v___x_2985_);
v_traceState_2907_ = v___x_2999_;
goto v___jp_2906_;
}
}
}
}
else
{
lean_object* v_a_3033_; lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3040_; 
lean_dec_ref(v___x_2875_);
lean_dec_ref(v_opts_2864_);
lean_del_object(v___x_2849_);
lean_dec_ref(v___x_2842_);
lean_dec(v___x_2840_);
lean_dec(v___x_2839_);
lean_dec_ref(v_parserState_2837_);
lean_dec_ref(v_fileMap_2836_);
lean_dec(v_stx_2833_);
v_a_3033_ = lean_ctor_get(v___x_2877_, 0);
v_isSharedCheck_3040_ = !lean_is_exclusive(v___x_2877_);
if (v_isSharedCheck_3040_ == 0)
{
v___x_3035_ = v___x_2877_;
v_isShared_3036_ = v_isSharedCheck_3040_;
goto v_resetjp_3034_;
}
else
{
lean_inc(v_a_3033_);
lean_dec(v___x_2877_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3040_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
lean_object* v___x_3038_; 
if (v_isShared_3036_ == 0)
{
v___x_3038_ = v___x_3035_;
goto v_reusejp_3037_;
}
else
{
lean_object* v_reuseFailAlloc_3039_; 
v_reuseFailAlloc_3039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3039_, 0, v_a_3033_);
v___x_3038_ = v_reuseFailAlloc_3039_;
goto v_reusejp_3037_;
}
v_reusejp_3037_:
{
return v___x_3038_;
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
lean_object* v_a_3044_; lean_object* v___x_3046_; uint8_t v_isShared_3047_; uint8_t v_isSharedCheck_3051_; 
lean_dec_ref(v___x_2842_);
lean_dec(v___x_2840_);
lean_dec(v___x_2839_);
lean_dec_ref(v_parserState_2837_);
lean_dec_ref(v_fileMap_2836_);
lean_dec_ref(v_toProcessingContext_2835_);
lean_dec(v_origStx_2834_);
lean_dec(v_stx_2833_);
v_a_3044_ = lean_ctor_get(v___x_2846_, 0);
v_isSharedCheck_3051_ = !lean_is_exclusive(v___x_2846_);
if (v_isSharedCheck_3051_ == 0)
{
v___x_3046_ = v___x_2846_;
v_isShared_3047_ = v_isSharedCheck_3051_;
goto v_resetjp_3045_;
}
else
{
lean_inc(v_a_3044_);
lean_dec(v___x_2846_);
v___x_3046_ = lean_box(0);
v_isShared_3047_ = v_isSharedCheck_3051_;
goto v_resetjp_3045_;
}
v_resetjp_3045_:
{
lean_object* v___x_3049_; 
if (v_isShared_3047_ == 0)
{
v___x_3049_ = v___x_3046_;
goto v_reusejp_3048_;
}
else
{
lean_object* v_reuseFailAlloc_3050_; 
v_reuseFailAlloc_3050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3050_, 0, v_a_3044_);
v___x_3049_ = v_reuseFailAlloc_3050_;
goto v_reusejp_3048_;
}
v_reusejp_3048_:
{
return v___x_3049_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___boxed(lean_object* v_setupImports_3052_, lean_object* v_stx_3053_, lean_object* v_origStx_3054_, lean_object* v_toProcessingContext_3055_, lean_object* v_fileMap_3056_, lean_object* v_parserState_3057_, lean_object* v_a_3058_, lean_object* v___x_3059_, lean_object* v___x_3060_, lean_object* v___x_3061_, lean_object* v___x_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_){
_start:
{
lean_object* v_res_3065_; 
v_res_3065_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(v_setupImports_3052_, v_stx_3053_, v_origStx_3054_, v_toProcessingContext_3055_, v_fileMap_3056_, v_parserState_3057_, v_a_3058_, v___x_3059_, v___x_3060_, v___x_3061_, v___x_3062_, v___y_3063_);
lean_dec_ref(v___y_3063_);
lean_dec_ref(v___x_3061_);
lean_dec_ref(v_a_3058_);
return v_res_3065_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0(void){
_start:
{
lean_object* v___x_3066_; lean_object* v___f_3067_; 
v___x_3066_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___f_3067_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__0), 2, 1);
lean_closure_set(v___f_3067_, 0, v___x_3066_);
return v___f_3067_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(lean_object* v_setupImports_3068_, lean_object* v_stx_3069_, lean_object* v_origStx_3070_, lean_object* v_parserState_3071_, lean_object* v_a_3072_){
_start:
{
lean_object* v_toProcessingContext_3074_; lean_object* v_fileMap_3075_; lean_object* v_endPos_3076_; lean_object* v___x_3077_; lean_object* v___f_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___f_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; 
v_toProcessingContext_3074_ = lean_ctor_get(v_a_3072_, 0);
v_fileMap_3075_ = lean_ctor_get(v_toProcessingContext_3074_, 2);
v_endPos_3076_ = lean_ctor_get(v_toProcessingContext_3074_, 3);
v___x_3077_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___f_3078_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0);
v___x_3079_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_3080_ = lean_box(0);
v___x_3081_ = lean_unsigned_to_nat(0u);
lean_inc_ref_n(v_a_3072_, 2);
lean_inc_ref(v_fileMap_3075_);
lean_inc_ref(v_toProcessingContext_3074_);
v___f_3082_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___boxed), 13, 11);
lean_closure_set(v___f_3082_, 0, v_setupImports_3068_);
lean_closure_set(v___f_3082_, 1, v_stx_3069_);
lean_closure_set(v___f_3082_, 2, v_origStx_3070_);
lean_closure_set(v___f_3082_, 3, v_toProcessingContext_3074_);
lean_closure_set(v___f_3082_, 4, v_fileMap_3075_);
lean_closure_set(v___f_3082_, 5, v_parserState_3071_);
lean_closure_set(v___f_3082_, 6, v_a_3072_);
lean_closure_set(v___f_3082_, 7, v___x_3081_);
lean_closure_set(v___f_3082_, 8, v___x_3080_);
lean_closure_set(v___f_3082_, 9, v___x_3079_);
lean_closure_set(v___f_3082_, 10, v___x_3077_);
lean_inc(v_endPos_3076_);
v___x_3083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3083_, 0, v___x_3081_);
lean_ctor_set(v___x_3083_, 1, v_endPos_3076_);
v___x_3084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3084_, 0, v___x_3083_);
v___x_3085_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___boxed), 5, 4);
lean_closure_set(v___x_3085_, 0, lean_box(0));
lean_closure_set(v___x_3085_, 1, v___f_3078_);
lean_closure_set(v___x_3085_, 2, v___f_3082_);
lean_closure_set(v___x_3085_, 3, v_a_3072_);
v___x_3086_ = l_Lean_Language_SnapshotTask_ofIO___redArg(v___x_3080_, v___x_3080_, v___x_3084_, v___x_3085_);
return v___x_3086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___boxed(lean_object* v_setupImports_3087_, lean_object* v_stx_3088_, lean_object* v_origStx_3089_, lean_object* v_parserState_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_){
_start:
{
lean_object* v_res_3093_; 
v_res_3093_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(v_setupImports_3087_, v_stx_3088_, v_origStx_3089_, v_parserState_3090_, v_a_3091_);
lean_dec_ref(v_a_3091_);
return v_res_3093_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3094_; lean_object* v___x_3095_; 
v___x_3094_ = lean_box(0);
v___x_3095_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_3094_);
return v___x_3095_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3(void){
_start:
{
uint8_t v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; 
v___x_3100_ = 1;
v___x_3101_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__2));
v___x_3102_ = l_Lean_Name_toString(v___x_3101_, v___x_3100_);
return v___x_3102_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4(void){
_start:
{
uint8_t v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; 
v___x_3103_ = 0;
v___x_3104_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3105_ = lean_box(0);
v___x_3106_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3107_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3108_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3108_, 0, v___x_3107_);
lean_ctor_set(v___x_3108_, 1, v___x_3106_);
lean_ctor_set(v___x_3108_, 2, v___x_3105_);
lean_ctor_set(v___x_3108_, 3, v___x_3104_);
lean_ctor_set_uint8(v___x_3108_, sizeof(void*)*4, v___x_3103_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0(lean_object* v_cmdState_3109_, lean_object* v_newStx_3110_, lean_object* v_fileMap_3111_, lean_object* v_newParserState_3112_, lean_object* v_a_3113_, lean_object* v_toSnapshot_3114_, lean_object* v_oldCmd_3115_){
_start:
{
lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v_infoState_3119_; lean_object* v_env_3120_; lean_object* v_messages_3121_; lean_object* v_scopes_3122_; lean_object* v_usedQuotCtxts_3123_; lean_object* v_nextMacroScope_3124_; lean_object* v_maxRecDepth_3125_; lean_object* v_ngen_3126_; lean_object* v_auxDeclNGen_3127_; lean_object* v_traceState_3128_; lean_object* v_snapshotTasks_3129_; lean_object* v_prevLinterStates_3130_; lean_object* v_codeQualityEntryTasks_3131_; lean_object* v___x_3133_; uint8_t v_isShared_3134_; uint8_t v_isSharedCheck_3186_; 
v___x_3117_ = lean_io_promise_new();
v___x_3118_ = l_IO_CancelToken_new();
v_infoState_3119_ = lean_ctor_get(v_cmdState_3109_, 8);
v_env_3120_ = lean_ctor_get(v_cmdState_3109_, 0);
v_messages_3121_ = lean_ctor_get(v_cmdState_3109_, 1);
v_scopes_3122_ = lean_ctor_get(v_cmdState_3109_, 2);
v_usedQuotCtxts_3123_ = lean_ctor_get(v_cmdState_3109_, 3);
v_nextMacroScope_3124_ = lean_ctor_get(v_cmdState_3109_, 4);
v_maxRecDepth_3125_ = lean_ctor_get(v_cmdState_3109_, 5);
v_ngen_3126_ = lean_ctor_get(v_cmdState_3109_, 6);
v_auxDeclNGen_3127_ = lean_ctor_get(v_cmdState_3109_, 7);
v_traceState_3128_ = lean_ctor_get(v_cmdState_3109_, 9);
v_snapshotTasks_3129_ = lean_ctor_get(v_cmdState_3109_, 10);
v_prevLinterStates_3130_ = lean_ctor_get(v_cmdState_3109_, 11);
v_codeQualityEntryTasks_3131_ = lean_ctor_get(v_cmdState_3109_, 12);
v_isSharedCheck_3186_ = !lean_is_exclusive(v_cmdState_3109_);
if (v_isSharedCheck_3186_ == 0)
{
v___x_3133_ = v_cmdState_3109_;
v_isShared_3134_ = v_isSharedCheck_3186_;
goto v_resetjp_3132_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3131_);
lean_inc(v_prevLinterStates_3130_);
lean_inc(v_snapshotTasks_3129_);
lean_inc(v_traceState_3128_);
lean_inc(v_infoState_3119_);
lean_inc(v_auxDeclNGen_3127_);
lean_inc(v_ngen_3126_);
lean_inc(v_maxRecDepth_3125_);
lean_inc(v_nextMacroScope_3124_);
lean_inc(v_usedQuotCtxts_3123_);
lean_inc(v_scopes_3122_);
lean_inc(v_messages_3121_);
lean_inc(v_env_3120_);
lean_dec(v_cmdState_3109_);
v___x_3133_ = lean_box(0);
v_isShared_3134_ = v_isSharedCheck_3186_;
goto v_resetjp_3132_;
}
v_resetjp_3132_:
{
uint8_t v_enabled_3135_; lean_object* v_assignment_3136_; lean_object* v_lazyAssignment_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3184_; 
v_enabled_3135_ = lean_ctor_get_uint8(v_infoState_3119_, sizeof(void*)*3);
v_assignment_3136_ = lean_ctor_get(v_infoState_3119_, 0);
v_lazyAssignment_3137_ = lean_ctor_get(v_infoState_3119_, 1);
v_isSharedCheck_3184_ = !lean_is_exclusive(v_infoState_3119_);
if (v_isSharedCheck_3184_ == 0)
{
lean_object* v_unused_3185_; 
v_unused_3185_ = lean_ctor_get(v_infoState_3119_, 2);
lean_dec(v_unused_3185_);
v___x_3139_ = v_infoState_3119_;
v_isShared_3140_ = v_isSharedCheck_3184_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_lazyAssignment_3137_);
lean_inc(v_assignment_3136_);
lean_dec(v_infoState_3119_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3184_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3148_; 
lean_inc(v_newStx_3110_);
v___x_3141_ = l_Lean_Syntax_unsetTrailing(v_newStx_3110_);
lean_inc_ref(v_env_3120_);
v___x_3142_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(v_env_3120_, v_fileMap_3111_, v___x_3141_);
v___x_3143_ = lean_unsigned_to_nat(1u);
v___x_3144_ = lean_mk_empty_array_with_capacity(v___x_3143_);
lean_inc_ref(v___x_3142_);
v___x_3145_ = lean_array_push(v___x_3144_, v___x_3142_);
v___x_3146_ = l_Lean_Array_toPArray_x27___redArg(v___x_3145_);
lean_dec_ref(v___x_3145_);
if (v_isShared_3140_ == 0)
{
lean_ctor_set(v___x_3139_, 2, v___x_3146_);
v___x_3148_ = v___x_3139_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3183_; 
v_reuseFailAlloc_3183_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3183_, 0, v_assignment_3136_);
lean_ctor_set(v_reuseFailAlloc_3183_, 1, v_lazyAssignment_3137_);
lean_ctor_set(v_reuseFailAlloc_3183_, 2, v___x_3146_);
lean_ctor_set_uint8(v_reuseFailAlloc_3183_, sizeof(void*)*3, v_enabled_3135_);
v___x_3148_ = v_reuseFailAlloc_3183_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
lean_object* v___x_3150_; 
if (v_isShared_3134_ == 0)
{
lean_ctor_set(v___x_3133_, 8, v___x_3148_);
v___x_3150_ = v___x_3133_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3182_; 
v_reuseFailAlloc_3182_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3182_, 0, v_env_3120_);
lean_ctor_set(v_reuseFailAlloc_3182_, 1, v_messages_3121_);
lean_ctor_set(v_reuseFailAlloc_3182_, 2, v_scopes_3122_);
lean_ctor_set(v_reuseFailAlloc_3182_, 3, v_usedQuotCtxts_3123_);
lean_ctor_set(v_reuseFailAlloc_3182_, 4, v_nextMacroScope_3124_);
lean_ctor_set(v_reuseFailAlloc_3182_, 5, v_maxRecDepth_3125_);
lean_ctor_set(v_reuseFailAlloc_3182_, 6, v_ngen_3126_);
lean_ctor_set(v_reuseFailAlloc_3182_, 7, v_auxDeclNGen_3127_);
lean_ctor_set(v_reuseFailAlloc_3182_, 8, v___x_3148_);
lean_ctor_set(v_reuseFailAlloc_3182_, 9, v_traceState_3128_);
lean_ctor_set(v_reuseFailAlloc_3182_, 10, v_snapshotTasks_3129_);
lean_ctor_set(v_reuseFailAlloc_3182_, 11, v_prevLinterStates_3130_);
lean_ctor_set(v_reuseFailAlloc_3182_, 12, v_codeQualityEntryTasks_3131_);
v___x_3150_ = v_reuseFailAlloc_3182_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
lean_object* v___x_3151_; uint8_t v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v_diagnostics_3155_; lean_object* v___x_3157_; uint8_t v_isShared_3158_; uint8_t v_isSharedCheck_3178_; 
v___x_3151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3151_, 0, v_oldCmd_3115_);
v___x_3152_ = 1;
v___x_3153_ = lean_box(0);
lean_inc_ref(v___x_3118_);
lean_inc(v___x_3117_);
lean_inc_ref(v___x_3150_);
v___x_3154_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_3151_, v_newParserState_3112_, v___x_3150_, v___x_3117_, v___x_3152_, v___x_3118_, v___x_3153_, v_a_3113_);
v_diagnostics_3155_ = lean_ctor_get(v_toSnapshot_3114_, 1);
v_isSharedCheck_3178_ = !lean_is_exclusive(v_toSnapshot_3114_);
if (v_isSharedCheck_3178_ == 0)
{
lean_object* v_unused_3179_; lean_object* v_unused_3180_; lean_object* v_unused_3181_; 
v_unused_3179_ = lean_ctor_get(v_toSnapshot_3114_, 3);
lean_dec(v_unused_3179_);
v_unused_3180_ = lean_ctor_get(v_toSnapshot_3114_, 2);
lean_dec(v_unused_3180_);
v_unused_3181_ = lean_ctor_get(v_toSnapshot_3114_, 0);
lean_dec(v_unused_3181_);
v___x_3157_ = v_toSnapshot_3114_;
v_isShared_3158_ = v_isSharedCheck_3178_;
goto v_resetjp_3156_;
}
else
{
lean_inc(v_diagnostics_3155_);
lean_dec(v_toSnapshot_3114_);
v___x_3157_ = lean_box(0);
v_isShared_3158_ = v_isSharedCheck_3178_;
goto v_resetjp_3156_;
}
v_resetjp_3156_:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; uint8_t v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3173_; 
v___x_3159_ = lean_box(0);
v___x_3160_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0);
v___x_3161_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3162_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3163_, 0, v___x_3118_);
v___x_3164_ = l_IO_Promise_result_x21___redArg(v___x_3117_);
lean_dec(v___x_3117_);
v___x_3165_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3165_, 0, v___x_3159_);
lean_ctor_set(v___x_3165_, 1, v___x_3160_);
lean_ctor_set(v___x_3165_, 2, v___x_3163_);
lean_ctor_set(v___x_3165_, 3, v___x_3164_);
v___x_3166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3166_, 0, v___x_3150_);
lean_ctor_set(v___x_3166_, 1, v___x_3165_);
v___x_3167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3167_, 0, v___x_3166_);
v___x_3168_ = 0;
v___x_3169_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4);
v___x_3170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3170_, 0, v_newStx_3110_);
v___x_3171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3171_, 0, v___x_3142_);
if (v_isShared_3158_ == 0)
{
lean_ctor_set(v___x_3157_, 3, v___x_3162_);
lean_ctor_set(v___x_3157_, 2, v___x_3171_);
lean_ctor_set(v___x_3157_, 0, v___x_3161_);
v___x_3173_ = v___x_3157_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3177_; 
v_reuseFailAlloc_3177_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3177_, 0, v___x_3161_);
lean_ctor_set(v_reuseFailAlloc_3177_, 1, v_diagnostics_3155_);
lean_ctor_set(v_reuseFailAlloc_3177_, 2, v___x_3171_);
lean_ctor_set(v_reuseFailAlloc_3177_, 3, v___x_3162_);
v___x_3173_ = v_reuseFailAlloc_3177_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; 
lean_ctor_set_uint8(v___x_3173_, sizeof(void*)*4, v___x_3168_);
v___x_3174_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3170_, v___x_3173_);
v___x_3175_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3175_, 0, v___x_3169_);
lean_ctor_set(v___x_3175_, 1, v___x_3174_);
lean_ctor_set(v___x_3175_, 2, v___x_3167_);
v___x_3176_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3159_, v___x_3175_);
return v___x_3176_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___boxed(lean_object* v_cmdState_3187_, lean_object* v_newStx_3188_, lean_object* v_fileMap_3189_, lean_object* v_newParserState_3190_, lean_object* v_a_3191_, lean_object* v_toSnapshot_3192_, lean_object* v_oldCmd_3193_, lean_object* v___y_3194_){
_start:
{
lean_object* v_res_3195_; 
v_res_3195_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0(v_cmdState_3187_, v_newStx_3188_, v_fileMap_3189_, v_newParserState_3190_, v_a_3191_, v_toSnapshot_3192_, v_oldCmd_3193_);
lean_dec_ref(v_a_3191_);
return v_res_3195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1(lean_object* v_newStx_3196_, lean_object* v_fileMap_3197_, lean_object* v_newParserState_3198_, lean_object* v_a_3199_, lean_object* v___x_3200_, lean_object* v_oldProcessed_3201_){
_start:
{
lean_object* v_result_x3f_3203_; 
v_result_x3f_3203_ = lean_ctor_get(v_oldProcessed_3201_, 2);
if (lean_obj_tag(v_result_x3f_3203_) == 1)
{
lean_object* v_val_3204_; lean_object* v_firstCmdSnap_3205_; lean_object* v_toSnapshot_3206_; lean_object* v_cmdState_3207_; lean_object* v_stx_x3f_3208_; lean_object* v___f_3209_; lean_object* v___x_3210_; uint8_t v___x_3211_; lean_object* v___x_3212_; 
v_val_3204_ = lean_ctor_get(v_result_x3f_3203_, 0);
lean_inc(v_val_3204_);
v_firstCmdSnap_3205_ = lean_ctor_get(v_val_3204_, 1);
lean_inc_ref(v_firstCmdSnap_3205_);
v_toSnapshot_3206_ = lean_ctor_get(v_oldProcessed_3201_, 0);
lean_inc_ref(v_toSnapshot_3206_);
lean_dec_ref(v_oldProcessed_3201_);
v_cmdState_3207_ = lean_ctor_get(v_val_3204_, 0);
lean_inc_ref(v_cmdState_3207_);
lean_dec(v_val_3204_);
v_stx_x3f_3208_ = lean_ctor_get(v_firstCmdSnap_3205_, 0);
lean_inc(v_stx_x3f_3208_);
lean_inc_ref(v_a_3199_);
v___f_3209_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___boxed), 8, 6);
lean_closure_set(v___f_3209_, 0, v_cmdState_3207_);
lean_closure_set(v___f_3209_, 1, v_newStx_3196_);
lean_closure_set(v___f_3209_, 2, v_fileMap_3197_);
lean_closure_set(v___f_3209_, 3, v_newParserState_3198_);
lean_closure_set(v___f_3209_, 4, v_a_3199_);
lean_closure_set(v___f_3209_, 5, v_toSnapshot_3206_);
v___x_3210_ = lean_box(0);
v___x_3211_ = 1;
v___x_3212_ = l_Lean_Language_SnapshotTask_bindIO___redArg(v_firstCmdSnap_3205_, v___f_3209_, v_stx_x3f_3208_, v___x_3200_, v___x_3210_, v___x_3211_);
return v___x_3212_;
}
else
{
lean_object* v___x_3213_; lean_object* v___x_3214_; 
lean_dec(v___x_3200_);
lean_dec_ref(v_newParserState_3198_);
lean_dec_ref(v_fileMap_3197_);
v___x_3213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3213_, 0, v_newStx_3196_);
v___x_3214_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3213_, v_oldProcessed_3201_);
return v___x_3214_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1___boxed(lean_object* v_newStx_3215_, lean_object* v_fileMap_3216_, lean_object* v_newParserState_3217_, lean_object* v_a_3218_, lean_object* v___x_3219_, lean_object* v_oldProcessed_3220_, lean_object* v___y_3221_){
_start:
{
lean_object* v_res_3222_; 
v_res_3222_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1(v_newStx_3215_, v_fileMap_3216_, v_newParserState_3217_, v_a_3218_, v___x_3219_, v_oldProcessed_3220_);
lean_dec_ref(v_a_3218_);
return v_res_3222_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0(void){
_start:
{
uint8_t v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; 
v___x_3223_ = 0;
v___x_3224_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3225_ = lean_box(0);
v___x_3226_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3227_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3228_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3228_, 0, v___x_3227_);
lean_ctor_set(v___x_3228_, 1, v___x_3226_);
lean_ctor_set(v___x_3228_, 2, v___x_3225_);
lean_ctor_set(v___x_3228_, 3, v___x_3224_);
lean_ctor_set_uint8(v___x_3228_, sizeof(void*)*4, v___x_3223_);
return v___x_3228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(lean_object* v_toProcessingContext_3229_, lean_object* v_a_3230_, lean_object* v_old_3231_, lean_object* v_newStx_3232_, lean_object* v_newParserState_3233_, lean_object* v___y_3234_){
_start:
{
lean_object* v_result_x3f_3236_; 
v_result_x3f_3236_ = lean_ctor_get(v_old_3231_, 4);
lean_inc(v_result_x3f_3236_);
if (lean_obj_tag(v_result_x3f_3236_) == 1)
{
lean_object* v_val_3237_; lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3292_; 
v_val_3237_ = lean_ctor_get(v_result_x3f_3236_, 0);
v_isSharedCheck_3292_ = !lean_is_exclusive(v_result_x3f_3236_);
if (v_isSharedCheck_3292_ == 0)
{
v___x_3239_ = v_result_x3f_3236_;
v_isShared_3240_ = v_isSharedCheck_3292_;
goto v_resetjp_3238_;
}
else
{
lean_inc(v_val_3237_);
lean_dec(v_result_x3f_3236_);
v___x_3239_ = lean_box(0);
v_isShared_3240_ = v_isSharedCheck_3292_;
goto v_resetjp_3238_;
}
v_resetjp_3238_:
{
lean_object* v_processedSnap_3241_; lean_object* v___x_3243_; uint8_t v_isShared_3244_; uint8_t v_isSharedCheck_3290_; 
v_processedSnap_3241_ = lean_ctor_get(v_val_3237_, 1);
v_isSharedCheck_3290_ = !lean_is_exclusive(v_val_3237_);
if (v_isSharedCheck_3290_ == 0)
{
lean_object* v_unused_3291_; 
v_unused_3291_ = lean_ctor_get(v_val_3237_, 0);
lean_dec(v_unused_3291_);
v___x_3243_ = v_val_3237_;
v_isShared_3244_ = v_isSharedCheck_3290_;
goto v_resetjp_3242_;
}
else
{
lean_inc(v_processedSnap_3241_);
lean_dec(v_val_3237_);
v___x_3243_ = lean_box(0);
v_isShared_3244_ = v_isSharedCheck_3290_;
goto v_resetjp_3242_;
}
v_resetjp_3242_:
{
lean_object* v_toSnapshot_3245_; lean_object* v___x_3247_; uint8_t v_isShared_3248_; uint8_t v_isSharedCheck_3285_; 
v_toSnapshot_3245_ = lean_ctor_get(v_old_3231_, 0);
v_isSharedCheck_3285_ = !lean_is_exclusive(v_old_3231_);
if (v_isSharedCheck_3285_ == 0)
{
lean_object* v_unused_3286_; lean_object* v_unused_3287_; lean_object* v_unused_3288_; lean_object* v_unused_3289_; 
v_unused_3286_ = lean_ctor_get(v_old_3231_, 4);
lean_dec(v_unused_3286_);
v_unused_3287_ = lean_ctor_get(v_old_3231_, 3);
lean_dec(v_unused_3287_);
v_unused_3288_ = lean_ctor_get(v_old_3231_, 2);
lean_dec(v_unused_3288_);
v_unused_3289_ = lean_ctor_get(v_old_3231_, 1);
lean_dec(v_unused_3289_);
v___x_3247_ = v_old_3231_;
v_isShared_3248_ = v_isSharedCheck_3285_;
goto v_resetjp_3246_;
}
else
{
lean_inc(v_toSnapshot_3245_);
lean_dec(v_old_3231_);
v___x_3247_ = lean_box(0);
v_isShared_3248_ = v_isSharedCheck_3285_;
goto v_resetjp_3246_;
}
v_resetjp_3246_:
{
lean_object* v_pos_3249_; lean_object* v_fileMap_3250_; lean_object* v_endPos_3251_; lean_object* v_stx_x3f_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___f_3255_; lean_object* v___x_3256_; uint8_t v___x_3257_; lean_object* v___x_3258_; lean_object* v_diagnostics_3259_; lean_object* v___x_3261_; uint8_t v_isShared_3262_; uint8_t v_isSharedCheck_3281_; 
v_pos_3249_ = lean_ctor_get(v_newParserState_3233_, 0);
v_fileMap_3250_ = lean_ctor_get(v_toProcessingContext_3229_, 2);
v_endPos_3251_ = lean_ctor_get(v_toProcessingContext_3229_, 3);
v_stx_x3f_3252_ = lean_ctor_get(v_processedSnap_3241_, 0);
lean_inc(v_stx_x3f_3252_);
lean_inc(v_endPos_3251_);
lean_inc(v_pos_3249_);
v___x_3253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3253_, 0, v_pos_3249_);
lean_ctor_set(v___x_3253_, 1, v_endPos_3251_);
v___x_3254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3254_, 0, v___x_3253_);
lean_inc_ref(v___x_3254_);
lean_inc_ref(v_a_3230_);
lean_inc_ref(v_newParserState_3233_);
lean_inc_ref(v_fileMap_3250_);
lean_inc(v_newStx_3232_);
v___f_3255_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1___boxed), 7, 5);
lean_closure_set(v___f_3255_, 0, v_newStx_3232_);
lean_closure_set(v___f_3255_, 1, v_fileMap_3250_);
lean_closure_set(v___f_3255_, 2, v_newParserState_3233_);
lean_closure_set(v___f_3255_, 3, v_a_3230_);
lean_closure_set(v___f_3255_, 4, v___x_3254_);
v___x_3256_ = lean_box(0);
v___x_3257_ = 1;
v___x_3258_ = l_Lean_Language_SnapshotTask_bindIO___redArg(v_processedSnap_3241_, v___f_3255_, v_stx_x3f_3252_, v___x_3254_, v___x_3256_, v___x_3257_);
v_diagnostics_3259_ = lean_ctor_get(v_toSnapshot_3245_, 1);
v_isSharedCheck_3281_ = !lean_is_exclusive(v_toSnapshot_3245_);
if (v_isSharedCheck_3281_ == 0)
{
lean_object* v_unused_3282_; lean_object* v_unused_3283_; lean_object* v_unused_3284_; 
v_unused_3282_ = lean_ctor_get(v_toSnapshot_3245_, 3);
lean_dec(v_unused_3282_);
v_unused_3283_ = lean_ctor_get(v_toSnapshot_3245_, 2);
lean_dec(v_unused_3283_);
v_unused_3284_ = lean_ctor_get(v_toSnapshot_3245_, 0);
lean_dec(v_unused_3284_);
v___x_3261_ = v_toSnapshot_3245_;
v_isShared_3262_ = v_isSharedCheck_3281_;
goto v_resetjp_3260_;
}
else
{
lean_inc(v_diagnostics_3259_);
lean_dec(v_toSnapshot_3245_);
v___x_3261_ = lean_box(0);
v_isShared_3262_ = v_isSharedCheck_3281_;
goto v_resetjp_3260_;
}
v_resetjp_3260_:
{
lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3266_; 
v___x_3263_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3264_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
if (v_isShared_3244_ == 0)
{
lean_ctor_set(v___x_3243_, 1, v___x_3258_);
lean_ctor_set(v___x_3243_, 0, v_newParserState_3233_);
v___x_3266_ = v___x_3243_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v_newParserState_3233_);
lean_ctor_set(v_reuseFailAlloc_3280_, 1, v___x_3258_);
v___x_3266_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
lean_object* v___x_3268_; 
if (v_isShared_3240_ == 0)
{
lean_ctor_set(v___x_3239_, 0, v___x_3266_);
v___x_3268_ = v___x_3239_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3279_; 
v_reuseFailAlloc_3279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3279_, 0, v___x_3266_);
v___x_3268_ = v_reuseFailAlloc_3279_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
uint8_t v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3273_; 
v___x_3269_ = 0;
v___x_3270_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0);
lean_inc(v_newStx_3232_);
v___x_3271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3271_, 0, v_newStx_3232_);
if (v_isShared_3262_ == 0)
{
lean_ctor_set(v___x_3261_, 3, v___x_3264_);
lean_ctor_set(v___x_3261_, 2, v___x_3256_);
lean_ctor_set(v___x_3261_, 0, v___x_3263_);
v___x_3273_ = v___x_3261_;
goto v_reusejp_3272_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v___x_3263_);
lean_ctor_set(v_reuseFailAlloc_3278_, 1, v_diagnostics_3259_);
lean_ctor_set(v_reuseFailAlloc_3278_, 2, v___x_3256_);
lean_ctor_set(v_reuseFailAlloc_3278_, 3, v___x_3264_);
v___x_3273_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3272_;
}
v_reusejp_3272_:
{
lean_object* v___x_3274_; lean_object* v___x_3276_; 
lean_ctor_set_uint8(v___x_3273_, sizeof(void*)*4, v___x_3269_);
v___x_3274_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3271_, v___x_3273_);
if (v_isShared_3248_ == 0)
{
lean_ctor_set(v___x_3247_, 4, v___x_3268_);
lean_ctor_set(v___x_3247_, 3, v_newStx_3232_);
lean_ctor_set(v___x_3247_, 2, v_toProcessingContext_3229_);
lean_ctor_set(v___x_3247_, 1, v___x_3274_);
lean_ctor_set(v___x_3247_, 0, v___x_3270_);
v___x_3276_ = v___x_3247_;
goto v_reusejp_3275_;
}
else
{
lean_object* v_reuseFailAlloc_3277_; 
v_reuseFailAlloc_3277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3277_, 0, v___x_3270_);
lean_ctor_set(v_reuseFailAlloc_3277_, 1, v___x_3274_);
lean_ctor_set(v_reuseFailAlloc_3277_, 2, v_toProcessingContext_3229_);
lean_ctor_set(v_reuseFailAlloc_3277_, 3, v_newStx_3232_);
lean_ctor_set(v_reuseFailAlloc_3277_, 4, v___x_3268_);
v___x_3276_ = v_reuseFailAlloc_3277_;
goto v_reusejp_3275_;
}
v_reusejp_3275_:
{
return v___x_3276_;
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
lean_dec(v_result_x3f_3236_);
lean_dec_ref(v_newParserState_3233_);
lean_dec(v_newStx_3232_);
lean_dec_ref(v_toProcessingContext_3229_);
return v_old_3231_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___boxed(lean_object* v_toProcessingContext_3293_, lean_object* v_a_3294_, lean_object* v_old_3295_, lean_object* v_newStx_3296_, lean_object* v_newParserState_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_){
_start:
{
lean_object* v_res_3300_; 
v_res_3300_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(v_toProcessingContext_3293_, v_a_3294_, v_old_3295_, v_newStx_3296_, v_newParserState_3297_, v___y_3298_);
lean_dec_ref(v___y_3298_);
lean_dec_ref(v_a_3294_);
return v_res_3300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__3(lean_object* v___x_3301_, lean_object* v_toProcessingContext_3302_, lean_object* v_x_3303_){
_start:
{
lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; 
v___x_3304_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_3301_);
v___x_3305_ = lean_box(0);
v___x_3306_ = lean_box(0);
v___x_3307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3307_, 0, v_x_3303_);
lean_ctor_set(v___x_3307_, 1, v___x_3304_);
lean_ctor_set(v___x_3307_, 2, v_toProcessingContext_3302_);
lean_ctor_set(v___x_3307_, 3, v___x_3305_);
lean_ctor_set(v___x_3307_, 4, v___x_3306_);
return v___x_3307_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(lean_object* v_toProcessingContext_3308_, lean_object* v___x_3309_, lean_object* v_setupImports_3310_, lean_object* v_old_x3f_3311_, lean_object* v___x_3312_, lean_object* v___f_3313_, lean_object* v___y_3314_){
_start:
{
lean_object* v___x_3316_; 
lean_inc(v___x_3309_);
lean_inc_ref(v_toProcessingContext_3308_);
v___x_3316_ = l_Lean_Parser_parseHeader(v_toProcessingContext_3308_, v___x_3309_);
if (lean_ptr_tag(v___x_3316_) == 0)
{
lean_object* v_a_3317_; lean_object* v___x_3319_; uint8_t v_isShared_3320_; uint8_t v_isSharedCheck_3416_; 
v_a_3317_ = lean_ctor_get(v___x_3316_, 0);
v_isSharedCheck_3416_ = !lean_is_exclusive(v___x_3316_);
if (v_isSharedCheck_3416_ == 0)
{
v___x_3319_ = v___x_3316_;
v_isShared_3320_ = v_isSharedCheck_3416_;
goto v_resetjp_3318_;
}
else
{
lean_inc(v_a_3317_);
lean_dec(v___x_3316_);
v___x_3319_ = lean_box(0);
v_isShared_3320_ = v_isSharedCheck_3416_;
goto v_resetjp_3318_;
}
v_resetjp_3318_:
{
lean_object* v_snd_3321_; lean_object* v_fst_3322_; lean_object* v_fst_3323_; lean_object* v_snd_3324_; lean_object* v___x_3326_; uint8_t v_isShared_3327_; uint8_t v_isSharedCheck_3415_; 
v_snd_3321_ = lean_ctor_get(v_a_3317_, 1);
lean_inc(v_snd_3321_);
v_fst_3322_ = lean_ctor_get(v_a_3317_, 0);
lean_inc(v_fst_3322_);
lean_dec(v_a_3317_);
v_fst_3323_ = lean_ctor_get(v_snd_3321_, 0);
v_snd_3324_ = lean_ctor_get(v_snd_3321_, 1);
v_isSharedCheck_3415_ = !lean_is_exclusive(v_snd_3321_);
if (v_isSharedCheck_3415_ == 0)
{
v___x_3326_ = v_snd_3321_;
v_isShared_3327_ = v_isSharedCheck_3415_;
goto v_resetjp_3325_;
}
else
{
lean_inc(v_snd_3324_);
lean_inc(v_fst_3323_);
lean_dec(v_snd_3321_);
v___x_3326_ = lean_box(0);
v_isShared_3327_ = v_isSharedCheck_3415_;
goto v_resetjp_3325_;
}
v_resetjp_3325_:
{
uint8_t v___x_3328_; uint8_t v___x_3329_; 
v___x_3328_ = l_Lean_MessageLog_hasErrors(v_snd_3324_);
v___x_3329_ = 1;
if (v___x_3328_ == 0)
{
lean_object* v___x_3330_; lean_object* v___y_3332_; 
lean_inc(v_fst_3322_);
v___x_3330_ = l_Lean_Syntax_unsetTrailing(v_fst_3322_);
if (lean_obj_tag(v_old_x3f_3311_) == 1)
{
lean_object* v_val_3368_; lean_object* v___x_3370_; uint8_t v_isShared_3371_; uint8_t v_isSharedCheck_3383_; 
v_val_3368_ = lean_ctor_get(v_old_x3f_3311_, 0);
v_isSharedCheck_3383_ = !lean_is_exclusive(v_old_x3f_3311_);
if (v_isSharedCheck_3383_ == 0)
{
v___x_3370_ = v_old_x3f_3311_;
v_isShared_3371_ = v_isSharedCheck_3383_;
goto v_resetjp_3369_;
}
else
{
lean_inc(v_val_3368_);
lean_dec(v_old_x3f_3311_);
v___x_3370_ = lean_box(0);
v_isShared_3371_ = v_isSharedCheck_3383_;
goto v_resetjp_3369_;
}
v_resetjp_3369_:
{
lean_object* v_stx_3372_; lean_object* v_result_x3f_3373_; lean_object* v___x_3374_; uint8_t v___x_3375_; 
v_stx_3372_ = lean_ctor_get(v_val_3368_, 3);
v_result_x3f_3373_ = lean_ctor_get(v_val_3368_, 4);
lean_inc(v_stx_3372_);
v___x_3374_ = l_Lean_Syntax_unsetTrailing(v_stx_3372_);
lean_inc(v___x_3330_);
v___x_3375_ = l_Lean_Syntax_eqWithInfo(v___x_3330_, v___x_3374_);
if (v___x_3375_ == 0)
{
lean_inc(v_result_x3f_3373_);
lean_del_object(v___x_3370_);
lean_dec(v_val_3368_);
lean_dec_ref(v___f_3313_);
if (!lean_is_scalar(v_result_x3f_3373_))
{
lean_object* v_val_3376_; lean_object* v_processedSnap_3377_; lean_object* v___x_3378_; 
v_val_3376_ = lean_ctor_get(v_result_x3f_3373_, 0);
lean_inc(v_val_3376_);
lean_dec_ref_known(v_result_x3f_3373_, 1);
v_processedSnap_3377_ = lean_ctor_get(v_val_3376_, 1);
lean_inc_ref(v_processedSnap_3377_);
lean_dec(v_val_3376_);
v___x_3378_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___x_3312_, v_processedSnap_3377_);
v___y_3332_ = v___y_3314_;
goto v___jp_3331_;
}
else
{
lean_dec_ref(v___x_3312_);
v___y_3332_ = v___y_3314_;
goto v___jp_3331_;
}
}
else
{
lean_object* v___x_3379_; lean_object* v___x_3381_; 
lean_dec(v___x_3330_);
lean_del_object(v___x_3326_);
lean_dec(v_snd_3324_);
lean_del_object(v___x_3319_);
lean_dec_ref(v___x_3312_);
lean_dec_ref(v_setupImports_3310_);
lean_dec(v___x_3309_);
lean_dec_ref(v_toProcessingContext_3308_);
lean_inc_ref(v___y_3314_);
v___x_3379_ = lean_apply_5(v___f_3313_, v_val_3368_, v_fst_3322_, v_fst_3323_, v___y_3314_, lean_box(0));
if (v_isShared_3371_ == 0)
{
lean_ctor_set_tag(v___x_3370_, 0);
lean_ctor_set(v___x_3370_, 0, v___x_3379_);
v___x_3381_ = v___x_3370_;
goto v_reusejp_3380_;
}
else
{
lean_object* v_reuseFailAlloc_3382_; 
v_reuseFailAlloc_3382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3382_, 0, v___x_3379_);
v___x_3381_ = v_reuseFailAlloc_3382_;
goto v_reusejp_3380_;
}
v_reusejp_3380_:
{
return v___x_3381_;
}
}
}
}
else
{
lean_dec_ref(v___f_3313_);
lean_dec_ref(v___x_3312_);
lean_dec(v_old_x3f_3311_);
v___y_3332_ = v___y_3314_;
goto v___jp_3331_;
}
v___jp_3331_:
{
lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; uint64_t v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; size_t v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3357_; 
v___x_3333_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_3324_);
v___x_3334_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
lean_inc(v_fst_3323_);
lean_inc(v_fst_3322_);
v___x_3335_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(v_setupImports_3310_, v___x_3330_, v_fst_3322_, v_fst_3323_, v___y_3332_);
v___x_3336_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3337_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_3309_, 2);
v___x_3338_ = l_Lean_Name_num___override(v___x_3337_, v___x_3309_);
v___x_3339_ = l_Lean_Name_str___override(v___x_3338_, v___x_3334_);
v___x_3340_ = l_Lean_Name_str___override(v___x_3339_, v___x_3336_);
v___x_3341_ = l_Lean_Name_str___override(v___x_3340_, v___x_3334_);
v___x_3342_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3343_ = l_Lean_Name_str___override(v___x_3341_, v___x_3342_);
v___x_3344_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1));
v___x_3345_ = l_Lean_Name_str___override(v___x_3343_, v___x_3344_);
v___x_3346_ = l_Lean_Name_toString(v___x_3345_, v___x_3329_);
v___x_3347_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3348_ = lean_box(0);
v___x_3349_ = 0ULL;
v___x_3350_ = lean_unsigned_to_nat(32u);
v___x_3351_ = lean_mk_empty_array_with_capacity(v___x_3350_);
v___x_3352_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3353_ = ((size_t)5ULL);
v___x_3354_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3354_, 0, v___x_3352_);
lean_ctor_set(v___x_3354_, 1, v___x_3351_);
lean_ctor_set(v___x_3354_, 2, v___x_3309_);
lean_ctor_set(v___x_3354_, 3, v___x_3309_);
lean_ctor_set_usize(v___x_3354_, 4, v___x_3353_);
v___x_3355_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3355_, 0, v___x_3354_);
lean_ctor_set_uint64(v___x_3355_, sizeof(void*)*1, v___x_3349_);
if (v_isShared_3327_ == 0)
{
lean_ctor_set(v___x_3326_, 1, v___x_3335_);
v___x_3357_ = v___x_3326_;
goto v_reusejp_3356_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v_fst_3323_);
lean_ctor_set(v_reuseFailAlloc_3367_, 1, v___x_3335_);
v___x_3357_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3356_;
}
v_reusejp_3356_:
{
lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3365_; 
v___x_3358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3358_, 0, v___x_3357_);
lean_inc_ref(v___x_3355_);
lean_inc_ref(v___x_3346_);
v___x_3359_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3359_, 0, v___x_3346_);
lean_ctor_set(v___x_3359_, 1, v___x_3347_);
lean_ctor_set(v___x_3359_, 2, v___x_3348_);
lean_ctor_set(v___x_3359_, 3, v___x_3355_);
lean_ctor_set_uint8(v___x_3359_, sizeof(void*)*4, v___x_3328_);
lean_inc(v_fst_3322_);
v___x_3360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3360_, 0, v_fst_3322_);
v___x_3361_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3361_, 0, v___x_3346_);
lean_ctor_set(v___x_3361_, 1, v___x_3333_);
lean_ctor_set(v___x_3361_, 2, v___x_3348_);
lean_ctor_set(v___x_3361_, 3, v___x_3355_);
lean_ctor_set_uint8(v___x_3361_, sizeof(void*)*4, v___x_3328_);
v___x_3362_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3360_, v___x_3361_);
v___x_3363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3363_, 0, v___x_3359_);
lean_ctor_set(v___x_3363_, 1, v___x_3362_);
lean_ctor_set(v___x_3363_, 2, v_toProcessingContext_3308_);
lean_ctor_set(v___x_3363_, 3, v_fst_3322_);
lean_ctor_set(v___x_3363_, 4, v___x_3358_);
if (v_isShared_3320_ == 0)
{
lean_ctor_set(v___x_3319_, 0, v___x_3363_);
v___x_3365_ = v___x_3319_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v___x_3363_);
v___x_3365_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
return v___x_3365_;
}
}
}
}
else
{
lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; uint64_t v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; size_t v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; uint8_t v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3413_; 
lean_del_object(v___x_3326_);
lean_dec(v_fst_3323_);
lean_dec_ref(v___f_3313_);
lean_dec_ref(v___x_3312_);
lean_dec(v_old_x3f_3311_);
lean_dec_ref(v_setupImports_3310_);
v___x_3384_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_3324_);
v___x_3385_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_3386_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3387_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_3309_, 2);
v___x_3388_ = l_Lean_Name_num___override(v___x_3387_, v___x_3309_);
v___x_3389_ = l_Lean_Name_str___override(v___x_3388_, v___x_3385_);
v___x_3390_ = l_Lean_Name_str___override(v___x_3389_, v___x_3386_);
v___x_3391_ = l_Lean_Name_str___override(v___x_3390_, v___x_3385_);
v___x_3392_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3393_ = l_Lean_Name_str___override(v___x_3391_, v___x_3392_);
v___x_3394_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1));
v___x_3395_ = l_Lean_Name_str___override(v___x_3393_, v___x_3394_);
v___x_3396_ = l_Lean_Name_toString(v___x_3395_, v___x_3329_);
v___x_3397_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3398_ = lean_box(0);
v___x_3399_ = 0ULL;
v___x_3400_ = lean_unsigned_to_nat(32u);
v___x_3401_ = lean_mk_empty_array_with_capacity(v___x_3400_);
v___x_3402_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3403_ = ((size_t)5ULL);
v___x_3404_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3404_, 0, v___x_3402_);
lean_ctor_set(v___x_3404_, 1, v___x_3401_);
lean_ctor_set(v___x_3404_, 2, v___x_3309_);
lean_ctor_set(v___x_3404_, 3, v___x_3309_);
lean_ctor_set_usize(v___x_3404_, 4, v___x_3403_);
v___x_3405_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3405_, 0, v___x_3404_);
lean_ctor_set_uint64(v___x_3405_, sizeof(void*)*1, v___x_3399_);
lean_inc_ref(v___x_3405_);
lean_inc_ref(v___x_3396_);
v___x_3406_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3406_, 0, v___x_3396_);
lean_ctor_set(v___x_3406_, 1, v___x_3397_);
lean_ctor_set(v___x_3406_, 2, v___x_3398_);
lean_ctor_set(v___x_3406_, 3, v___x_3405_);
lean_ctor_set_uint8(v___x_3406_, sizeof(void*)*4, v___x_3328_);
lean_inc(v_fst_3322_);
v___x_3407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3407_, 0, v_fst_3322_);
v___x_3408_ = 0;
v___x_3409_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3409_, 0, v___x_3396_);
lean_ctor_set(v___x_3409_, 1, v___x_3384_);
lean_ctor_set(v___x_3409_, 2, v___x_3398_);
lean_ctor_set(v___x_3409_, 3, v___x_3405_);
lean_ctor_set_uint8(v___x_3409_, sizeof(void*)*4, v___x_3408_);
v___x_3410_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3407_, v___x_3409_);
v___x_3411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3411_, 0, v___x_3406_);
lean_ctor_set(v___x_3411_, 1, v___x_3410_);
lean_ctor_set(v___x_3411_, 2, v_toProcessingContext_3308_);
lean_ctor_set(v___x_3411_, 3, v_fst_3322_);
lean_ctor_set(v___x_3411_, 4, v___x_3398_);
if (v_isShared_3320_ == 0)
{
lean_ctor_set(v___x_3319_, 0, v___x_3411_);
v___x_3413_ = v___x_3319_;
goto v_reusejp_3412_;
}
else
{
lean_object* v_reuseFailAlloc_3414_; 
v_reuseFailAlloc_3414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3414_, 0, v___x_3411_);
v___x_3413_ = v_reuseFailAlloc_3414_;
goto v_reusejp_3412_;
}
v_reusejp_3412_:
{
return v___x_3413_;
}
}
}
}
}
else
{
lean_object* v_a_3417_; lean_object* v___x_3419_; uint8_t v_isShared_3420_; uint8_t v_isSharedCheck_3424_; 
lean_dec_ref(v___f_3313_);
lean_dec_ref(v___x_3312_);
lean_dec(v_old_x3f_3311_);
lean_dec_ref(v_setupImports_3310_);
lean_dec(v___x_3309_);
lean_dec_ref(v_toProcessingContext_3308_);
v_a_3417_ = lean_ctor_get(v___x_3316_, 0);
v_isSharedCheck_3424_ = !lean_is_exclusive(v___x_3316_);
if (v_isSharedCheck_3424_ == 0)
{
v___x_3419_ = v___x_3316_;
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
else
{
lean_inc(v_a_3417_);
lean_dec(v___x_3316_);
v___x_3419_ = lean_box(0);
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
v_resetjp_3418_:
{
lean_object* v___x_3422_; 
if (v_isShared_3420_ == 0)
{
v___x_3422_ = v___x_3419_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3423_; 
v_reuseFailAlloc_3423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3423_, 0, v_a_3417_);
v___x_3422_ = v_reuseFailAlloc_3423_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
return v___x_3422_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4___boxed(lean_object* v_toProcessingContext_3425_, lean_object* v___x_3426_, lean_object* v_setupImports_3427_, lean_object* v_old_x3f_3428_, lean_object* v___x_3429_, lean_object* v___f_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_){
_start:
{
lean_object* v_res_3433_; 
v_res_3433_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(v_toProcessingContext_3425_, v___x_3426_, v_setupImports_3427_, v_old_x3f_3428_, v___x_3429_, v___f_3430_, v___y_3431_);
lean_dec_ref(v___y_3431_);
return v_res_3433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader(lean_object* v_setupImports_3434_, lean_object* v_old_x3f_3435_, lean_object* v_a_3436_){
_start:
{
lean_object* v_toProcessingContext_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___f_3441_; lean_object* v___f_3442_; lean_object* v___y_3444_; 
v_toProcessingContext_3438_ = lean_ctor_get(v_a_3436_, 0);
v___x_3439_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___x_3440_ = l_Lean_Language_Lean_instToSnapshotTreeHeaderProcessedSnapshot;
lean_inc_ref(v_a_3436_);
lean_inc_ref_n(v_toProcessingContext_3438_, 2);
v___f_3441_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___boxed), 7, 2);
lean_closure_set(v___f_3441_, 0, v_toProcessingContext_3438_);
lean_closure_set(v___f_3441_, 1, v_a_3436_);
v___f_3442_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__3), 3, 2);
lean_closure_set(v___f_3442_, 0, v___x_3439_);
lean_closure_set(v___f_3442_, 1, v_toProcessingContext_3438_);
if (lean_obj_tag(v_old_x3f_3435_) == 1)
{
lean_object* v_val_3448_; lean_object* v_result_x3f_3449_; 
v_val_3448_ = lean_ctor_get(v_old_x3f_3435_, 0);
v_result_x3f_3449_ = lean_ctor_get(v_val_3448_, 4);
if (lean_obj_tag(v_result_x3f_3449_) == 1)
{
lean_object* v_stx_3450_; lean_object* v_val_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; 
v_stx_3450_ = lean_ctor_get(v_val_3448_, 3);
v_val_3451_ = lean_ctor_get(v_result_x3f_3449_, 0);
lean_inc(v_val_3448_);
v___x_3452_ = l_Lean_Language_Lean_HeaderParsedSnapshot_processedResult(v_val_3448_);
v___x_3453_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v___x_3452_);
if (lean_obj_tag(v___x_3453_) == 1)
{
lean_object* v_val_3454_; 
v_val_3454_ = lean_ctor_get(v___x_3453_, 0);
lean_inc(v_val_3454_);
lean_dec_ref_known(v___x_3453_, 1);
if (lean_obj_tag(v_val_3454_) == 1)
{
lean_object* v_val_3455_; lean_object* v_firstCmdSnap_3456_; lean_object* v___x_3457_; 
v_val_3455_ = lean_ctor_get(v_val_3454_, 0);
lean_inc(v_val_3455_);
lean_dec_ref_known(v_val_3454_, 1);
v_firstCmdSnap_3456_ = lean_ctor_get(v_val_3455_, 1);
lean_inc_ref(v_firstCmdSnap_3456_);
lean_dec(v_val_3455_);
v___x_3457_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_firstCmdSnap_3456_);
if (lean_obj_tag(v___x_3457_) == 1)
{
lean_object* v_val_3458_; lean_object* v_nextCmdSnap_x3f_3459_; 
v_val_3458_ = lean_ctor_get(v___x_3457_, 0);
lean_inc(v_val_3458_);
lean_dec_ref_known(v___x_3457_, 1);
v_nextCmdSnap_x3f_3459_ = lean_ctor_get(v_val_3458_, 4);
lean_inc(v_nextCmdSnap_x3f_3459_);
lean_dec(v_val_3458_);
if (!lean_is_scalar(v_nextCmdSnap_x3f_3459_))
{
lean_object* v_val_3460_; lean_object* v___x_3461_; 
v_val_3460_ = lean_ctor_get(v_nextCmdSnap_x3f_3459_, 0);
lean_inc(v_val_3460_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3459_, 1);
v___x_3461_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_3460_);
if (lean_obj_tag(v___x_3461_) == 1)
{
lean_object* v_val_3462_; lean_object* v_parserState_3463_; lean_object* v_pos_3464_; uint8_t v___x_3465_; 
v_val_3462_ = lean_ctor_get(v___x_3461_, 0);
lean_inc(v_val_3462_);
lean_dec_ref_known(v___x_3461_, 1);
v_parserState_3463_ = lean_ctor_get(v_val_3462_, 2);
lean_inc_ref(v_parserState_3463_);
lean_dec(v_val_3462_);
v_pos_3464_ = lean_ctor_get(v_parserState_3463_, 0);
lean_inc(v_pos_3464_);
lean_dec_ref(v_parserState_3463_);
v___x_3465_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_3464_, v_a_3436_);
lean_dec(v_pos_3464_);
if (v___x_3465_ == 0)
{
v___y_3444_ = v_a_3436_;
goto v___jp_3443_;
}
else
{
lean_object* v_parserState_3466_; lean_object* v___x_3467_; 
lean_inc(v_stx_3450_);
lean_inc(v_val_3448_);
lean_dec_ref_known(v_old_x3f_3435_, 1);
lean_dec_ref(v___f_3442_);
lean_dec_ref(v___f_3441_);
lean_dec_ref(v_setupImports_3434_);
v_parserState_3466_ = lean_ctor_get(v_val_3451_, 0);
lean_inc_ref(v_parserState_3466_);
lean_inc_ref(v_toProcessingContext_3438_);
v___x_3467_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(v_toProcessingContext_3438_, v_a_3436_, v_val_3448_, v_stx_3450_, v_parserState_3466_, v_a_3436_);
return v___x_3467_;
}
}
else
{
lean_dec(v___x_3461_);
v___y_3444_ = v_a_3436_;
goto v___jp_3443_;
}
}
else
{
v___y_3444_ = v_a_3436_;
goto v___jp_3443_;
}
}
else
{
lean_dec(v___x_3457_);
v___y_3444_ = v_a_3436_;
goto v___jp_3443_;
}
}
else
{
lean_dec(v_val_3454_);
v___y_3444_ = v_a_3436_;
goto v___jp_3443_;
}
}
else
{
lean_dec(v___x_3453_);
v___y_3444_ = v_a_3436_;
goto v___jp_3443_;
}
}
else
{
v___y_3444_ = v_a_3436_;
goto v___jp_3443_;
}
}
else
{
v___y_3444_ = v_a_3436_;
goto v___jp_3443_;
}
v___jp_3443_:
{
lean_object* v___x_3445_; lean_object* v___f_3446_; lean_object* v___x_3447_; 
v___x_3445_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_toProcessingContext_3438_);
v___f_3446_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4___boxed), 8, 6);
lean_closure_set(v___f_3446_, 0, v_toProcessingContext_3438_);
lean_closure_set(v___f_3446_, 1, v___x_3445_);
lean_closure_set(v___f_3446_, 2, v_setupImports_3434_);
lean_closure_set(v___f_3446_, 3, v_old_x3f_3435_);
lean_closure_set(v___f_3446_, 4, v___x_3440_);
lean_closure_set(v___f_3446_, 5, v___f_3441_);
v___x_3447_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(v___f_3442_, v___f_3446_, v___y_3444_);
return v___x_3447_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___boxed(lean_object* v_setupImports_3468_, lean_object* v_old_x3f_3469_, lean_object* v_a_3470_, lean_object* v_a_3471_){
_start:
{
lean_object* v_res_3472_; 
v_res_3472_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader(v_setupImports_3468_, v_old_x3f_3469_, v_a_3470_);
lean_dec_ref(v_a_3470_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process(lean_object* v_setupImports_3473_, lean_object* v_old_x3f_3474_, lean_object* v_a_3475_){
_start:
{
lean_object* v___x_3477_; 
lean_inc(v_old_x3f_3474_);
v___x_3477_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___boxed), 4, 2);
lean_closure_set(v___x_3477_, 0, v_setupImports_3473_);
lean_closure_set(v___x_3477_, 1, v_old_x3f_3474_);
if (!lean_is_scalar(v_old_x3f_3474_))
{
lean_object* v_val_3480_; lean_object* v___x_3482_; uint8_t v_isShared_3483_; uint8_t v_isSharedCheck_3489_; 
v_val_3480_ = lean_ctor_get(v_old_x3f_3474_, 0);
v_isSharedCheck_3489_ = !lean_is_exclusive(v_old_x3f_3474_);
if (v_isSharedCheck_3489_ == 0)
{
v___x_3482_ = v_old_x3f_3474_;
v_isShared_3483_ = v_isSharedCheck_3489_;
goto v_resetjp_3481_;
}
else
{
lean_inc(v_val_3480_);
lean_dec(v_old_x3f_3474_);
v___x_3482_ = lean_box(0);
v_isShared_3483_ = v_isSharedCheck_3489_;
goto v_resetjp_3481_;
}
v_resetjp_3481_:
{
lean_object* v_ictx_3484_; lean_object* v___x_3486_; 
v_ictx_3484_ = lean_ctor_get(v_val_3480_, 2);
lean_inc_ref(v_ictx_3484_);
lean_dec(v_val_3480_);
if (v_isShared_3483_ == 0)
{
lean_ctor_set(v___x_3482_, 0, v_ictx_3484_);
v___x_3486_ = v___x_3482_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3488_; 
v_reuseFailAlloc_3488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3488_, 0, v_ictx_3484_);
v___x_3486_ = v_reuseFailAlloc_3488_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
lean_object* v___x_3487_; 
v___x_3487_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___x_3477_, v___x_3486_, v_a_3475_);
return v___x_3487_;
}
}
}
else
{
lean_object* v___x_3478_; lean_object* v___x_3479_; 
v___x_3478_ = lean_box(0);
v___x_3479_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___x_3477_, v___x_3478_, v_a_3475_);
return v___x_3479_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process___boxed(lean_object* v_setupImports_3490_, lean_object* v_old_x3f_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_){
_start:
{
lean_object* v_res_3494_; 
v_res_3494_ = l_Lean_Language_Lean_process(v_setupImports_3490_, v_old_x3f_3491_, v_a_3492_);
lean_dec_ref(v_a_3492_);
return v_res_3494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands(lean_object* v_inputCtx_3495_, lean_object* v_parserState_3496_, lean_object* v_commandState_3497_, lean_object* v_old_x3f_3498_){
_start:
{
lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3508_; 
v___x_3500_ = lean_io_promise_new();
v___x_3501_ = l_IO_CancelToken_new();
if (!lean_is_scalar(v_old_x3f_3498_))
{
lean_object* v_val_3524_; lean_object* v_snd_3525_; lean_object* v___x_3526_; 
v_val_3524_ = lean_ctor_get(v_old_x3f_3498_, 0);
v_snd_3525_ = lean_ctor_get(v_val_3524_, 1);
lean_inc(v_snd_3525_);
v___x_3526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3526_, 0, v_snd_3525_);
v___y_3508_ = v___x_3526_;
goto v___jp_3507_;
}
else
{
lean_object* v___x_3523_; 
v___x_3523_ = lean_box(0);
v___y_3508_ = v___x_3523_;
goto v___jp_3507_;
}
v___jp_3502_:
{
lean_object* v___x_3505_; lean_object* v___x_3506_; 
v___x_3505_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___y_3503_, v___y_3504_, v_inputCtx_3495_);
lean_dec(v___x_3505_);
v___x_3506_ = l_IO_Promise_result_x21___redArg(v___x_3500_);
lean_dec(v___x_3500_);
return v___x_3506_;
}
v___jp_3507_:
{
uint8_t v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; 
v___x_3509_ = 1;
v___x_3510_ = lean_box(0);
v___x_3511_ = lean_box(v___x_3509_);
lean_inc(v___x_3500_);
v___x_3512_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___boxed), 9, 7);
lean_closure_set(v___x_3512_, 0, v___y_3508_);
lean_closure_set(v___x_3512_, 1, v_parserState_3496_);
lean_closure_set(v___x_3512_, 2, v_commandState_3497_);
lean_closure_set(v___x_3512_, 3, v___x_3500_);
lean_closure_set(v___x_3512_, 4, v___x_3511_);
lean_closure_set(v___x_3512_, 5, v___x_3501_);
lean_closure_set(v___x_3512_, 6, v___x_3510_);
if (!lean_is_scalar(v_old_x3f_3498_))
{
lean_object* v_val_3514_; lean_object* v___x_3516_; uint8_t v_isShared_3517_; uint8_t v_isSharedCheck_3522_; 
v_val_3514_ = lean_ctor_get(v_old_x3f_3498_, 0);
v_isSharedCheck_3522_ = !lean_is_exclusive(v_old_x3f_3498_);
if (v_isSharedCheck_3522_ == 0)
{
v___x_3516_ = v_old_x3f_3498_;
v_isShared_3517_ = v_isSharedCheck_3522_;
goto v_resetjp_3515_;
}
else
{
lean_inc(v_val_3514_);
lean_dec(v_old_x3f_3498_);
v___x_3516_ = lean_box(0);
v_isShared_3517_ = v_isSharedCheck_3522_;
goto v_resetjp_3515_;
}
v_resetjp_3515_:
{
lean_object* v_fst_3518_; lean_object* v___x_3520_; 
v_fst_3518_ = lean_ctor_get(v_val_3514_, 0);
lean_inc(v_fst_3518_);
lean_dec(v_val_3514_);
if (v_isShared_3517_ == 0)
{
lean_ctor_set(v___x_3516_, 0, v_fst_3518_);
v___x_3520_ = v___x_3516_;
goto v_reusejp_3519_;
}
else
{
lean_object* v_reuseFailAlloc_3521_; 
v_reuseFailAlloc_3521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3521_, 0, v_fst_3518_);
v___x_3520_ = v_reuseFailAlloc_3521_;
goto v_reusejp_3519_;
}
v_reusejp_3519_:
{
v___y_3503_ = v___x_3512_;
v___y_3504_ = v___x_3520_;
goto v___jp_3502_;
}
}
}
else
{
lean_object* v___x_3513_; 
v___x_3513_ = lean_box(0);
v___y_3503_ = v___x_3512_;
v___y_3504_ = v___x_3513_;
goto v___jp_3502_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands___boxed(lean_object* v_inputCtx_3527_, lean_object* v_parserState_3528_, lean_object* v_commandState_3529_, lean_object* v_old_x3f_3530_, lean_object* v_a_3531_){
_start:
{
lean_object* v_res_3532_; 
v_res_3532_ = l_Lean_Language_Lean_processCommands(v_inputCtx_3527_, v_parserState_3528_, v_commandState_3529_, v_old_x3f_3530_);
lean_dec_ref(v_inputCtx_3527_);
return v_res_3532_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_waitForFinalCmdState_x3f_goCmd(lean_object* v_snap_3533_){
_start:
{
lean_object* v_nextCmdSnap_x3f_3534_; 
v_nextCmdSnap_x3f_3534_ = lean_ctor_get(v_snap_3533_, 4);
if (lean_obj_tag(v_nextCmdSnap_x3f_3534_) == 1)
{
lean_object* v_val_3535_; lean_object* v___x_3536_; 
lean_inc_ref(v_nextCmdSnap_x3f_3534_);
lean_dec_ref(v_snap_3533_);
v_val_3535_ = lean_ctor_get(v_nextCmdSnap_x3f_3534_, 0);
lean_inc(v_val_3535_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3534_, 1);
v___x_3536_ = l_Lean_Language_SnapshotTask_get___redArg(v_val_3535_);
v_snap_3533_ = v___x_3536_;
goto _start;
}
else
{
lean_object* v_elabSnap_3538_; lean_object* v_resultSnap_3539_; lean_object* v___x_3540_; lean_object* v_cmdState_3541_; lean_object* v___x_3542_; 
v_elabSnap_3538_ = lean_ctor_get(v_snap_3533_, 3);
lean_inc_ref(v_elabSnap_3538_);
lean_dec_ref(v_snap_3533_);
v_resultSnap_3539_ = lean_ctor_get(v_elabSnap_3538_, 2);
lean_inc_ref(v_resultSnap_3539_);
lean_dec_ref(v_elabSnap_3538_);
v___x_3540_ = l_Lean_Language_SnapshotTask_get___redArg(v_resultSnap_3539_);
v_cmdState_3541_ = lean_ctor_get(v___x_3540_, 1);
lean_inc_ref(v_cmdState_3541_);
lean_dec(v___x_3540_);
v___x_3542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3542_, 0, v_cmdState_3541_);
return v___x_3542_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_waitForFinalCmdState_x3f(lean_object* v_snap_3543_){
_start:
{
lean_object* v_result_x3f_3544_; 
v_result_x3f_3544_ = lean_ctor_get(v_snap_3543_, 4);
lean_inc(v_result_x3f_3544_);
lean_dec_ref(v_snap_3543_);
if (!lean_is_scalar(v_result_x3f_3544_))
{
lean_object* v_val_3546_; lean_object* v_processedSnap_3547_; lean_object* v___x_3548_; lean_object* v_result_x3f_3549_; 
v_val_3546_ = lean_ctor_get(v_result_x3f_3544_, 0);
lean_inc(v_val_3546_);
lean_dec_ref_known(v_result_x3f_3544_, 1);
v_processedSnap_3547_ = lean_ctor_get(v_val_3546_, 1);
lean_inc_ref(v_processedSnap_3547_);
lean_dec(v_val_3546_);
v___x_3548_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3547_);
v_result_x3f_3549_ = lean_ctor_get(v___x_3548_, 2);
lean_inc(v_result_x3f_3549_);
lean_dec(v___x_3548_);
if (!lean_is_scalar(v_result_x3f_3549_))
{
lean_object* v_val_3551_; lean_object* v_firstCmdSnap_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; 
v_val_3551_ = lean_ctor_get(v_result_x3f_3549_, 0);
lean_inc(v_val_3551_);
lean_dec_ref_known(v_result_x3f_3549_, 1);
v_firstCmdSnap_3552_ = lean_ctor_get(v_val_3551_, 1);
lean_inc_ref(v_firstCmdSnap_3552_);
lean_dec(v_val_3551_);
v___x_3553_ = l_Lean_Language_SnapshotTask_get___redArg(v_firstCmdSnap_3552_);
v___x_3554_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_waitForFinalCmdState_x3f_goCmd(v___x_3553_);
return v___x_3554_;
}
else
{
lean_object* v___x_3550_; 
v___x_3550_ = lean_box(0);
return v___x_3550_;
}
}
else
{
lean_object* v___x_3545_; 
v___x_3545_ = lean_box(0);
return v___x_3545_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(lean_object* v_f_3555_, lean_object* v_snap_3556_, lean_object* v_acc_3557_){
_start:
{
lean_object* v_nextCmdSnap_x3f_3558_; lean_object* v_acc_3559_; 
v_nextCmdSnap_x3f_3558_ = lean_ctor_get(v_snap_3556_, 4);
lean_inc(v_nextCmdSnap_x3f_3558_);
lean_inc(v_f_3555_);
v_acc_3559_ = lean_apply_2(v_f_3555_, v_acc_3557_, v_snap_3556_);
if (lean_obj_tag(v_nextCmdSnap_x3f_3558_) == 1)
{
lean_object* v_val_3560_; lean_object* v___x_3561_; 
v_val_3560_ = lean_ctor_get(v_nextCmdSnap_x3f_3558_, 0);
lean_inc(v_val_3560_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3558_, 1);
v___x_3561_ = l_Lean_Language_SnapshotTask_get___redArg(v_val_3560_);
v_snap_3556_ = v___x_3561_;
v_acc_3557_ = v_acc_3559_;
goto _start;
}
else
{
lean_dec(v_nextCmdSnap_x3f_3558_);
lean_dec(v_f_3555_);
return v_acc_3559_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go(lean_object* v_00_u03b1_3563_, lean_object* v_f_3564_, lean_object* v_snap_3565_, lean_object* v_acc_3566_){
_start:
{
lean_object* v___x_3567_; 
v___x_3567_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(v_f_3564_, v_snap_3565_, v_acc_3566_);
return v___x_3567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(lean_object* v_snap_3568_, lean_object* v_init_3569_, lean_object* v_f_3570_){
_start:
{
lean_object* v_result_x3f_3571_; 
v_result_x3f_3571_ = lean_ctor_get(v_snap_3568_, 4);
lean_inc(v_result_x3f_3571_);
lean_dec_ref(v_snap_3568_);
if (!lean_is_scalar(v_result_x3f_3571_))
{
lean_object* v_val_3573_; lean_object* v_processedSnap_3574_; lean_object* v___x_3575_; lean_object* v_result_x3f_3576_; 
v_val_3573_ = lean_ctor_get(v_result_x3f_3571_, 0);
lean_inc(v_val_3573_);
lean_dec_ref_known(v_result_x3f_3571_, 1);
v_processedSnap_3574_ = lean_ctor_get(v_val_3573_, 1);
lean_inc_ref(v_processedSnap_3574_);
lean_dec(v_val_3573_);
v___x_3575_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3574_);
v_result_x3f_3576_ = lean_ctor_get(v___x_3575_, 2);
lean_inc(v_result_x3f_3576_);
lean_dec(v___x_3575_);
if (!lean_is_scalar(v_result_x3f_3576_))
{
lean_object* v_val_3578_; lean_object* v___x_3580_; uint8_t v_isShared_3581_; uint8_t v_isSharedCheck_3588_; 
v_val_3578_ = lean_ctor_get(v_result_x3f_3576_, 0);
v_isSharedCheck_3588_ = !lean_is_exclusive(v_result_x3f_3576_);
if (v_isSharedCheck_3588_ == 0)
{
v___x_3580_ = v_result_x3f_3576_;
v_isShared_3581_ = v_isSharedCheck_3588_;
goto v_resetjp_3579_;
}
else
{
lean_inc(v_val_3578_);
lean_dec(v_result_x3f_3576_);
v___x_3580_ = lean_box(0);
v_isShared_3581_ = v_isSharedCheck_3588_;
goto v_resetjp_3579_;
}
v_resetjp_3579_:
{
lean_object* v_firstCmdSnap_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3586_; 
v_firstCmdSnap_3582_ = lean_ctor_get(v_val_3578_, 1);
lean_inc_ref(v_firstCmdSnap_3582_);
lean_dec(v_val_3578_);
v___x_3583_ = l_Lean_Language_SnapshotTask_get___redArg(v_firstCmdSnap_3582_);
v___x_3584_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(v_f_3570_, v___x_3583_, v_init_3569_);
if (v_isShared_3581_ == 0)
{
lean_ctor_set(v___x_3580_, 0, v___x_3584_);
v___x_3586_ = v___x_3580_;
goto v_reusejp_3585_;
}
else
{
lean_object* v_reuseFailAlloc_3587_; 
v_reuseFailAlloc_3587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3587_, 0, v___x_3584_);
v___x_3586_ = v_reuseFailAlloc_3587_;
goto v_reusejp_3585_;
}
v_reusejp_3585_:
{
return v___x_3586_;
}
}
}
else
{
lean_object* v___x_3577_; 
lean_dec(v_f_3570_);
lean_dec(v_init_3569_);
v___x_3577_ = lean_box(0);
return v___x_3577_;
}
}
else
{
lean_object* v___x_3572_; 
lean_dec(v_f_3570_);
lean_dec(v_init_3569_);
v___x_3572_ = lean_box(0);
return v___x_3572_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f(lean_object* v_00_u03b1_3589_, lean_object* v_snap_3590_, lean_object* v_init_3591_, lean_object* v_f_3592_){
_start:
{
lean_object* v___x_3593_; 
v___x_3593_ = l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(v_snap_3590_, v_init_3591_, v_f_3592_);
return v___x_3593_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__2(void){
_start:
{
uint8_t v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; 
v___x_3599_ = 1;
v___x_3600_ = ((lean_object*)(l_Lean_Language_Lean_truncateToHeader___closed__1));
v___x_3601_ = l_Lean_Name_toString(v___x_3600_, v___x_3599_);
return v___x_3601_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__3(void){
_start:
{
uint8_t v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
v___x_3602_ = 0;
v___x_3603_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3604_ = lean_box(0);
v___x_3605_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3606_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__2, &l_Lean_Language_Lean_truncateToHeader___closed__2_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__2);
v___x_3607_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3607_, 0, v___x_3606_);
lean_ctor_set(v___x_3607_, 1, v___x_3605_);
lean_ctor_set(v___x_3607_, 2, v___x_3604_);
lean_ctor_set(v___x_3607_, 3, v___x_3603_);
lean_ctor_set_uint8(v___x_3607_, sizeof(void*)*4, v___x_3602_);
return v___x_3607_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__4(void){
_start:
{
lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; 
v___x_3608_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__3, &l_Lean_Language_Lean_truncateToHeader___closed__3_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__3);
v___x_3609_ = lean_box(0);
v___x_3610_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3609_, v___x_3608_);
return v___x_3610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_truncateToHeader(lean_object* v_snap_3611_){
_start:
{
lean_object* v_result_x3f_3612_; 
v_result_x3f_3612_ = lean_ctor_get(v_snap_3611_, 4);
lean_inc(v_result_x3f_3612_);
if (lean_obj_tag(v_result_x3f_3612_) == 1)
{
lean_object* v_val_3613_; lean_object* v___x_3615_; uint8_t v_isShared_3616_; uint8_t v_isSharedCheck_3688_; 
v_val_3613_ = lean_ctor_get(v_result_x3f_3612_, 0);
v_isSharedCheck_3688_ = !lean_is_exclusive(v_result_x3f_3612_);
if (v_isSharedCheck_3688_ == 0)
{
v___x_3615_ = v_result_x3f_3612_;
v_isShared_3616_ = v_isSharedCheck_3688_;
goto v_resetjp_3614_;
}
else
{
lean_inc(v_val_3613_);
lean_dec(v_result_x3f_3612_);
v___x_3615_ = lean_box(0);
v_isShared_3616_ = v_isSharedCheck_3688_;
goto v_resetjp_3614_;
}
v_resetjp_3614_:
{
lean_object* v_toSnapshot_3617_; lean_object* v_metaSnap_3618_; lean_object* v_ictx_3619_; lean_object* v_stx_3620_; lean_object* v_parserState_3621_; lean_object* v_processedSnap_3622_; lean_object* v___x_3624_; uint8_t v_isShared_3625_; uint8_t v_isSharedCheck_3687_; 
v_toSnapshot_3617_ = lean_ctor_get(v_snap_3611_, 0);
v_metaSnap_3618_ = lean_ctor_get(v_snap_3611_, 1);
v_ictx_3619_ = lean_ctor_get(v_snap_3611_, 2);
v_stx_3620_ = lean_ctor_get(v_snap_3611_, 3);
v_parserState_3621_ = lean_ctor_get(v_val_3613_, 0);
v_processedSnap_3622_ = lean_ctor_get(v_val_3613_, 1);
v_isSharedCheck_3687_ = !lean_is_exclusive(v_val_3613_);
if (v_isSharedCheck_3687_ == 0)
{
v___x_3624_ = v_val_3613_;
v_isShared_3625_ = v_isSharedCheck_3687_;
goto v_resetjp_3623_;
}
else
{
lean_inc(v_processedSnap_3622_);
lean_inc(v_parserState_3621_);
lean_dec(v_val_3613_);
v___x_3624_ = lean_box(0);
v_isShared_3625_ = v_isSharedCheck_3687_;
goto v_resetjp_3623_;
}
v_resetjp_3623_:
{
lean_object* v_processed_3626_; lean_object* v_result_x3f_3627_; 
v_processed_3626_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3622_);
v_result_x3f_3627_ = lean_ctor_get(v_processed_3626_, 2);
lean_inc(v_result_x3f_3627_);
if (lean_obj_tag(v_result_x3f_3627_) == 1)
{
lean_object* v___x_3629_; uint8_t v_isShared_3630_; uint8_t v_isSharedCheck_3681_; 
lean_inc(v_stx_3620_);
lean_inc_ref(v_ictx_3619_);
lean_inc_ref(v_metaSnap_3618_);
lean_inc_ref(v_toSnapshot_3617_);
v_isSharedCheck_3681_ = !lean_is_exclusive(v_snap_3611_);
if (v_isSharedCheck_3681_ == 0)
{
lean_object* v_unused_3682_; lean_object* v_unused_3683_; lean_object* v_unused_3684_; lean_object* v_unused_3685_; lean_object* v_unused_3686_; 
v_unused_3682_ = lean_ctor_get(v_snap_3611_, 4);
lean_dec(v_unused_3682_);
v_unused_3683_ = lean_ctor_get(v_snap_3611_, 3);
lean_dec(v_unused_3683_);
v_unused_3684_ = lean_ctor_get(v_snap_3611_, 2);
lean_dec(v_unused_3684_);
v_unused_3685_ = lean_ctor_get(v_snap_3611_, 1);
lean_dec(v_unused_3685_);
v_unused_3686_ = lean_ctor_get(v_snap_3611_, 0);
lean_dec(v_unused_3686_);
v___x_3629_ = v_snap_3611_;
v_isShared_3630_ = v_isSharedCheck_3681_;
goto v_resetjp_3628_;
}
else
{
lean_dec(v_snap_3611_);
v___x_3629_ = lean_box(0);
v_isShared_3630_ = v_isSharedCheck_3681_;
goto v_resetjp_3628_;
}
v_resetjp_3628_:
{
lean_object* v_val_3631_; lean_object* v___x_3633_; uint8_t v_isShared_3634_; uint8_t v_isSharedCheck_3680_; 
v_val_3631_ = lean_ctor_get(v_result_x3f_3627_, 0);
v_isSharedCheck_3680_ = !lean_is_exclusive(v_result_x3f_3627_);
if (v_isSharedCheck_3680_ == 0)
{
v___x_3633_ = v_result_x3f_3627_;
v_isShared_3634_ = v_isSharedCheck_3680_;
goto v_resetjp_3632_;
}
else
{
lean_inc(v_val_3631_);
lean_dec(v_result_x3f_3627_);
v___x_3633_ = lean_box(0);
v_isShared_3634_ = v_isSharedCheck_3680_;
goto v_resetjp_3632_;
}
v_resetjp_3632_:
{
lean_object* v_toSnapshot_3635_; lean_object* v_metaSnap_3636_; lean_object* v___x_3638_; uint8_t v_isShared_3639_; uint8_t v_isSharedCheck_3678_; 
v_toSnapshot_3635_ = lean_ctor_get(v_processed_3626_, 0);
v_metaSnap_3636_ = lean_ctor_get(v_processed_3626_, 1);
v_isSharedCheck_3678_ = !lean_is_exclusive(v_processed_3626_);
if (v_isSharedCheck_3678_ == 0)
{
lean_object* v_unused_3679_; 
v_unused_3679_ = lean_ctor_get(v_processed_3626_, 2);
lean_dec(v_unused_3679_);
v___x_3638_ = v_processed_3626_;
v_isShared_3639_ = v_isSharedCheck_3678_;
goto v_resetjp_3637_;
}
else
{
lean_inc(v_metaSnap_3636_);
lean_inc(v_toSnapshot_3635_);
lean_dec(v_processed_3626_);
v___x_3638_ = lean_box(0);
v_isShared_3639_ = v_isSharedCheck_3678_;
goto v_resetjp_3637_;
}
v_resetjp_3637_:
{
lean_object* v_cmdState_3640_; lean_object* v___x_3642_; uint8_t v_isShared_3643_; uint8_t v_isSharedCheck_3676_; 
v_cmdState_3640_ = lean_ctor_get(v_val_3631_, 0);
v_isSharedCheck_3676_ = !lean_is_exclusive(v_val_3631_);
if (v_isSharedCheck_3676_ == 0)
{
lean_object* v_unused_3677_; 
v_unused_3677_ = lean_ctor_get(v_val_3631_, 1);
lean_dec(v_unused_3677_);
v___x_3642_ = v_val_3631_;
v_isShared_3643_ = v_isSharedCheck_3676_;
goto v_resetjp_3641_;
}
else
{
lean_inc(v_cmdState_3640_);
lean_dec(v_val_3631_);
v___x_3642_ = lean_box(0);
v_isShared_3643_ = v_isSharedCheck_3676_;
goto v_resetjp_3641_;
}
v_resetjp_3641_:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v_resultSnap_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v_elabSnap_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v_termCmd_3655_; lean_object* v___x_3656_; lean_object* v___x_3658_; 
v___x_3644_ = lean_box(0);
v___x_3645_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__3, &l_Lean_Language_Lean_truncateToHeader___closed__3_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__3);
v___x_3646_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4));
lean_inc_ref(v_cmdState_3640_);
v_resultSnap_3647_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_resultSnap_3647_, 0, v___x_3645_);
lean_ctor_set(v_resultSnap_3647_, 1, v_cmdState_3640_);
lean_ctor_set(v_resultSnap_3647_, 2, v___x_3646_);
v___x_3648_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3);
v___x_3649_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3644_, v_resultSnap_3647_);
v___x_3650_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__4, &l_Lean_Language_Lean_truncateToHeader___closed__4_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__4);
v___x_3651_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5);
v_elabSnap_3652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_elabSnap_3652_, 0, v___x_3645_);
lean_ctor_set(v_elabSnap_3652_, 1, v___x_3648_);
lean_ctor_set(v_elabSnap_3652_, 2, v___x_3649_);
lean_ctor_set(v_elabSnap_3652_, 3, v___x_3650_);
lean_ctor_set(v_elabSnap_3652_, 4, v___x_3651_);
v___x_3653_ = lean_box(0);
v___x_3654_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v_termCmd_3655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_termCmd_3655_, 0, v___x_3645_);
lean_ctor_set(v_termCmd_3655_, 1, v___x_3653_);
lean_ctor_set(v_termCmd_3655_, 2, v___x_3654_);
lean_ctor_set(v_termCmd_3655_, 3, v_elabSnap_3652_);
lean_ctor_set(v_termCmd_3655_, 4, v___x_3644_);
v___x_3656_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3644_, v_termCmd_3655_);
if (v_isShared_3643_ == 0)
{
lean_ctor_set(v___x_3642_, 1, v___x_3656_);
v___x_3658_ = v___x_3642_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3675_; 
v_reuseFailAlloc_3675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3675_, 0, v_cmdState_3640_);
lean_ctor_set(v_reuseFailAlloc_3675_, 1, v___x_3656_);
v___x_3658_ = v_reuseFailAlloc_3675_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
lean_object* v___x_3660_; 
if (v_isShared_3634_ == 0)
{
lean_ctor_set(v___x_3633_, 0, v___x_3658_);
v___x_3660_ = v___x_3633_;
goto v_reusejp_3659_;
}
else
{
lean_object* v_reuseFailAlloc_3674_; 
v_reuseFailAlloc_3674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3674_, 0, v___x_3658_);
v___x_3660_ = v_reuseFailAlloc_3674_;
goto v_reusejp_3659_;
}
v_reusejp_3659_:
{
lean_object* v_newProcessed_3662_; 
if (v_isShared_3639_ == 0)
{
lean_ctor_set(v___x_3638_, 2, v___x_3660_);
v_newProcessed_3662_ = v___x_3638_;
goto v_reusejp_3661_;
}
else
{
lean_object* v_reuseFailAlloc_3673_; 
v_reuseFailAlloc_3673_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3673_, 0, v_toSnapshot_3635_);
lean_ctor_set(v_reuseFailAlloc_3673_, 1, v_metaSnap_3636_);
lean_ctor_set(v_reuseFailAlloc_3673_, 2, v___x_3660_);
v_newProcessed_3662_ = v_reuseFailAlloc_3673_;
goto v_reusejp_3661_;
}
v_reusejp_3661_:
{
lean_object* v___x_3663_; lean_object* v___x_3665_; 
v___x_3663_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3644_, v_newProcessed_3662_);
if (v_isShared_3625_ == 0)
{
lean_ctor_set(v___x_3624_, 1, v___x_3663_);
v___x_3665_ = v___x_3624_;
goto v_reusejp_3664_;
}
else
{
lean_object* v_reuseFailAlloc_3672_; 
v_reuseFailAlloc_3672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3672_, 0, v_parserState_3621_);
lean_ctor_set(v_reuseFailAlloc_3672_, 1, v___x_3663_);
v___x_3665_ = v_reuseFailAlloc_3672_;
goto v_reusejp_3664_;
}
v_reusejp_3664_:
{
lean_object* v___x_3667_; 
if (v_isShared_3616_ == 0)
{
lean_ctor_set(v___x_3615_, 0, v___x_3665_);
v___x_3667_ = v___x_3615_;
goto v_reusejp_3666_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v___x_3665_);
v___x_3667_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3666_;
}
v_reusejp_3666_:
{
lean_object* v___x_3669_; 
if (v_isShared_3630_ == 0)
{
lean_ctor_set(v___x_3629_, 4, v___x_3667_);
v___x_3669_ = v___x_3629_;
goto v_reusejp_3668_;
}
else
{
lean_object* v_reuseFailAlloc_3670_; 
v_reuseFailAlloc_3670_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3670_, 0, v_toSnapshot_3617_);
lean_ctor_set(v_reuseFailAlloc_3670_, 1, v_metaSnap_3618_);
lean_ctor_set(v_reuseFailAlloc_3670_, 2, v_ictx_3619_);
lean_ctor_set(v_reuseFailAlloc_3670_, 3, v_stx_3620_);
lean_ctor_set(v_reuseFailAlloc_3670_, 4, v___x_3667_);
v___x_3669_ = v_reuseFailAlloc_3670_;
goto v_reusejp_3668_;
}
v_reusejp_3668_:
{
return v___x_3669_;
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
lean_dec(v_result_x3f_3627_);
lean_dec(v_processed_3626_);
lean_del_object(v___x_3624_);
lean_dec_ref(v_parserState_3621_);
lean_del_object(v___x_3615_);
return v_snap_3611_;
}
}
}
}
else
{
lean_dec(v_result_x3f_3612_);
return v_snap_3611_;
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
