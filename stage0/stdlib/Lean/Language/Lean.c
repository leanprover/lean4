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
double lean_float_of_nat(lean_object*);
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Language_diagnosticsOfHeaderError(lean_object*, lean_object*);
extern lean_object* l_Lean_Language_instInhabitedSnapshotLeaf;
extern lean_object* l_Lean_Language_Lean_instToSnapshotTreeHeaderProcessedSnapshot;
lean_object* l_Lean_Language_SnapshotTask_bindIO___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_parseHeader(lean_object*, lean_object*);
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
lean_object* lean_io_mono_nanos_now();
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
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "processHeader"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__1_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Import"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(36, 108, 229, 135, 237, 231, 134, 26)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__3_value;
static const lean_string_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "importing"};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__4_value)}};
static const lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5 = (const lean_object*)&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5_value;
static lean_once_cell_t l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__6;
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
if (lean_obj_tag(v_oldInputCtx_x3f_27_) == 0)
{
lean_object* v___x_34_; 
v___x_34_ = lean_box(0);
v___y_31_ = v___x_34_;
goto v___jp_30_;
}
else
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
if (lean_obj_tag(v_firstDiffPos_x3f_66_) == 0)
{
uint8_t v___x_67_; 
v___x_67_ = 0;
return v___x_67_;
}
else
{
lean_object* v_val_68_; lean_object* v___x_69_; lean_object* v___x_70_; uint8_t v___x_71_; 
v_val_68_ = lean_ctor_get(v_firstDiffPos_x3f_66_, 0);
v___x_69_ = lean_unsigned_to_nat(1u);
v___x_70_ = lean_nat_add(v_pos_63_, v___x_69_);
v___x_71_ = lean_nat_dec_le(v___x_70_, v_val_68_);
lean_dec(v___x_70_);
return v___x_71_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_isBeforeEditPos___boxed(lean_object* v_pos_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
uint8_t v_res_75_; lean_object* v_r_76_; 
v_res_75_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_72_, v_a_73_);
lean_dec_ref(v_a_73_);
lean_dec(v_pos_72_);
v_r_76_ = lean_box(v_res_75_);
return v_r_76_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13(void){
_start:
{
uint8_t v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_108_ = 1;
v___x_109_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__12));
v___x_110_ = l_Lean_Name_toString(v___x_109_, v___x_108_);
return v___x_110_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_111_ = lean_unsigned_to_nat(32u);
v___x_112_ = lean_mk_empty_array_with_capacity(v___x_111_);
v___x_113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
return v___x_113_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15(void){
_start:
{
size_t v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_114_ = ((size_t)5ULL);
v___x_115_ = lean_unsigned_to_nat(0u);
v___x_116_ = lean_unsigned_to_nat(32u);
v___x_117_ = lean_mk_empty_array_with_capacity(v___x_116_);
v___x_118_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_119_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_119_, 0, v___x_118_);
lean_ctor_set(v___x_119_, 1, v___x_117_);
lean_ctor_set(v___x_119_, 2, v___x_115_);
lean_ctor_set(v___x_119_, 3, v___x_115_);
lean_ctor_set_usize(v___x_119_, 4, v___x_114_);
return v___x_119_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16(void){
_start:
{
lean_object* v___x_120_; uint64_t v___x_121_; lean_object* v___x_122_; 
v___x_120_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__15);
v___x_121_ = 0ULL;
v___x_122_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_122_, 0, v___x_120_);
lean_ctor_set_uint64(v___x_122_, sizeof(void*)*1, v___x_121_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(lean_object* v_ex_123_, lean_object* v_act_124_, lean_object* v_a_125_){
_start:
{
lean_object* v___x_127_; 
lean_inc_ref(v_a_125_);
v___x_127_ = lean_apply_2(v_act_124_, v_a_125_, lean_box(0));
if (lean_obj_tag(v___x_127_) == 0)
{
lean_object* v_a_128_; 
lean_dec(v_ex_123_);
v_a_128_ = lean_ctor_get(v___x_127_, 0);
lean_inc(v_a_128_);
lean_dec_ref_known(v___x_127_, 1);
return v_a_128_;
}
else
{
lean_object* v_a_129_; lean_object* v_toProcessingContext_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; uint8_t v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v_a_129_ = lean_ctor_get(v___x_127_, 0);
lean_inc(v_a_129_);
lean_dec_ref_known(v___x_127_, 1);
v_toProcessingContext_130_ = lean_ctor_get(v_a_125_, 0);
v___x_131_ = lean_io_error_to_string(v_a_129_);
v___x_132_ = l_Lean_Language_diagnosticsOfHeaderError(v___x_131_, v_toProcessingContext_130_);
v___x_133_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__13);
v___x_134_ = lean_box(0);
v___x_135_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_136_ = 0;
v___x_137_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_137_, 0, v___x_133_);
lean_ctor_set(v___x_137_, 1, v___x_132_);
lean_ctor_set(v___x_137_, 2, v___x_134_);
lean_ctor_set(v___x_137_, 3, v___x_135_);
lean_ctor_set_uint8(v___x_137_, sizeof(void*)*4, v___x_136_);
v___x_138_ = lean_apply_1(v_ex_123_, v___x_137_);
return v___x_138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___boxed(lean_object* v_ex_139_, lean_object* v_act_140_, lean_object* v_a_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(v_ex_139_, v_act_140_, v_a_141_);
lean_dec_ref(v_a_141_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions(lean_object* v_00_u03b1_144_, lean_object* v_ex_145_, lean_object* v_act_146_, lean_object* v_a_147_){
_start:
{
lean_object* v___x_149_; 
v___x_149_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(v_ex_145_, v_act_146_, v_a_147_);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___boxed(lean_object* v_00_u03b1_150_, lean_object* v_ex_151_, lean_object* v_act_152_, lean_object* v_a_153_, lean_object* v_a_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions(v_00_u03b1_150_, v_ex_151_, v_act_152_, v_a_153_);
lean_dec_ref(v_a_153_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(lean_object* v_o_159_, lean_object* v_k_160_, uint8_t v_v_161_){
_start:
{
lean_object* v_map_162_; uint8_t v_hasTrace_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_177_; 
v_map_162_ = lean_ctor_get(v_o_159_, 0);
v_hasTrace_163_ = lean_ctor_get_uint8(v_o_159_, sizeof(void*)*1);
v_isSharedCheck_177_ = !lean_is_exclusive(v_o_159_);
if (v_isSharedCheck_177_ == 0)
{
v___x_165_ = v_o_159_;
v_isShared_166_ = v_isSharedCheck_177_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_map_162_);
lean_dec(v_o_159_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_177_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_167_, 0, v_v_161_);
lean_inc(v_k_160_);
v___x_168_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_160_, v___x_167_, v_map_162_);
if (v_hasTrace_163_ == 0)
{
lean_object* v___x_169_; uint8_t v___x_170_; lean_object* v___x_172_; 
v___x_169_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_170_ = l_Lean_Name_isPrefixOf(v___x_169_, v_k_160_);
lean_dec(v_k_160_);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_168_);
v___x_172_ = v___x_165_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_168_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
lean_ctor_set_uint8(v___x_172_, sizeof(void*)*1, v___x_170_);
return v___x_172_;
}
}
else
{
lean_object* v___x_175_; 
lean_dec(v_k_160_);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_168_);
v___x_175_ = v___x_165_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v___x_168_);
lean_ctor_set_uint8(v_reuseFailAlloc_176_, sizeof(void*)*1, v_hasTrace_163_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
return v___x_175_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___boxed(lean_object* v_o_178_, lean_object* v_k_179_, lean_object* v_v_180_){
_start:
{
uint8_t v_v_boxed_181_; lean_object* v_res_182_; 
v_v_boxed_181_ = lean_unbox(v_v_180_);
v_res_182_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(v_o_178_, v_k_179_, v_v_boxed_181_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__1(lean_object* v_o_183_, lean_object* v_k_184_, lean_object* v_v_185_){
_start:
{
lean_object* v_map_186_; uint8_t v_hasTrace_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_201_; 
v_map_186_ = lean_ctor_get(v_o_183_, 0);
v_hasTrace_187_ = lean_ctor_get_uint8(v_o_183_, sizeof(void*)*1);
v_isSharedCheck_201_ = !lean_is_exclusive(v_o_183_);
if (v_isSharedCheck_201_ == 0)
{
v___x_189_ = v_o_183_;
v_isShared_190_ = v_isSharedCheck_201_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_map_186_);
lean_dec(v_o_183_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_201_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_191_, 0, v_v_185_);
lean_inc(v_k_184_);
v___x_192_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_184_, v___x_191_, v_map_186_);
if (v_hasTrace_187_ == 0)
{
lean_object* v___x_193_; uint8_t v___x_194_; lean_object* v___x_196_; 
v___x_193_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_194_ = l_Lean_Name_isPrefixOf(v___x_193_, v_k_184_);
lean_dec(v_k_184_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 0, v___x_192_);
v___x_196_ = v___x_189_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v___x_192_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_ctor_set_uint8(v___x_196_, sizeof(void*)*1, v___x_194_);
return v___x_196_;
}
}
else
{
lean_object* v___x_199_; 
lean_dec(v_k_184_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 0, v___x_192_);
v___x_199_ = v___x_189_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v___x_192_);
lean_ctor_set_uint8(v_reuseFailAlloc_200_, sizeof(void*)*1, v_hasTrace_187_);
v___x_199_ = v_reuseFailAlloc_200_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
return v___x_199_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__2(lean_object* v_o_202_, lean_object* v_k_203_, lean_object* v_v_204_){
_start:
{
lean_object* v_map_205_; uint8_t v_hasTrace_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_220_; 
v_map_205_ = lean_ctor_get(v_o_202_, 0);
v_hasTrace_206_ = lean_ctor_get_uint8(v_o_202_, sizeof(void*)*1);
v_isSharedCheck_220_ = !lean_is_exclusive(v_o_202_);
if (v_isSharedCheck_220_ == 0)
{
v___x_208_ = v_o_202_;
v_isShared_209_ = v_isSharedCheck_220_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_map_205_);
lean_dec(v_o_202_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_220_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_210_, 0, v_v_204_);
lean_inc(v_k_203_);
v___x_211_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_203_, v___x_210_, v_map_205_);
if (v_hasTrace_206_ == 0)
{
lean_object* v___x_212_; uint8_t v___x_213_; lean_object* v___x_215_; 
v___x_212_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_213_ = l_Lean_Name_isPrefixOf(v___x_212_, v_k_203_);
lean_dec(v_k_203_);
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 0, v___x_211_);
v___x_215_ = v___x_208_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_211_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_ctor_set_uint8(v___x_215_, sizeof(void*)*1, v___x_213_);
return v___x_215_;
}
}
else
{
lean_object* v___x_218_; 
lean_dec(v_k_203_);
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 0, v___x_211_);
v___x_218_ = v___x_208_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v___x_211_);
lean_ctor_set_uint8(v_reuseFailAlloc_219_, sizeof(void*)*1, v_hasTrace_206_);
v___x_218_ = v_reuseFailAlloc_219_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
return v___x_218_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_setOption(lean_object* v_opts_228_, lean_object* v_decl_229_, lean_object* v_name_230_, lean_object* v_val_231_){
_start:
{
lean_object* v_defValue_233_; 
v_defValue_233_ = lean_ctor_get(v_decl_229_, 2);
lean_inc_ref(v_defValue_233_);
lean_dec_ref(v_decl_229_);
switch(lean_obj_tag(v_defValue_233_))
{
case 1:
{
lean_object* v___x_234_; uint8_t v___x_235_; 
lean_dec_ref_known(v_defValue_233_, 0);
v___x_234_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__0));
v___x_235_ = lean_string_dec_eq(v_val_231_, v___x_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_236_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__1));
v___x_237_ = lean_string_dec_eq(v_val_231_, v___x_236_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
lean_dec(v_name_230_);
lean_dec_ref(v_opts_228_);
v___x_238_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__2));
v___x_239_ = lean_string_append(v___x_238_, v_val_231_);
lean_dec_ref(v_val_231_);
v___x_240_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__3));
v___x_241_ = lean_string_append(v___x_239_, v___x_240_);
v___x_242_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
v___x_243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
return v___x_243_;
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; 
lean_dec_ref(v_val_231_);
v___x_244_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(v_opts_228_, v_name_230_, v___x_235_);
v___x_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
return v___x_245_;
}
}
else
{
lean_object* v___x_246_; lean_object* v___x_247_; 
lean_dec_ref(v_val_231_);
v___x_246_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0(v_opts_228_, v_name_230_, v___x_235_);
v___x_247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
return v___x_247_;
}
}
case 3:
{
lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_272_; 
v_isSharedCheck_272_ = !lean_is_exclusive(v_defValue_233_);
if (v_isSharedCheck_272_ == 0)
{
lean_object* v_unused_273_; 
v_unused_273_ = lean_ctor_get(v_defValue_233_, 0);
lean_dec(v_unused_273_);
v___x_249_ = v_defValue_233_;
v_isShared_250_ = v_isSharedCheck_272_;
goto v_resetjp_248_;
}
else
{
lean_dec(v_defValue_233_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_272_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = lean_string_utf8_byte_size(v_val_231_);
lean_inc_ref(v_val_231_);
v___x_253_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_253_, 0, v_val_231_);
lean_ctor_set(v___x_253_, 1, v___x_251_);
lean_ctor_set(v___x_253_, 2, v___x_252_);
v___x_254_ = lean_string_slice_to_nat(v___x_253_);
if (lean_obj_tag(v___x_254_) == 1)
{
lean_object* v_val_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_263_; 
lean_del_object(v___x_249_);
lean_dec_ref(v_val_231_);
v_val_255_ = lean_ctor_get(v___x_254_, 0);
v_isSharedCheck_263_ = !lean_is_exclusive(v___x_254_);
if (v_isSharedCheck_263_ == 0)
{
v___x_257_ = v___x_254_;
v_isShared_258_ = v_isSharedCheck_263_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_val_255_);
lean_dec(v___x_254_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_263_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_259_; lean_object* v___x_261_; 
v___x_259_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__1(v_opts_228_, v_name_230_, v_val_255_);
if (v_isShared_258_ == 0)
{
lean_ctor_set_tag(v___x_257_, 0);
lean_ctor_set(v___x_257_, 0, v___x_259_);
v___x_261_ = v___x_257_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_259_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
return v___x_261_;
}
}
}
else
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_269_; 
lean_dec(v___x_254_);
lean_dec(v_name_230_);
lean_dec_ref(v_opts_228_);
v___x_264_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__2));
v___x_265_ = lean_string_append(v___x_264_, v_val_231_);
lean_dec_ref(v_val_231_);
v___x_266_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__4));
v___x_267_ = lean_string_append(v___x_265_, v___x_266_);
if (v_isShared_250_ == 0)
{
lean_ctor_set_tag(v___x_249_, 18);
lean_ctor_set(v___x_249_, 0, v___x_267_);
v___x_269_ = v___x_249_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v___x_267_);
v___x_269_ = v_reuseFailAlloc_271_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
lean_object* v___x_270_; 
v___x_270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
return v___x_270_;
}
}
}
}
case 0:
{
lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_281_; 
v_isSharedCheck_281_ = !lean_is_exclusive(v_defValue_233_);
if (v_isSharedCheck_281_ == 0)
{
lean_object* v_unused_282_; 
v_unused_282_ = lean_ctor_get(v_defValue_233_, 0);
lean_dec(v_unused_282_);
v___x_275_ = v_defValue_233_;
v_isShared_276_ = v_isSharedCheck_281_;
goto v_resetjp_274_;
}
else
{
lean_dec(v_defValue_233_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_281_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_277_; lean_object* v___x_279_; 
v___x_277_ = l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__2(v_opts_228_, v_name_230_, v_val_231_);
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 0, v___x_277_);
v___x_279_ = v___x_275_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___x_277_);
v___x_279_ = v_reuseFailAlloc_280_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
return v___x_279_;
}
}
}
default: 
{
lean_object* v___x_283_; uint8_t v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
lean_dec_ref(v_defValue_233_);
lean_dec_ref(v_val_231_);
lean_dec_ref(v_opts_228_);
v___x_283_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__5));
v___x_284_ = 1;
v___x_285_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_230_, v___x_284_);
v___x_286_ = lean_string_append(v___x_283_, v___x_285_);
lean_dec_ref(v___x_285_);
v___x_287_ = ((lean_object*)(l_Lean_Language_Lean_setOption___closed__6));
v___x_288_ = lean_string_append(v___x_286_, v___x_287_);
v___x_289_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
v___x_290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
return v___x_290_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_setOption___boxed(lean_object* v_opts_291_, lean_object* v_decl_292_, lean_object* v_name_293_, lean_object* v_val_294_, lean_object* v_a_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_Lean_Language_Lean_setOption(v_opts_291_, v_decl_292_, v_name_293_, v_val_294_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Language_Lean_reparseOptions_spec__0(lean_object* v_o_297_, lean_object* v_k_298_, lean_object* v_v_299_){
_start:
{
lean_object* v_map_300_; uint8_t v_hasTrace_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_314_; 
v_map_300_ = lean_ctor_get(v_o_297_, 0);
v_hasTrace_301_ = lean_ctor_get_uint8(v_o_297_, sizeof(void*)*1);
v_isSharedCheck_314_ = !lean_is_exclusive(v_o_297_);
if (v_isSharedCheck_314_ == 0)
{
v___x_303_ = v_o_297_;
v_isShared_304_ = v_isSharedCheck_314_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_map_300_);
lean_dec(v_o_297_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_314_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v___x_305_; 
lean_inc(v_k_298_);
v___x_305_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_298_, v_v_299_, v_map_300_);
if (v_hasTrace_301_ == 0)
{
lean_object* v___x_306_; uint8_t v___x_307_; lean_object* v___x_309_; 
v___x_306_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_307_ = l_Lean_Name_isPrefixOf(v___x_306_, v_k_298_);
lean_dec(v_k_298_);
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 0, v___x_305_);
v___x_309_ = v___x_303_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v___x_305_);
v___x_309_ = v_reuseFailAlloc_310_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
lean_ctor_set_uint8(v___x_309_, sizeof(void*)*1, v___x_307_);
return v___x_309_;
}
}
else
{
lean_object* v___x_312_; 
lean_dec(v_k_298_);
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 0, v___x_305_);
v___x_312_ = v___x_303_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_305_);
lean_ctor_set_uint8(v_reuseFailAlloc_313_, sizeof(void*)*1, v_hasTrace_301_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(lean_object* v_a_321_, lean_object* v_init_322_, lean_object* v_x_323_){
_start:
{
if (lean_obj_tag(v_x_323_) == 0)
{
lean_object* v_k_325_; lean_object* v_v_326_; lean_object* v_l_327_; lean_object* v_r_328_; lean_object* v___x_329_; 
v_k_325_ = lean_ctor_get(v_x_323_, 1);
lean_inc(v_k_325_);
v_v_326_ = lean_ctor_get(v_x_323_, 2);
lean_inc(v_v_326_);
v_l_327_ = lean_ctor_get(v_x_323_, 3);
lean_inc(v_l_327_);
v_r_328_ = lean_ctor_get(v_x_323_, 4);
lean_inc(v_r_328_);
lean_dec_ref_known(v_x_323_, 5);
v___x_329_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(v_a_321_, v_init_322_, v_l_327_);
if (lean_obj_tag(v___x_329_) == 0)
{
lean_object* v_a_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_378_; 
v_a_330_ = lean_ctor_get(v___x_329_, 0);
v_isSharedCheck_378_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_378_ == 0)
{
v___x_332_ = v___x_329_;
v_isShared_333_ = v_isSharedCheck_378_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_a_330_);
lean_dec(v___x_329_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_378_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v_a_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_377_; 
v_a_334_ = lean_ctor_get(v_a_330_, 0);
v_isSharedCheck_377_ = !lean_is_exclusive(v_a_330_);
if (v_isSharedCheck_377_ == 0)
{
v___x_336_ = v_a_330_;
v_isShared_337_ = v_isSharedCheck_377_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_a_334_);
lean_dec(v_a_330_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_377_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_338_ = l_Lean_Name_getRoot(v_k_325_);
v___x_339_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__1));
v___x_340_ = lean_box(0);
v___x_341_ = l_Lean_Name_replacePrefix(v_k_325_, v___x_339_, v___x_340_);
v___x_342_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_321_, v___x_341_);
if (lean_obj_tag(v___x_342_) == 1)
{
lean_dec(v___x_338_);
lean_del_object(v___x_336_);
lean_del_object(v___x_332_);
if (lean_obj_tag(v_v_326_) == 0)
{
lean_object* v_val_343_; lean_object* v_v_344_; lean_object* v___x_345_; 
v_val_343_ = lean_ctor_get(v___x_342_, 0);
lean_inc(v_val_343_);
lean_dec_ref_known(v___x_342_, 1);
v_v_344_ = lean_ctor_get(v_v_326_, 0);
lean_inc_ref(v_v_344_);
lean_dec_ref_known(v_v_326_, 1);
v___x_345_ = l_Lean_Language_Lean_setOption(v_a_334_, v_val_343_, v___x_341_, v_v_344_);
if (lean_obj_tag(v___x_345_) == 0)
{
lean_object* v_a_346_; 
v_a_346_ = lean_ctor_get(v___x_345_, 0);
lean_inc(v_a_346_);
lean_dec_ref_known(v___x_345_, 1);
v_init_322_ = v_a_346_;
v_x_323_ = v_r_328_;
goto _start;
}
else
{
lean_object* v_a_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_355_; 
lean_dec(v_r_328_);
v_a_348_ = lean_ctor_get(v___x_345_, 0);
v_isSharedCheck_355_ = !lean_is_exclusive(v___x_345_);
if (v_isSharedCheck_355_ == 0)
{
v___x_350_ = v___x_345_;
v_isShared_351_ = v_isSharedCheck_355_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_a_348_);
lean_dec(v___x_345_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_355_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_353_; 
if (v_isShared_351_ == 0)
{
v___x_353_ = v___x_350_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_a_348_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
}
}
else
{
lean_object* v___x_356_; 
lean_dec_ref_known(v___x_342_, 1);
v___x_356_ = l_Lean_Options_set___at___00Lean_Language_Lean_reparseOptions_spec__0(v_a_334_, v___x_341_, v_v_326_);
v_init_322_ = v___x_356_;
v_x_323_ = v_r_328_;
goto _start;
}
}
else
{
uint8_t v___x_358_; 
lean_dec(v___x_342_);
lean_dec(v_v_326_);
v___x_358_ = lean_name_eq(v___x_338_, v___x_339_);
lean_dec(v___x_338_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; uint8_t v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_371_; 
lean_dec(v_a_334_);
lean_dec(v_r_328_);
v___x_359_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__2));
v___x_360_ = 1;
lean_inc(v___x_341_);
v___x_361_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_341_, v___x_360_);
v___x_362_ = lean_string_append(v___x_359_, v___x_361_);
lean_dec_ref(v___x_361_);
v___x_363_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__3));
v___x_364_ = lean_string_append(v___x_362_, v___x_363_);
v___x_365_ = l_Lean_Name_append(v___x_339_, v___x_341_);
v___x_366_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_365_, v___x_360_);
v___x_367_ = lean_string_append(v___x_364_, v___x_366_);
lean_dec_ref(v___x_366_);
v___x_368_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___closed__4));
v___x_369_ = lean_string_append(v___x_367_, v___x_368_);
if (v_isShared_337_ == 0)
{
lean_ctor_set_tag(v___x_336_, 18);
lean_ctor_set(v___x_336_, 0, v___x_369_);
v___x_371_ = v___x_336_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_369_);
v___x_371_ = v_reuseFailAlloc_375_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
lean_object* v___x_373_; 
if (v_isShared_333_ == 0)
{
lean_ctor_set_tag(v___x_332_, 1);
lean_ctor_set(v___x_332_, 0, v___x_371_);
v___x_373_ = v___x_332_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_371_);
v___x_373_ = v_reuseFailAlloc_374_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
return v___x_373_;
}
}
}
else
{
lean_dec(v___x_341_);
lean_del_object(v___x_336_);
lean_del_object(v___x_332_);
v_init_322_ = v_a_334_;
v_x_323_ = v_r_328_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_r_328_);
lean_dec(v_v_326_);
lean_dec(v_k_325_);
return v___x_329_;
}
}
else
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_379_, 0, v_init_322_);
v___x_380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
return v___x_380_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1___boxed(lean_object* v_a_381_, lean_object* v_init_382_, lean_object* v_x_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(v_a_381_, v_init_382_, v_x_383_);
lean_dec(v_a_381_);
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_reparseOptions(lean_object* v_opts_386_){
_start:
{
lean_object* v_opts_x27_388_; lean_object* v___x_389_; 
v_opts_x27_388_ = l_Lean_Options_empty;
v___x_389_ = l_Lean_getOptionDecls();
if (lean_obj_tag(v___x_389_) == 0)
{
lean_object* v_a_390_; lean_object* v_map_391_; lean_object* v___x_392_; 
v_a_390_ = lean_ctor_get(v___x_389_, 0);
lean_inc(v_a_390_);
lean_dec_ref_known(v___x_389_, 1);
v_map_391_ = lean_ctor_get(v_opts_386_, 0);
lean_inc(v_map_391_);
lean_dec_ref(v_opts_386_);
v___x_392_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Language_Lean_reparseOptions_spec__1(v_a_390_, v_opts_x27_388_, v_map_391_);
lean_dec(v_a_390_);
if (lean_obj_tag(v___x_392_) == 0)
{
lean_object* v_a_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_401_; 
v_a_393_ = lean_ctor_get(v___x_392_, 0);
v_isSharedCheck_401_ = !lean_is_exclusive(v___x_392_);
if (v_isSharedCheck_401_ == 0)
{
v___x_395_ = v___x_392_;
v_isShared_396_ = v_isSharedCheck_401_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_a_393_);
lean_dec(v___x_392_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_401_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v_a_397_; lean_object* v___x_399_; 
v_a_397_ = lean_ctor_get(v_a_393_, 0);
lean_inc(v_a_397_);
lean_dec(v_a_393_);
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 0, v_a_397_);
v___x_399_ = v___x_395_;
goto v_reusejp_398_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v_a_397_);
v___x_399_ = v_reuseFailAlloc_400_;
goto v_reusejp_398_;
}
v_reusejp_398_:
{
return v___x_399_;
}
}
}
else
{
lean_object* v_a_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_409_; 
v_a_402_ = lean_ctor_get(v___x_392_, 0);
v_isSharedCheck_409_ = !lean_is_exclusive(v___x_392_);
if (v_isSharedCheck_409_ == 0)
{
v___x_404_ = v___x_392_;
v_isShared_405_ = v_isSharedCheck_409_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_a_402_);
lean_dec(v___x_392_);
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
else
{
lean_object* v_a_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_417_; 
lean_dec_ref(v_opts_386_);
v_a_410_ = lean_ctor_get(v___x_389_, 0);
v_isSharedCheck_417_ = !lean_is_exclusive(v___x_389_);
if (v_isSharedCheck_417_ == 0)
{
v___x_412_ = v___x_389_;
v_isShared_413_ = v_isSharedCheck_417_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_a_410_);
lean_dec(v___x_389_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_417_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v___x_415_; 
if (v_isShared_413_ == 0)
{
v___x_415_ = v___x_412_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v_a_410_);
v___x_415_ = v_reuseFailAlloc_416_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
return v___x_415_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_reparseOptions___boxed(lean_object* v_opts_418_, lean_object* v_a_419_){
_start:
{
lean_object* v_res_420_; 
v_res_420_ = l_Lean_Language_Lean_reparseOptions(v_opts_418_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(lean_object* v_stx_429_){
_start:
{
lean_object* v_stx_431_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; uint8_t v___x_437_; 
v___x_434_ = lean_unsigned_to_nat(0u);
v___x_435_ = l_Lean_Syntax_getArg(v_stx_429_, v___x_434_);
v___x_436_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f___closed__3));
v___x_437_ = l_Lean_Syntax_isOfKind(v___x_435_, v___x_436_);
if (v___x_437_ == 0)
{
v_stx_431_ = v_stx_429_;
goto v___jp_430_;
}
else
{
lean_object* v___x_438_; lean_object* v_stx_439_; 
v___x_438_ = lean_unsigned_to_nat(1u);
v_stx_439_ = l_Lean_Syntax_getArg(v_stx_429_, v___x_438_);
lean_dec(v_stx_429_);
v_stx_431_ = v_stx_439_;
goto v___jp_430_;
}
v___jp_430_:
{
uint8_t v___x_432_; lean_object* v___x_433_; 
v___x_432_ = 0;
v___x_433_ = l_Lean_Syntax_getPos_x3f(v_stx_431_, v___x_432_);
lean_dec(v_stx_431_);
return v___x_433_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(lean_object* v_name_440_, lean_object* v_decl_441_, lean_object* v_ref_442_){
_start:
{
lean_object* v_defValue_444_; lean_object* v_descr_445_; lean_object* v_deprecation_x3f_446_; lean_object* v___x_447_; uint8_t v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; 
v_defValue_444_ = lean_ctor_get(v_decl_441_, 0);
v_descr_445_ = lean_ctor_get(v_decl_441_, 1);
v_deprecation_x3f_446_ = lean_ctor_get(v_decl_441_, 2);
v___x_447_ = lean_alloc_ctor(1, 0, 1);
v___x_448_ = lean_unbox(v_defValue_444_);
lean_ctor_set_uint8(v___x_447_, 0, v___x_448_);
lean_inc(v_deprecation_x3f_446_);
lean_inc_ref(v_descr_445_);
lean_inc_n(v_name_440_, 2);
v___x_449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_449_, 0, v_name_440_);
lean_ctor_set(v___x_449_, 1, v_ref_442_);
lean_ctor_set(v___x_449_, 2, v___x_447_);
lean_ctor_set(v___x_449_, 3, v_descr_445_);
lean_ctor_set(v___x_449_, 4, v_deprecation_x3f_446_);
v___x_450_ = lean_register_option(v_name_440_, v___x_449_);
if (lean_obj_tag(v___x_450_) == 0)
{
lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_458_; 
v_isSharedCheck_458_ = !lean_is_exclusive(v___x_450_);
if (v_isSharedCheck_458_ == 0)
{
lean_object* v_unused_459_; 
v_unused_459_ = lean_ctor_get(v___x_450_, 0);
lean_dec(v_unused_459_);
v___x_452_ = v___x_450_;
v_isShared_453_ = v_isSharedCheck_458_;
goto v_resetjp_451_;
}
else
{
lean_dec(v___x_450_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_458_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_454_; lean_object* v___x_456_; 
lean_inc(v_defValue_444_);
v___x_454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_454_, 0, v_name_440_);
lean_ctor_set(v___x_454_, 1, v_defValue_444_);
if (v_isShared_453_ == 0)
{
lean_ctor_set(v___x_452_, 0, v___x_454_);
v___x_456_ = v___x_452_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v___x_454_);
v___x_456_ = v_reuseFailAlloc_457_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
return v___x_456_;
}
}
}
else
{
lean_object* v_a_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_467_; 
lean_dec(v_name_440_);
v_a_460_ = lean_ctor_get(v___x_450_, 0);
v_isSharedCheck_467_ = !lean_is_exclusive(v___x_450_);
if (v_isSharedCheck_467_ == 0)
{
v___x_462_ = v___x_450_;
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_a_460_);
lean_dec(v___x_450_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
if (v_isShared_463_ == 0)
{
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_a_460_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_468_, lean_object* v_decl_469_, lean_object* v_ref_470_, lean_object* v_a_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(v_name_468_, v_decl_469_, v_ref_470_);
lean_dec_ref(v_decl_469_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_490_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__2_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_));
v___x_491_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__4_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_));
v___x_492_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn___closed__5_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_));
v___x_493_ = l_Lean_Option_register___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4__spec__0(v___x_490_, v___x_491_, v___x_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4____boxed(lean_object* v_a_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_initFn_00___x40_Lean_Language_Lean_3734918084____hygCtx___hyg_4_();
return v_res_495_;
}
}
static lean_object* _init_l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3(void){
_start:
{
lean_object* v___x_501_; lean_object* v___x_502_; 
v___x_501_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__2));
v___x_502_ = l_Lean_Array_toPArray_x27___redArg(v___x_501_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0(lean_object* v_a_503_, lean_object* v_a_504_){
_start:
{
if (lean_obj_tag(v_a_503_) == 0)
{
lean_object* v___x_505_; 
v___x_505_ = l_List_reverse___redArg(v_a_504_);
return v___x_505_;
}
else
{
lean_object* v_head_506_; lean_object* v_tail_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_520_; 
v_head_506_ = lean_ctor_get(v_a_503_, 0);
v_tail_507_ = lean_ctor_get(v_a_503_, 1);
v_isSharedCheck_520_ = !lean_is_exclusive(v_a_503_);
if (v_isSharedCheck_520_ == 0)
{
v___x_509_ = v_a_503_;
v_isShared_510_ = v_isSharedCheck_520_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_tail_507_);
lean_inc(v_head_506_);
lean_dec(v_a_503_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_520_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_517_; 
v___x_511_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__1));
v___x_512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_512_, 0, v___x_511_);
lean_ctor_set(v___x_512_, 1, v_head_506_);
v___x_513_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
v___x_514_ = lean_obj_once(&l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3, &l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3_once, _init_l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0___closed__3);
v___x_515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_515_, 0, v___x_513_);
lean_ctor_set(v___x_515_, 1, v___x_514_);
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 1, v_a_504_);
lean_ctor_set(v___x_509_, 0, v___x_515_);
v___x_517_ = v___x_509_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v_a_504_);
v___x_517_ = v_reuseFailAlloc_519_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
v_a_503_ = v_tail_507_;
v_a_504_ = v___x_517_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0(void){
_start:
{
lean_object* v___x_521_; 
v___x_521_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_521_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1(void){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_522_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
return v___x_523_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2(void){
_start:
{
lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_524_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1);
v___x_525_ = lean_unsigned_to_nat(0u);
v___x_526_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_526_, 0, v___x_525_);
lean_ctor_set(v___x_526_, 1, v___x_525_);
lean_ctor_set(v___x_526_, 2, v___x_525_);
lean_ctor_set(v___x_526_, 3, v___x_525_);
lean_ctor_set(v___x_526_, 4, v___x_524_);
lean_ctor_set(v___x_526_, 5, v___x_524_);
lean_ctor_set(v___x_526_, 6, v___x_524_);
lean_ctor_set(v___x_526_, 7, v___x_524_);
lean_ctor_set(v___x_526_, 8, v___x_524_);
lean_ctor_set(v___x_526_, 9, v___x_524_);
lean_ctor_set(v___x_526_, 10, v___x_524_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(lean_object* v_env_536_, lean_object* v_fileMap_537_, lean_object* v_stx_538_){
_start:
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_539_ = lean_box(0);
v___x_540_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2);
v___x_541_ = l_Lean_Options_empty;
v___x_542_ = lean_box(0);
v___x_543_ = lean_box(0);
v___x_544_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__5));
v___x_545_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_545_, 0, v_env_536_);
lean_ctor_set(v___x_545_, 1, v___x_539_);
lean_ctor_set(v___x_545_, 2, v_fileMap_537_);
lean_ctor_set(v___x_545_, 3, v___x_540_);
lean_ctor_set(v___x_545_, 4, v___x_541_);
lean_ctor_set(v___x_545_, 5, v___x_542_);
lean_ctor_set(v___x_545_, 6, v___x_543_);
lean_ctor_set(v___x_545_, 7, v___x_544_);
v___x_546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_546_, 0, v___x_545_);
v___x_547_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__7));
lean_inc(v_stx_538_);
v___x_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
lean_ctor_set(v___x_548_, 1, v_stx_538_);
v___x_549_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_549_, 0, v___x_548_);
v___x_550_ = lean_unsigned_to_nat(2u);
v___x_551_ = l_Lean_Syntax_getArg(v_stx_538_, v___x_550_);
lean_dec(v_stx_538_);
v___x_552_ = l_Lean_Syntax_getArgs(v___x_551_);
lean_dec(v___x_551_);
v___x_553_ = lean_array_to_list(v___x_552_);
v___x_554_ = l_List_mapTR_loop___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree_spec__0(v___x_553_, v___x_543_);
v___x_555_ = l_Lean_List_toPArray_x27___redArg(v___x_554_);
v___x_556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_556_, 0, v___x_549_);
lean_ctor_set(v___x_556_, 1, v___x_555_);
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_546_);
lean_ctor_set(v___x_557_, 1, v___x_556_);
return v___x_557_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_558_ = lean_unsigned_to_nat(32u);
v___x_559_ = lean_mk_empty_array_with_capacity(v___x_558_);
v___x_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
return v___x_560_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_561_ = ((size_t)5ULL);
v___x_562_ = lean_unsigned_to_nat(0u);
v___x_563_ = lean_unsigned_to_nat(32u);
v___x_564_ = lean_mk_empty_array_with_capacity(v___x_563_);
v___x_565_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__0);
v___x_566_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_566_, 0, v___x_565_);
lean_ctor_set(v___x_566_, 1, v___x_564_);
lean_ctor_set(v___x_566_, 2, v___x_562_);
lean_ctor_set(v___x_566_, 3, v___x_562_);
lean_ctor_set_usize(v___x_566_, 4, v___x_561_);
return v___x_566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(lean_object* v___y_567_){
_start:
{
lean_object* v___x_569_; lean_object* v_infoState_570_; lean_object* v_trees_571_; lean_object* v___x_572_; lean_object* v_infoState_573_; lean_object* v_env_574_; lean_object* v_messages_575_; lean_object* v_scopes_576_; lean_object* v_usedQuotCtxts_577_; lean_object* v_nextMacroScope_578_; lean_object* v_maxRecDepth_579_; lean_object* v_ngen_580_; lean_object* v_auxDeclNGen_581_; lean_object* v_traceState_582_; lean_object* v_snapshotTasks_583_; lean_object* v_prevLinterStates_584_; lean_object* v_codeQualityEntryTasks_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_606_; 
v___x_569_ = lean_st_ref_get(v___y_567_);
v_infoState_570_ = lean_ctor_get(v___x_569_, 8);
lean_inc_ref(v_infoState_570_);
lean_dec(v___x_569_);
v_trees_571_ = lean_ctor_get(v_infoState_570_, 2);
lean_inc_ref(v_trees_571_);
lean_dec_ref(v_infoState_570_);
v___x_572_ = lean_st_ref_take(v___y_567_);
v_infoState_573_ = lean_ctor_get(v___x_572_, 8);
v_env_574_ = lean_ctor_get(v___x_572_, 0);
v_messages_575_ = lean_ctor_get(v___x_572_, 1);
v_scopes_576_ = lean_ctor_get(v___x_572_, 2);
v_usedQuotCtxts_577_ = lean_ctor_get(v___x_572_, 3);
v_nextMacroScope_578_ = lean_ctor_get(v___x_572_, 4);
v_maxRecDepth_579_ = lean_ctor_get(v___x_572_, 5);
v_ngen_580_ = lean_ctor_get(v___x_572_, 6);
v_auxDeclNGen_581_ = lean_ctor_get(v___x_572_, 7);
v_traceState_582_ = lean_ctor_get(v___x_572_, 9);
v_snapshotTasks_583_ = lean_ctor_get(v___x_572_, 10);
v_prevLinterStates_584_ = lean_ctor_get(v___x_572_, 11);
v_codeQualityEntryTasks_585_ = lean_ctor_get(v___x_572_, 12);
v_isSharedCheck_606_ = !lean_is_exclusive(v___x_572_);
if (v_isSharedCheck_606_ == 0)
{
v___x_587_ = v___x_572_;
v_isShared_588_ = v_isSharedCheck_606_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_codeQualityEntryTasks_585_);
lean_inc(v_prevLinterStates_584_);
lean_inc(v_snapshotTasks_583_);
lean_inc(v_traceState_582_);
lean_inc(v_infoState_573_);
lean_inc(v_auxDeclNGen_581_);
lean_inc(v_ngen_580_);
lean_inc(v_maxRecDepth_579_);
lean_inc(v_nextMacroScope_578_);
lean_inc(v_usedQuotCtxts_577_);
lean_inc(v_scopes_576_);
lean_inc(v_messages_575_);
lean_inc(v_env_574_);
lean_dec(v___x_572_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_606_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
uint8_t v_enabled_589_; lean_object* v_assignment_590_; lean_object* v_lazyAssignment_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_604_; 
v_enabled_589_ = lean_ctor_get_uint8(v_infoState_573_, sizeof(void*)*3);
v_assignment_590_ = lean_ctor_get(v_infoState_573_, 0);
v_lazyAssignment_591_ = lean_ctor_get(v_infoState_573_, 1);
v_isSharedCheck_604_ = !lean_is_exclusive(v_infoState_573_);
if (v_isSharedCheck_604_ == 0)
{
lean_object* v_unused_605_; 
v_unused_605_ = lean_ctor_get(v_infoState_573_, 2);
lean_dec(v_unused_605_);
v___x_593_ = v_infoState_573_;
v_isShared_594_ = v_isSharedCheck_604_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_lazyAssignment_591_);
lean_inc(v_assignment_590_);
lean_dec(v_infoState_573_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_604_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v___x_595_; lean_object* v___x_597_; 
v___x_595_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___closed__1);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 2, v___x_595_);
v___x_597_ = v___x_593_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_assignment_590_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_lazyAssignment_591_);
lean_ctor_set(v_reuseFailAlloc_603_, 2, v___x_595_);
lean_ctor_set_uint8(v_reuseFailAlloc_603_, sizeof(void*)*3, v_enabled_589_);
v___x_597_ = v_reuseFailAlloc_603_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
lean_object* v___x_599_; 
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 8, v___x_597_);
v___x_599_ = v___x_587_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_env_574_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_messages_575_);
lean_ctor_set(v_reuseFailAlloc_602_, 2, v_scopes_576_);
lean_ctor_set(v_reuseFailAlloc_602_, 3, v_usedQuotCtxts_577_);
lean_ctor_set(v_reuseFailAlloc_602_, 4, v_nextMacroScope_578_);
lean_ctor_set(v_reuseFailAlloc_602_, 5, v_maxRecDepth_579_);
lean_ctor_set(v_reuseFailAlloc_602_, 6, v_ngen_580_);
lean_ctor_set(v_reuseFailAlloc_602_, 7, v_auxDeclNGen_581_);
lean_ctor_set(v_reuseFailAlloc_602_, 8, v___x_597_);
lean_ctor_set(v_reuseFailAlloc_602_, 9, v_traceState_582_);
lean_ctor_set(v_reuseFailAlloc_602_, 10, v_snapshotTasks_583_);
lean_ctor_set(v_reuseFailAlloc_602_, 11, v_prevLinterStates_584_);
lean_ctor_set(v_reuseFailAlloc_602_, 12, v_codeQualityEntryTasks_585_);
v___x_599_ = v_reuseFailAlloc_602_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = lean_st_ref_put(v___y_567_, v___x_599_);
v___x_601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_601_, 0, v_trees_571_);
return v___x_601_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg___boxed(lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(v___y_607_);
lean_dec(v___y_607_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0(lean_object* v___y_610_, lean_object* v___y_611_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(v___y_611_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___boxed(lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0(v___y_614_, v___y_615_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
return v_res_617_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(lean_object* v_opts_618_, lean_object* v_opt_619_){
_start:
{
lean_object* v_name_620_; lean_object* v_defValue_621_; lean_object* v_map_622_; lean_object* v___x_623_; 
v_name_620_ = lean_ctor_get(v_opt_619_, 0);
v_defValue_621_ = lean_ctor_get(v_opt_619_, 1);
v_map_622_ = lean_ctor_get(v_opts_618_, 0);
v___x_623_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_622_, v_name_620_);
if (lean_obj_tag(v___x_623_) == 0)
{
uint8_t v___x_624_; 
v___x_624_ = lean_unbox(v_defValue_621_);
return v___x_624_;
}
else
{
lean_object* v_val_625_; 
v_val_625_ = lean_ctor_get(v___x_623_, 0);
lean_inc(v_val_625_);
lean_dec_ref_known(v___x_623_, 1);
if (lean_obj_tag(v_val_625_) == 1)
{
uint8_t v_v_626_; 
v_v_626_ = lean_ctor_get_uint8(v_val_625_, 0);
lean_dec_ref_known(v_val_625_, 0);
return v_v_626_;
}
else
{
uint8_t v___x_627_; 
lean_dec(v_val_625_);
v___x_627_ = lean_unbox(v_defValue_621_);
return v___x_627_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1___boxed(lean_object* v_opts_628_, lean_object* v_opt_629_){
_start:
{
uint8_t v_res_630_; lean_object* v_r_631_; 
v_res_630_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_628_, v_opt_629_);
lean_dec_ref(v_opt_629_);
lean_dec_ref(v_opts_628_);
v_r_631_ = lean_box(v_res_630_);
return v_r_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0(lean_object* v_val_634_, lean_object* v___y_635_){
_start:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_636_ = l_Lean_Language_Snapshot_transform(v_val_634_, v___y_635_);
v___x_637_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
v___x_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_638_, 0, v___x_636_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
return v___x_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___boxed(lean_object* v_val_639_, lean_object* v___y_640_){
_start:
{
lean_object* v_res_641_; 
v_res_641_ = l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0(v_val_639_, v___y_640_);
lean_dec_ref(v___y_640_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4(lean_object* v_inst_642_, lean_object* v_val_643_){
_start:
{
lean_object* v___f_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
lean_inc_ref(v_val_643_);
v___f_644_ = lean_alloc_closure((void*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___boxed), 2, 1);
lean_closure_set(v___f_644_, 0, v_val_643_);
v___x_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_645_, 0, v_inst_642_);
lean_ctor_set(v___x_645_, 1, v_val_643_);
v___x_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_646_, 0, v___x_645_);
lean_ctor_set(v___x_646_, 1, v___f_644_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0(lean_object* v_stx_647_, lean_object* v_revCmds_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_652_ = l_Lean_Elab_getResetInfoTrees___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__0___redArg(v___y_650_);
lean_dec_ref(v___x_652_);
lean_inc(v_stx_647_);
v___x_653_ = l_Lean_Elab_Command_elabCommandTopLevel(v_stx_647_, v___y_649_, v___y_650_);
if (lean_obj_tag(v___x_653_) == 0)
{
lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_665_; 
v_isSharedCheck_665_ = !lean_is_exclusive(v___x_653_);
if (v_isSharedCheck_665_ == 0)
{
lean_object* v_unused_666_; 
v_unused_666_ = lean_ctor_get(v___x_653_, 0);
lean_dec(v_unused_666_);
v___x_655_ = v___x_653_;
v_isShared_656_ = v_isSharedCheck_665_;
goto v_resetjp_654_;
}
else
{
lean_dec(v___x_653_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_665_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
uint8_t v___x_657_; 
v___x_657_ = l_Lean_Parser_isTerminalCommand(v_stx_647_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; lean_object* v___x_660_; 
lean_dec(v_revCmds_648_);
v___x_658_ = lean_box(0);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 0, v___x_658_);
v___x_660_ = v___x_655_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v___x_658_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
else
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
lean_del_object(v___x_655_);
v___x_662_ = l_List_reverse___redArg(v_revCmds_648_);
v___x_663_ = lean_array_mk(v___x_662_);
v___x_664_ = l_Lean_Elab_Command_runModuleLintersAsync(v___x_663_, v___y_649_, v___y_650_);
return v___x_664_;
}
}
}
else
{
lean_dec(v_revCmds_648_);
lean_dec(v_stx_647_);
return v___x_653_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0___boxed(lean_object* v_stx_667_, lean_object* v_revCmds_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0(v_stx_667_, v_revCmds_668_, v___y_669_, v___y_670_);
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
return v_res_672_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_673_ = lean_unsigned_to_nat(32u);
v___x_674_ = lean_mk_empty_array_with_capacity(v___x_673_);
v___x_675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_675_, 0, v___x_674_);
return v___x_675_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1(void){
_start:
{
size_t v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_676_ = ((size_t)5ULL);
v___x_677_ = lean_unsigned_to_nat(0u);
v___x_678_ = lean_unsigned_to_nat(32u);
v___x_679_ = lean_mk_empty_array_with_capacity(v___x_678_);
v___x_680_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__0);
v___x_681_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_681_, 0, v___x_680_);
lean_ctor_set(v___x_681_, 1, v___x_679_);
lean_ctor_set(v___x_681_, 2, v___x_677_);
lean_ctor_set(v___x_681_, 3, v___x_677_);
lean_ctor_set_usize(v___x_681_, 4, v___x_676_);
return v___x_681_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_682_ = lean_box(1);
v___x_683_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__1);
v___x_684_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__1);
v___x_685_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
lean_ctor_set(v___x_685_, 1, v___x_683_);
lean_ctor_set(v___x_685_, 2, v___x_682_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(lean_object* v_msgData_686_, lean_object* v___y_687_){
_start:
{
lean_object* v___x_689_; lean_object* v_env_690_; uint8_t v___x_691_; lean_object* v_env_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v_scopes_695_; lean_object* v___x_696_; lean_object* v_opts_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_689_ = lean_st_ref_get(v___y_687_);
v_env_690_ = lean_ctor_get(v___x_689_, 0);
lean_inc_ref(v_env_690_);
lean_dec(v___x_689_);
v___x_691_ = 0;
v_env_692_ = l_Lean_Environment_setRecordingDeps(v_env_690_, v___x_691_);
v___x_693_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_694_ = lean_st_ref_get(v___y_687_);
v_scopes_695_ = lean_ctor_get(v___x_694_, 2);
lean_inc(v_scopes_695_);
lean_dec(v___x_694_);
v___x_696_ = l_List_head_x21___redArg(v___x_693_, v_scopes_695_);
lean_dec(v_scopes_695_);
v_opts_697_ = lean_ctor_get(v___x_696_, 1);
lean_inc_ref(v_opts_697_);
lean_dec(v___x_696_);
v___x_698_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__2);
v___x_699_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___closed__2);
v___x_700_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_700_, 0, v_env_692_);
lean_ctor_set(v___x_700_, 1, v___x_698_);
lean_ctor_set(v___x_700_, 2, v___x_699_);
lean_ctor_set(v___x_700_, 3, v_opts_697_);
v___x_701_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
lean_ctor_set(v___x_701_, 1, v_msgData_686_);
v___x_702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_702_, 0, v___x_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg___boxed(lean_object* v_msgData_703_, lean_object* v___y_704_, lean_object* v___y_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(v_msgData_703_, v___y_704_);
lean_dec(v___y_704_);
return v_res_706_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0(uint8_t v_suppressElabErrors_707_, lean_object* v_x_708_){
_start:
{
if (lean_obj_tag(v_x_708_) == 1)
{
lean_object* v_pre_709_; 
v_pre_709_ = lean_ctor_get(v_x_708_, 0);
if (lean_obj_tag(v_pre_709_) == 0)
{
lean_object* v_str_710_; lean_object* v___x_711_; uint8_t v___x_712_; 
v_str_710_ = lean_ctor_get(v_x_708_, 1);
v___x_711_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__0));
v___x_712_ = lean_string_dec_eq(v_str_710_, v___x_711_);
if (v___x_712_ == 0)
{
return v___x_712_;
}
else
{
return v_suppressElabErrors_707_;
}
}
else
{
uint8_t v___x_713_; 
v___x_713_ = 0;
return v___x_713_;
}
}
else
{
uint8_t v___x_714_; 
v___x_714_ = 0;
return v___x_714_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0___boxed(lean_object* v_suppressElabErrors_715_, lean_object* v_x_716_){
_start:
{
uint8_t v_suppressElabErrors_boxed_717_; uint8_t v_res_718_; lean_object* v_r_719_; 
v_suppressElabErrors_boxed_717_ = lean_unbox(v_suppressElabErrors_715_);
v_res_718_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0(v_suppressElabErrors_boxed_717_, v_x_716_);
lean_dec(v_x_716_);
v_r_719_ = lean_box(v_res_718_);
return v_r_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(lean_object* v_ref_721_, lean_object* v_msgData_722_, uint8_t v_severity_723_, uint8_t v_isSilent_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; lean_object* v___y_733_; uint8_t v___y_734_; uint8_t v___y_735_; lean_object* v___y_736_; lean_object* v___y_794_; uint8_t v___y_795_; uint8_t v___y_796_; lean_object* v___y_797_; lean_object* v___y_820_; uint8_t v___y_821_; uint8_t v___y_822_; lean_object* v___y_823_; uint8_t v___y_827_; uint8_t v___y_828_; uint8_t v___x_843_; uint8_t v___y_845_; uint8_t v___x_855_; 
v___x_843_ = 2;
v___x_855_ = l_Lean_instBEqMessageSeverity_beq(v_severity_723_, v___x_843_);
if (v___x_855_ == 0)
{
v___y_845_ = v___x_855_;
goto v___jp_844_;
}
else
{
uint8_t v___x_856_; 
lean_inc_ref(v_msgData_722_);
v___x_856_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_722_);
if (v___x_856_ == 0)
{
v___y_845_ = v___x_856_;
goto v___jp_844_;
}
else
{
lean_object* v___x_857_; lean_object* v___x_858_; 
lean_dec_ref(v_msgData_722_);
v___x_857_ = lean_box(0);
v___x_858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_858_, 0, v___x_857_);
return v___x_858_;
}
}
v___jp_728_:
{
lean_object* v___x_737_; 
v___x_737_ = l_Lean_Elab_Command_getScope___redArg(v___y_736_);
if (lean_obj_tag(v___x_737_) == 0)
{
lean_object* v_a_738_; lean_object* v_currNamespace_739_; lean_object* v___x_740_; 
v_a_738_ = lean_ctor_get(v___x_737_, 0);
lean_inc(v_a_738_);
lean_dec_ref_known(v___x_737_, 1);
v_currNamespace_739_ = lean_ctor_get(v_a_738_, 2);
lean_inc(v_currNamespace_739_);
lean_dec(v_a_738_);
v___x_740_ = l_Lean_Elab_Command_getScope___redArg(v___y_736_);
if (lean_obj_tag(v___x_740_) == 0)
{
lean_object* v_a_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_776_; 
v_a_741_ = lean_ctor_get(v___x_740_, 0);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_776_ == 0)
{
v___x_743_ = v___x_740_;
v_isShared_744_ = v_isSharedCheck_776_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_a_741_);
lean_dec(v___x_740_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_776_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v_openDecls_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v_env_750_; lean_object* v_messages_751_; lean_object* v_scopes_752_; lean_object* v_usedQuotCtxts_753_; lean_object* v_nextMacroScope_754_; lean_object* v_maxRecDepth_755_; lean_object* v_ngen_756_; lean_object* v_auxDeclNGen_757_; lean_object* v_infoState_758_; lean_object* v_traceState_759_; lean_object* v_snapshotTasks_760_; lean_object* v_prevLinterStates_761_; lean_object* v_codeQualityEntryTasks_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_775_; 
v_openDecls_745_ = lean_ctor_get(v_a_741_, 3);
lean_inc(v_openDecls_745_);
lean_dec(v_a_741_);
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v_currNamespace_739_);
lean_ctor_set(v___x_746_, 1, v_openDecls_745_);
v___x_747_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_746_);
lean_ctor_set(v___x_747_, 1, v___y_729_);
lean_inc_ref(v___y_731_);
lean_inc_ref(v___y_730_);
v___x_748_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_748_, 0, v___y_730_);
lean_ctor_set(v___x_748_, 1, v___y_732_);
lean_ctor_set(v___x_748_, 2, v___y_733_);
lean_ctor_set(v___x_748_, 3, v___y_731_);
lean_ctor_set(v___x_748_, 4, v___x_747_);
lean_ctor_set_uint8(v___x_748_, sizeof(void*)*5, v___y_735_);
lean_ctor_set_uint8(v___x_748_, sizeof(void*)*5 + 1, v___y_734_);
lean_ctor_set_uint8(v___x_748_, sizeof(void*)*5 + 2, v_isSilent_724_);
v___x_749_ = lean_st_ref_take(v___y_736_);
v_env_750_ = lean_ctor_get(v___x_749_, 0);
v_messages_751_ = lean_ctor_get(v___x_749_, 1);
v_scopes_752_ = lean_ctor_get(v___x_749_, 2);
v_usedQuotCtxts_753_ = lean_ctor_get(v___x_749_, 3);
v_nextMacroScope_754_ = lean_ctor_get(v___x_749_, 4);
v_maxRecDepth_755_ = lean_ctor_get(v___x_749_, 5);
v_ngen_756_ = lean_ctor_get(v___x_749_, 6);
v_auxDeclNGen_757_ = lean_ctor_get(v___x_749_, 7);
v_infoState_758_ = lean_ctor_get(v___x_749_, 8);
v_traceState_759_ = lean_ctor_get(v___x_749_, 9);
v_snapshotTasks_760_ = lean_ctor_get(v___x_749_, 10);
v_prevLinterStates_761_ = lean_ctor_get(v___x_749_, 11);
v_codeQualityEntryTasks_762_ = lean_ctor_get(v___x_749_, 12);
v_isSharedCheck_775_ = !lean_is_exclusive(v___x_749_);
if (v_isSharedCheck_775_ == 0)
{
v___x_764_ = v___x_749_;
v_isShared_765_ = v_isSharedCheck_775_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_codeQualityEntryTasks_762_);
lean_inc(v_prevLinterStates_761_);
lean_inc(v_snapshotTasks_760_);
lean_inc(v_traceState_759_);
lean_inc(v_infoState_758_);
lean_inc(v_auxDeclNGen_757_);
lean_inc(v_ngen_756_);
lean_inc(v_maxRecDepth_755_);
lean_inc(v_nextMacroScope_754_);
lean_inc(v_usedQuotCtxts_753_);
lean_inc(v_scopes_752_);
lean_inc(v_messages_751_);
lean_inc(v_env_750_);
lean_dec(v___x_749_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_775_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_769_; 
v___x_766_ = lean_box(0);
v___x_767_ = l_Lean_MessageLog_add(v___x_748_, v_messages_751_);
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 1, v___x_767_);
v___x_769_ = v___x_764_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v_env_750_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v___x_767_);
lean_ctor_set(v_reuseFailAlloc_774_, 2, v_scopes_752_);
lean_ctor_set(v_reuseFailAlloc_774_, 3, v_usedQuotCtxts_753_);
lean_ctor_set(v_reuseFailAlloc_774_, 4, v_nextMacroScope_754_);
lean_ctor_set(v_reuseFailAlloc_774_, 5, v_maxRecDepth_755_);
lean_ctor_set(v_reuseFailAlloc_774_, 6, v_ngen_756_);
lean_ctor_set(v_reuseFailAlloc_774_, 7, v_auxDeclNGen_757_);
lean_ctor_set(v_reuseFailAlloc_774_, 8, v_infoState_758_);
lean_ctor_set(v_reuseFailAlloc_774_, 9, v_traceState_759_);
lean_ctor_set(v_reuseFailAlloc_774_, 10, v_snapshotTasks_760_);
lean_ctor_set(v_reuseFailAlloc_774_, 11, v_prevLinterStates_761_);
lean_ctor_set(v_reuseFailAlloc_774_, 12, v_codeQualityEntryTasks_762_);
v___x_769_ = v_reuseFailAlloc_774_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
lean_object* v___x_770_; lean_object* v___x_772_; 
v___x_770_ = lean_st_ref_put(v___y_736_, v___x_769_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 0, v___x_766_);
v___x_772_ = v___x_743_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_766_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
}
}
}
else
{
lean_object* v_a_777_; lean_object* v___x_779_; uint8_t v_isShared_780_; uint8_t v_isSharedCheck_784_; 
lean_dec(v_currNamespace_739_);
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
lean_dec_ref(v___y_729_);
v_a_777_ = lean_ctor_get(v___x_740_, 0);
v_isSharedCheck_784_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_784_ == 0)
{
v___x_779_ = v___x_740_;
v_isShared_780_ = v_isSharedCheck_784_;
goto v_resetjp_778_;
}
else
{
lean_inc(v_a_777_);
lean_dec(v___x_740_);
v___x_779_ = lean_box(0);
v_isShared_780_ = v_isSharedCheck_784_;
goto v_resetjp_778_;
}
v_resetjp_778_:
{
lean_object* v___x_782_; 
if (v_isShared_780_ == 0)
{
v___x_782_ = v___x_779_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v_a_777_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
}
else
{
lean_object* v_a_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_792_; 
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
lean_dec_ref(v___y_729_);
v_a_785_ = lean_ctor_get(v___x_737_, 0);
v_isSharedCheck_792_ = !lean_is_exclusive(v___x_737_);
if (v_isSharedCheck_792_ == 0)
{
v___x_787_ = v___x_737_;
v_isShared_788_ = v_isSharedCheck_792_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_a_785_);
lean_dec(v___x_737_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_792_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v___x_790_; 
if (v_isShared_788_ == 0)
{
v___x_790_ = v___x_787_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v_a_785_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
}
v___jp_793_:
{
lean_object* v_fileName_798_; lean_object* v_fileMap_799_; uint8_t v_suppressElabErrors_800_; lean_object* v___x_801_; lean_object* v___f_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v_a_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_818_; 
v_fileName_798_ = lean_ctor_get(v___y_725_, 0);
v_fileMap_799_ = lean_ctor_get(v___y_725_, 1);
v_suppressElabErrors_800_ = lean_ctor_get_uint8(v___y_725_, sizeof(void*)*10);
v___x_801_ = lean_box(v_suppressElabErrors_800_);
v___f_802_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___lam__0___boxed), 2, 1);
lean_closure_set(v___f_802_, 0, v___x_801_);
v___x_803_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_722_);
v___x_804_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(v___x_803_, v___y_726_);
v_a_805_ = lean_ctor_get(v___x_804_, 0);
v_isSharedCheck_818_ = !lean_is_exclusive(v___x_804_);
if (v_isSharedCheck_818_ == 0)
{
v___x_807_ = v___x_804_;
v_isShared_808_ = v_isSharedCheck_818_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_a_805_);
lean_dec(v___x_804_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_818_;
goto v_resetjp_806_;
}
v_resetjp_806_:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
lean_inc_ref_n(v_fileMap_799_, 2);
v___x_809_ = l_Lean_FileMap_toPosition(v_fileMap_799_, v___y_794_);
lean_dec(v___y_794_);
v___x_810_ = l_Lean_FileMap_toPosition(v_fileMap_799_, v___y_797_);
lean_dec(v___y_797_);
v___x_811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_811_, 0, v___x_810_);
v___x_812_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
if (v_suppressElabErrors_800_ == 0)
{
lean_del_object(v___x_807_);
lean_dec_ref(v___f_802_);
v___y_729_ = v_a_805_;
v___y_730_ = v_fileName_798_;
v___y_731_ = v___x_812_;
v___y_732_ = v___x_809_;
v___y_733_ = v___x_811_;
v___y_734_ = v___y_795_;
v___y_735_ = v___y_796_;
v___y_736_ = v___y_726_;
goto v___jp_728_;
}
else
{
uint8_t v___x_813_; 
lean_inc(v_a_805_);
v___x_813_ = l_Lean_MessageData_hasTag(v___f_802_, v_a_805_);
if (v___x_813_ == 0)
{
lean_object* v___x_814_; lean_object* v___x_816_; 
lean_dec_ref_known(v___x_811_, 1);
lean_dec_ref(v___x_809_);
lean_dec(v_a_805_);
v___x_814_ = lean_box(0);
if (v_isShared_808_ == 0)
{
lean_ctor_set(v___x_807_, 0, v___x_814_);
v___x_816_ = v___x_807_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_814_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
else
{
lean_del_object(v___x_807_);
v___y_729_ = v_a_805_;
v___y_730_ = v_fileName_798_;
v___y_731_ = v___x_812_;
v___y_732_ = v___x_809_;
v___y_733_ = v___x_811_;
v___y_734_ = v___y_795_;
v___y_735_ = v___y_796_;
v___y_736_ = v___y_726_;
goto v___jp_728_;
}
}
}
}
v___jp_819_:
{
lean_object* v___x_824_; 
v___x_824_ = l_Lean_Syntax_getTailPos_x3f(v___y_820_, v___y_822_);
lean_dec(v___y_820_);
if (lean_obj_tag(v___x_824_) == 0)
{
lean_inc(v___y_823_);
v___y_794_ = v___y_823_;
v___y_795_ = v___y_821_;
v___y_796_ = v___y_822_;
v___y_797_ = v___y_823_;
goto v___jp_793_;
}
else
{
lean_object* v_val_825_; 
v_val_825_ = lean_ctor_get(v___x_824_, 0);
lean_inc(v_val_825_);
lean_dec_ref_known(v___x_824_, 1);
v___y_794_ = v___y_823_;
v___y_795_ = v___y_821_;
v___y_796_ = v___y_822_;
v___y_797_ = v_val_825_;
goto v___jp_793_;
}
}
v___jp_826_:
{
lean_object* v___x_829_; 
v___x_829_ = l_Lean_Elab_Command_getRef___redArg(v___y_725_);
if (lean_obj_tag(v___x_829_) == 0)
{
lean_object* v_a_830_; lean_object* v_ref_831_; lean_object* v___x_832_; 
v_a_830_ = lean_ctor_get(v___x_829_, 0);
lean_inc(v_a_830_);
lean_dec_ref_known(v___x_829_, 1);
v_ref_831_ = l_Lean_replaceRef(v_ref_721_, v_a_830_);
lean_dec(v_a_830_);
v___x_832_ = l_Lean_Syntax_getPos_x3f(v_ref_831_, v___y_827_);
if (lean_obj_tag(v___x_832_) == 0)
{
lean_object* v___x_833_; 
v___x_833_ = lean_unsigned_to_nat(0u);
v___y_820_ = v_ref_831_;
v___y_821_ = v___y_828_;
v___y_822_ = v___y_827_;
v___y_823_ = v___x_833_;
goto v___jp_819_;
}
else
{
lean_object* v_val_834_; 
v_val_834_ = lean_ctor_get(v___x_832_, 0);
lean_inc(v_val_834_);
lean_dec_ref_known(v___x_832_, 1);
v___y_820_ = v_ref_831_;
v___y_821_ = v___y_828_;
v___y_822_ = v___y_827_;
v___y_823_ = v_val_834_;
goto v___jp_819_;
}
}
else
{
lean_object* v_a_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_842_; 
lean_dec_ref(v_msgData_722_);
v_a_835_ = lean_ctor_get(v___x_829_, 0);
v_isSharedCheck_842_ = !lean_is_exclusive(v___x_829_);
if (v_isSharedCheck_842_ == 0)
{
v___x_837_ = v___x_829_;
v_isShared_838_ = v_isSharedCheck_842_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_a_835_);
lean_dec(v___x_829_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_842_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___x_840_; 
if (v_isShared_838_ == 0)
{
v___x_840_ = v___x_837_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v_a_835_);
v___x_840_ = v_reuseFailAlloc_841_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
return v___x_840_;
}
}
}
}
v___jp_844_:
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v_scopes_848_; lean_object* v___x_849_; lean_object* v_opts_850_; uint8_t v___x_851_; uint8_t v___x_852_; 
v___x_846_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_847_ = lean_st_ref_get(v___y_726_);
v_scopes_848_ = lean_ctor_get(v___x_847_, 2);
lean_inc(v_scopes_848_);
lean_dec(v___x_847_);
v___x_849_ = l_List_head_x21___redArg(v___x_846_, v_scopes_848_);
lean_dec(v_scopes_848_);
v_opts_850_ = lean_ctor_get(v___x_849_, 1);
lean_inc_ref(v_opts_850_);
lean_dec(v___x_849_);
v___x_851_ = 1;
v___x_852_ = l_Lean_instBEqMessageSeverity_beq(v_severity_723_, v___x_851_);
if (v___x_852_ == 0)
{
lean_dec_ref(v_opts_850_);
v___y_827_ = v___y_845_;
v___y_828_ = v_severity_723_;
goto v___jp_826_;
}
else
{
lean_object* v___x_853_; uint8_t v___x_854_; 
v___x_853_ = l_Lean_warningAsError;
v___x_854_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_850_, v___x_853_);
lean_dec_ref(v_opts_850_);
if (v___x_854_ == 0)
{
v___y_827_ = v___y_845_;
v___y_828_ = v_severity_723_;
goto v___jp_826_;
}
else
{
v___y_827_ = v___y_845_;
v___y_828_ = v___x_843_;
goto v___jp_826_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___boxed(lean_object* v_ref_859_, lean_object* v_msgData_860_, lean_object* v_severity_861_, lean_object* v_isSilent_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
uint8_t v_severity_boxed_866_; uint8_t v_isSilent_boxed_867_; lean_object* v_res_868_; 
v_severity_boxed_866_ = lean_unbox(v_severity_861_);
v_isSilent_boxed_867_ = lean_unbox(v_isSilent_862_);
v_res_868_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(v_ref_859_, v_msgData_860_, v_severity_boxed_866_, v_isSilent_boxed_867_, v___y_863_, v___y_864_);
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
lean_dec(v_ref_859_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(lean_object* v_msgData_869_, uint8_t v_severity_870_, uint8_t v_isSilent_871_, lean_object* v___y_872_, lean_object* v___y_873_){
_start:
{
lean_object* v___x_875_; 
v___x_875_ = l_Lean_Elab_Command_getRef___redArg(v___y_872_);
if (lean_obj_tag(v___x_875_) == 0)
{
lean_object* v_a_876_; lean_object* v___x_877_; 
v_a_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_a_876_);
lean_dec_ref_known(v___x_875_, 1);
v___x_877_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(v_a_876_, v_msgData_869_, v_severity_870_, v_isSilent_871_, v___y_872_, v___y_873_);
lean_dec(v_a_876_);
return v___x_877_;
}
else
{
lean_object* v_a_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_885_; 
lean_dec_ref(v_msgData_869_);
v_a_878_ = lean_ctor_get(v___x_875_, 0);
v_isSharedCheck_885_ = !lean_is_exclusive(v___x_875_);
if (v_isSharedCheck_885_ == 0)
{
v___x_880_ = v___x_875_;
v_isShared_881_ = v_isSharedCheck_885_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_a_878_);
lean_dec(v___x_875_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_885_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v___x_883_; 
if (v_isShared_881_ == 0)
{
v___x_883_ = v___x_880_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v_a_878_);
v___x_883_ = v_reuseFailAlloc_884_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
return v___x_883_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12___boxed(lean_object* v_msgData_886_, lean_object* v_severity_887_, lean_object* v_isSilent_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_){
_start:
{
uint8_t v_severity_boxed_892_; uint8_t v_isSilent_boxed_893_; lean_object* v_res_894_; 
v_severity_boxed_892_ = lean_unbox(v_severity_887_);
v_isSilent_boxed_893_ = lean_unbox(v_isSilent_888_);
v_res_894_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(v_msgData_886_, v_severity_boxed_892_, v_isSilent_boxed_893_, v___y_889_, v___y_890_);
lean_dec(v___y_890_);
lean_dec_ref(v___y_889_);
return v_res_894_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(lean_object* v_msgData_895_, lean_object* v___y_896_, lean_object* v___y_897_){
_start:
{
uint8_t v___x_899_; uint8_t v___x_900_; lean_object* v___x_901_; 
v___x_899_ = 2;
v___x_900_ = 0;
v___x_901_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5_spec__12(v_msgData_895_, v___x_899_, v___x_900_, v___y_896_, v___y_897_);
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5___boxed(lean_object* v_msgData_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
lean_object* v_res_906_; 
v_res_906_ = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(v_msgData_902_, v___y_903_, v___y_904_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
return v_res_906_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(lean_object* v_ref_907_, lean_object* v_msgData_908_, lean_object* v___y_909_, lean_object* v___y_910_){
_start:
{
uint8_t v___x_912_; uint8_t v___x_913_; lean_object* v___x_914_; 
v___x_912_ = 2;
v___x_913_ = 0;
v___x_914_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10(v_ref_907_, v_msgData_908_, v___x_912_, v___x_913_, v___y_909_, v___y_910_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4___boxed(lean_object* v_ref_915_, lean_object* v_msgData_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(v_ref_915_, v_msgData_916_, v___y_917_, v___y_918_);
lean_dec(v___y_918_);
lean_dec_ref(v___y_917_);
lean_dec(v_ref_915_);
return v_res_920_;
}
}
static lean_object* _init_l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1(void){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_922_ = ((lean_object*)(l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__0));
v___x_923_ = l_Lean_stringToMessageData(v___x_922_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(lean_object* v_ex_924_, lean_object* v___y_925_, lean_object* v___y_926_){
_start:
{
if (lean_obj_tag(v_ex_924_) == 0)
{
lean_object* v_ref_931_; lean_object* v_msg_932_; lean_object* v___x_933_; 
v_ref_931_ = lean_ctor_get(v_ex_924_, 0);
lean_inc(v_ref_931_);
v_msg_932_ = lean_ctor_get(v_ex_924_, 1);
lean_inc_ref(v_msg_932_);
lean_dec_ref_known(v_ex_924_, 2);
v___x_933_ = l_Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4(v_ref_931_, v_msg_932_, v___y_925_, v___y_926_);
lean_dec(v_ref_931_);
return v___x_933_;
}
else
{
lean_object* v_id_934_; uint8_t v___x_935_; 
v_id_934_ = lean_ctor_get(v_ex_924_, 0);
lean_inc(v_id_934_);
v___x_935_ = l_Lean_Elab_isAbortExceptionId(v_id_934_);
if (v___x_935_ == 0)
{
uint8_t v___x_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_961_; 
v___x_936_ = l_Lean_Exception_isInterrupt(v_ex_924_);
v_isSharedCheck_961_ = !lean_is_exclusive(v_ex_924_);
if (v_isSharedCheck_961_ == 0)
{
lean_object* v_unused_962_; lean_object* v_unused_963_; 
v_unused_962_ = lean_ctor_get(v_ex_924_, 1);
lean_dec(v_unused_962_);
v_unused_963_ = lean_ctor_get(v_ex_924_, 0);
lean_dec(v_unused_963_);
v___x_938_ = v_ex_924_;
v_isShared_939_ = v_isSharedCheck_961_;
goto v_resetjp_937_;
}
else
{
lean_dec(v_ex_924_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_961_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
if (v___x_936_ == 0)
{
lean_object* v___x_940_; 
v___x_940_ = l_Lean_InternalExceptionId_getName(v_id_934_);
lean_dec(v_id_934_);
if (lean_obj_tag(v___x_940_) == 0)
{
lean_object* v_a_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
lean_del_object(v___x_938_);
v_a_941_ = lean_ctor_get(v___x_940_, 0);
lean_inc(v_a_941_);
lean_dec_ref_known(v___x_940_, 1);
v___x_942_ = lean_obj_once(&l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1, &l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1_once, _init_l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___closed__1);
v___x_943_ = l_Lean_MessageData_ofName(v_a_941_);
v___x_944_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_944_, 0, v___x_942_);
lean_ctor_set(v___x_944_, 1, v___x_943_);
v___x_945_ = l_Lean_logError___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__5(v___x_944_, v___y_925_, v___y_926_);
return v___x_945_;
}
else
{
lean_object* v_a_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_960_; 
v_a_946_ = lean_ctor_get(v___x_940_, 0);
v_isSharedCheck_960_ = !lean_is_exclusive(v___x_940_);
if (v_isSharedCheck_960_ == 0)
{
v___x_948_ = v___x_940_;
v_isShared_949_ = v_isSharedCheck_960_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_a_946_);
lean_dec(v___x_940_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_960_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v_ref_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_955_; 
v_ref_950_ = lean_ctor_get(v___y_925_, 7);
v___x_951_ = lean_io_error_to_string(v_a_946_);
v___x_952_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_952_, 0, v___x_951_);
v___x_953_ = l_Lean_MessageData_ofFormat(v___x_952_);
lean_inc(v_ref_950_);
if (v_isShared_939_ == 0)
{
lean_ctor_set_tag(v___x_938_, 0);
lean_ctor_set(v___x_938_, 1, v___x_953_);
lean_ctor_set(v___x_938_, 0, v_ref_950_);
v___x_955_ = v___x_938_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v_ref_950_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v___x_953_);
v___x_955_ = v_reuseFailAlloc_959_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
lean_object* v___x_957_; 
if (v_isShared_949_ == 0)
{
lean_ctor_set(v___x_948_, 0, v___x_955_);
v___x_957_ = v___x_948_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v___x_955_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
}
}
else
{
lean_del_object(v___x_938_);
lean_dec(v_id_934_);
goto v___jp_928_;
}
}
}
else
{
lean_dec_ref_known(v_ex_924_, 2);
lean_dec(v_id_934_);
goto v___jp_928_;
}
}
v___jp_928_:
{
lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_929_ = lean_box(0);
v___x_930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_930_, 0, v___x_929_);
return v___x_930_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2___boxed(lean_object* v_ex_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(v_ex_964_, v___y_965_, v___y_966_);
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(lean_object* v_x_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v___x_973_; 
lean_inc(v___y_971_);
lean_inc_ref(v___y_970_);
v___x_973_ = lean_apply_3(v_x_969_, v___y_970_, v___y_971_, lean_box(0));
if (lean_obj_tag(v___x_973_) == 0)
{
return v___x_973_;
}
else
{
lean_object* v_a_974_; uint8_t v___x_975_; 
v_a_974_ = lean_ctor_get(v___x_973_, 0);
lean_inc(v_a_974_);
v___x_975_ = l_Lean_Exception_isInterrupt(v_a_974_);
if (v___x_975_ == 0)
{
lean_object* v___x_976_; 
lean_dec_ref_known(v___x_973_, 1);
v___x_976_ = l_Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2(v_a_974_, v___y_970_, v___y_971_);
return v___x_976_;
}
else
{
lean_dec(v_a_974_);
return v___x_973_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2___boxed(lean_object* v_x_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(v_x_977_, v___y_978_, v___y_979_);
lean_dec(v___y_979_);
lean_dec_ref(v___y_978_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1(lean_object* v___f_982_, lean_object* v___x_983_, lean_object* v_val_984_, lean_object* v___y_985_){
_start:
{
lean_object* v_a_988_; lean_object* v___x_990_; 
v___x_990_ = l_Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2(v___f_982_, v___x_983_, v_val_984_);
if (lean_obj_tag(v___x_990_) == 0)
{
lean_object* v_a_991_; 
v_a_991_ = lean_ctor_get(v___x_990_, 0);
lean_inc(v_a_991_);
lean_dec_ref_known(v___x_990_, 1);
v_a_988_ = v_a_991_;
goto v___jp_987_;
}
else
{
lean_object* v___x_992_; 
lean_dec_ref_known(v___x_990_, 1);
v___x_992_ = lean_box(0);
v_a_988_ = v___x_992_;
goto v___jp_987_;
}
v___jp_987_:
{
lean_object* v___x_989_; 
v___x_989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_989_, 0, v_a_988_);
return v___x_989_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1___boxed(lean_object* v___f_993_, lean_object* v___x_994_, lean_object* v_val_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1(v___f_993_, v___x_994_, v_val_995_, v___y_996_);
lean_dec_ref(v___y_996_);
lean_dec(v_val_995_);
lean_dec_ref(v___x_994_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(lean_object* v_h_999_, lean_object* v_x_1000_, lean_object* v___y_1001_){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1003_ = lean_get_set_stderr(v_h_999_);
lean_inc_ref(v___y_1001_);
v___x_1004_ = lean_apply_2(v_x_1000_, v___y_1001_, lean_box(0));
v___x_1005_ = lean_get_set_stderr(v___x_1003_);
lean_dec_ref(v___x_1005_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg___boxed(lean_object* v_h_1006_, lean_object* v_x_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(v_h_1006_, v_x_1007_, v___y_1008_);
lean_dec_ref(v___y_1008_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7(lean_object* v_00_u03b1_1011_, lean_object* v_h_1012_, lean_object* v_x_1013_, lean_object* v___y_1014_){
_start:
{
lean_object* v___x_1016_; 
v___x_1016_ = l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___redArg(v_h_1012_, v_x_1013_, v___y_1014_);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___boxed(lean_object* v_00_u03b1_1017_, lean_object* v_h_1018_, lean_object* v_x_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v_res_1022_; 
v_res_1022_ = l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7(v_00_u03b1_1017_, v_h_1018_, v_x_1019_, v___y_1020_);
lean_dec_ref(v___y_1020_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(lean_object* v_h_1023_, lean_object* v_x_1024_, lean_object* v___y_1025_){
_start:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1027_ = lean_get_set_stdin(v_h_1023_);
lean_inc_ref(v___y_1025_);
v___x_1028_ = lean_apply_2(v_x_1024_, v___y_1025_, lean_box(0));
v___x_1029_ = lean_get_set_stdin(v___x_1027_);
lean_dec_ref(v___x_1029_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg___boxed(lean_object* v_h_1030_, lean_object* v_x_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
lean_object* v_res_1034_; 
v_res_1034_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(v_h_1030_, v_x_1031_, v___y_1032_);
lean_dec_ref(v___y_1032_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__6(lean_object* v_msg_1035_){
_start:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1036_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1037_ = lean_panic_fn_borrowed(v___x_1036_, v_msg_1035_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(lean_object* v_h_1038_, lean_object* v_x_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1042_ = lean_get_set_stdout(v_h_1038_);
lean_inc_ref(v___y_1040_);
v___x_1043_ = lean_apply_2(v_x_1039_, v___y_1040_, lean_box(0));
v___x_1044_ = lean_get_set_stdout(v___x_1042_);
lean_dec_ref(v___x_1044_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg___boxed(lean_object* v_h_1045_, lean_object* v_x_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(v_h_1045_, v_x_1046_, v___y_1047_);
lean_dec_ref(v___y_1047_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4(lean_object* v_00_u03b1_1050_, lean_object* v_h_1051_, lean_object* v_x_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v___x_1055_; 
v___x_1055_ = l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___redArg(v_h_1051_, v_x_1052_, v___y_1053_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___boxed(lean_object* v_00_u03b1_1056_, lean_object* v_h_1057_, lean_object* v_x_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v_res_1061_; 
v_res_1061_ = l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4(v_00_u03b1_1056_, v_h_1057_, v_x_1058_, v___y_1059_);
lean_dec_ref(v___y_1059_);
return v_res_1061_;
}
}
static lean_object* _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1062_ = lean_unsigned_to_nat(0u);
v___x_1063_ = l_ByteArray_empty;
v___x_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
lean_ctor_set(v___x_1064_, 1, v___x_1062_);
return v___x_1064_;
}
}
static lean_object* _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; 
v___x_1068_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__3));
v___x_1069_ = lean_unsigned_to_nat(46u);
v___x_1070_ = lean_unsigned_to_nat(193u);
v___x_1071_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__2));
v___x_1072_ = ((lean_object*)(l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__1));
v___x_1073_ = l_mkPanicMessageWithDecl(v___x_1072_, v___x_1071_, v___x_1070_, v___x_1069_, v___x_1068_);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(lean_object* v_x_1074_, uint8_t v_isolateStderr_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v___y_1079_; lean_object* v___y_1080_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___y_1088_; 
v___x_1082_ = lean_obj_once(&l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0, &l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0_once, _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__0);
v___x_1083_ = lean_st_mk_ref(v___x_1082_);
v___x_1084_ = lean_st_mk_ref(v___x_1082_);
v___x_1085_ = l_IO_FS_Stream_ofBuffer(v___x_1083_);
lean_inc(v___x_1084_);
v___x_1086_ = l_IO_FS_Stream_ofBuffer(v___x_1084_);
if (v_isolateStderr_1075_ == 0)
{
v___y_1088_ = v_x_1074_;
goto v___jp_1087_;
}
else
{
lean_object* v___x_1097_; 
lean_inc_ref(v___x_1086_);
v___x_1097_ = lean_alloc_closure((void*)(l_IO_withStderr___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__7___boxed), 5, 3);
lean_closure_set(v___x_1097_, 0, lean_box(0));
lean_closure_set(v___x_1097_, 1, v___x_1086_);
lean_closure_set(v___x_1097_, 2, v_x_1074_);
v___y_1088_ = v___x_1097_;
goto v___jp_1087_;
}
v___jp_1078_:
{
lean_object* v___x_1081_; 
v___x_1081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1081_, 0, v___y_1080_);
lean_ctor_set(v___x_1081_, 1, v___y_1079_);
return v___x_1081_;
}
v___jp_1087_:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v_data_1092_; uint8_t v___x_1093_; 
v___x_1089_ = lean_alloc_closure((void*)(l_IO_withStdout___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__4___boxed), 5, 3);
lean_closure_set(v___x_1089_, 0, lean_box(0));
lean_closure_set(v___x_1089_, 1, v___x_1086_);
lean_closure_set(v___x_1089_, 2, v___y_1088_);
v___x_1090_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(v___x_1085_, v___x_1089_, v___y_1076_);
v___x_1091_ = lean_st_ref_get(v___x_1084_);
lean_dec(v___x_1084_);
v_data_1092_ = lean_ctor_get(v___x_1091_, 0);
lean_inc_ref(v_data_1092_);
lean_dec(v___x_1091_);
v___x_1093_ = lean_string_validate_utf8(v_data_1092_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
lean_dec_ref(v_data_1092_);
v___x_1094_ = lean_obj_once(&l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4, &l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4_once, _init_l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___closed__4);
v___x_1095_ = l_panic___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__6(v___x_1094_);
v___y_1079_ = v___x_1090_;
v___y_1080_ = v___x_1095_;
goto v___jp_1078_;
}
else
{
lean_object* v___x_1096_; 
v___x_1096_ = lean_string_from_utf8_unchecked(v_data_1092_);
v___y_1079_ = v___x_1090_;
v___y_1080_ = v___x_1096_;
goto v___jp_1078_;
}
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg___boxed(lean_object* v_x_1098_, lean_object* v_isolateStderr_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
uint8_t v_isolateStderr_boxed_1102_; lean_object* v_res_1103_; 
v_isolateStderr_boxed_1102_ = lean_unbox(v_isolateStderr_1099_);
v_res_1103_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(v_x_1098_, v_isolateStderr_boxed_1102_, v___y_1100_);
lean_dec_ref(v___y_1100_);
return v_res_1103_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4(void){
_start:
{
uint8_t v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1112_ = 1;
v___x_1113_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__3));
v___x_1114_ = l_Lean_Name_toString(v___x_1113_, v___x_1112_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(lean_object* v_stx_1115_, lean_object* v_revCmds_1116_, lean_object* v_cmdState_1117_, lean_object* v_beginPos_1118_, lean_object* v_snap_1119_, lean_object* v_cancelTk_1120_, lean_object* v_a_1121_){
_start:
{
lean_object* v_env_1123_; lean_object* v_scopes_1124_; lean_object* v_usedQuotCtxts_1125_; lean_object* v_nextMacroScope_1126_; lean_object* v_maxRecDepth_1127_; lean_object* v_ngen_1128_; lean_object* v_auxDeclNGen_1129_; lean_object* v_infoState_1130_; lean_object* v_prevLinterStates_1131_; lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1214_; 
v_env_1123_ = lean_ctor_get(v_cmdState_1117_, 0);
v_scopes_1124_ = lean_ctor_get(v_cmdState_1117_, 2);
v_usedQuotCtxts_1125_ = lean_ctor_get(v_cmdState_1117_, 3);
v_nextMacroScope_1126_ = lean_ctor_get(v_cmdState_1117_, 4);
v_maxRecDepth_1127_ = lean_ctor_get(v_cmdState_1117_, 5);
v_ngen_1128_ = lean_ctor_get(v_cmdState_1117_, 6);
v_auxDeclNGen_1129_ = lean_ctor_get(v_cmdState_1117_, 7);
v_infoState_1130_ = lean_ctor_get(v_cmdState_1117_, 8);
v_prevLinterStates_1131_ = lean_ctor_get(v_cmdState_1117_, 11);
v_isSharedCheck_1214_ = !lean_is_exclusive(v_cmdState_1117_);
if (v_isSharedCheck_1214_ == 0)
{
lean_object* v_unused_1215_; lean_object* v_unused_1216_; lean_object* v_unused_1217_; lean_object* v_unused_1218_; 
v_unused_1215_ = lean_ctor_get(v_cmdState_1117_, 12);
lean_dec(v_unused_1215_);
v_unused_1216_ = lean_ctor_get(v_cmdState_1117_, 10);
lean_dec(v_unused_1216_);
v_unused_1217_ = lean_ctor_get(v_cmdState_1117_, 9);
lean_dec(v_unused_1217_);
v_unused_1218_ = lean_ctor_get(v_cmdState_1117_, 1);
lean_dec(v_unused_1218_);
v___x_1133_ = v_cmdState_1117_;
v_isShared_1134_ = v_isSharedCheck_1214_;
goto v_resetjp_1132_;
}
else
{
lean_inc(v_prevLinterStates_1131_);
lean_inc(v_infoState_1130_);
lean_inc(v_auxDeclNGen_1129_);
lean_inc(v_ngen_1128_);
lean_inc(v_maxRecDepth_1127_);
lean_inc(v_nextMacroScope_1126_);
lean_inc(v_usedQuotCtxts_1125_);
lean_inc(v_scopes_1124_);
lean_inc(v_env_1123_);
lean_dec(v_cmdState_1117_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1214_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v___f_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1144_; 
v___f_1135_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1135_, 0, v_stx_1115_);
lean_closure_set(v___f_1135_, 1, v_revCmds_1116_);
v___x_1136_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1137_ = l_Lean_Language_instImpl_00___x40_Lean_Language_Basic_3093936625____hygCtx___hyg_8_;
v___x_1138_ = l_List_head_x21___redArg(v___x_1136_, v_scopes_1124_);
v___x_1139_ = l_Lean_MessageLog_empty;
v___x_1140_ = lean_unsigned_to_nat(0u);
v___x_1141_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_1142_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
if (v_isShared_1134_ == 0)
{
lean_ctor_set(v___x_1133_, 12, v___x_1142_);
lean_ctor_set(v___x_1133_, 10, v___x_1142_);
lean_ctor_set(v___x_1133_, 9, v___x_1141_);
lean_ctor_set(v___x_1133_, 1, v___x_1139_);
v___x_1144_ = v___x_1133_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v_env_1123_);
lean_ctor_set(v_reuseFailAlloc_1213_, 1, v___x_1139_);
lean_ctor_set(v_reuseFailAlloc_1213_, 2, v_scopes_1124_);
lean_ctor_set(v_reuseFailAlloc_1213_, 3, v_usedQuotCtxts_1125_);
lean_ctor_set(v_reuseFailAlloc_1213_, 4, v_nextMacroScope_1126_);
lean_ctor_set(v_reuseFailAlloc_1213_, 5, v_maxRecDepth_1127_);
lean_ctor_set(v_reuseFailAlloc_1213_, 6, v_ngen_1128_);
lean_ctor_set(v_reuseFailAlloc_1213_, 7, v_auxDeclNGen_1129_);
lean_ctor_set(v_reuseFailAlloc_1213_, 8, v_infoState_1130_);
lean_ctor_set(v_reuseFailAlloc_1213_, 9, v___x_1141_);
lean_ctor_set(v_reuseFailAlloc_1213_, 10, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1213_, 11, v_prevLinterStates_1131_);
lean_ctor_set(v_reuseFailAlloc_1213_, 12, v___x_1142_);
v___x_1144_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
lean_object* v___x_1145_; lean_object* v_toProcessingContext_1146_; lean_object* v_fileName_1147_; lean_object* v_fileMap_1148_; lean_object* v_opts_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; uint8_t v___x_1155_; uint8_t v___y_1157_; lean_object* v_env_1158_; lean_object* v_scopes_1159_; lean_object* v_usedQuotCtxts_1160_; lean_object* v_nextMacroScope_1161_; lean_object* v_maxRecDepth_1162_; lean_object* v_ngen_1163_; lean_object* v_auxDeclNGen_1164_; lean_object* v_infoState_1165_; lean_object* v_traceState_1166_; lean_object* v_snapshotTasks_1167_; lean_object* v_prevLinterStates_1168_; lean_object* v_codeQualityEntryTasks_1169_; lean_object* v_messages_1170_; lean_object* v___y_1179_; 
v___x_1145_ = lean_st_mk_ref(v___x_1144_);
v_toProcessingContext_1146_ = lean_ctor_get(v_a_1121_, 0);
v_fileName_1147_ = lean_ctor_get(v_toProcessingContext_1146_, 1);
v_fileMap_1148_ = lean_ctor_get(v_toProcessingContext_1146_, 2);
v_opts_1149_ = lean_ctor_get(v___x_1138_, 1);
lean_inc_ref(v_opts_1149_);
lean_dec(v___x_1138_);
v___x_1150_ = lean_box(0);
v___x_1151_ = lean_box(0);
v___x_1152_ = l_Lean_firstFrontendMacroScope;
v___x_1153_ = lean_box(0);
v___x_1154_ = l_Lean_internal_cmdlineSnapshots;
v___x_1155_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1149_, v___x_1154_);
if (v___x_1155_ == 0)
{
lean_object* v___x_1212_; 
lean_inc_ref(v_snap_1119_);
v___x_1212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1212_, 0, v_snap_1119_);
v___y_1179_ = v___x_1212_;
goto v___jp_1178_;
}
else
{
v___y_1179_ = v___x_1151_;
goto v___jp_1178_;
}
v___jp_1156_:
{
lean_object* v_new_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v_new_1171_ = lean_ctor_get(v_snap_1119_, 1);
lean_inc(v_new_1171_);
lean_dec_ref(v_snap_1119_);
v___x_1172_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_1172_, 0, v_env_1158_);
lean_ctor_set(v___x_1172_, 1, v_messages_1170_);
lean_ctor_set(v___x_1172_, 2, v_scopes_1159_);
lean_ctor_set(v___x_1172_, 3, v_usedQuotCtxts_1160_);
lean_ctor_set(v___x_1172_, 4, v_nextMacroScope_1161_);
lean_ctor_set(v___x_1172_, 5, v_maxRecDepth_1162_);
lean_ctor_set(v___x_1172_, 6, v_ngen_1163_);
lean_ctor_set(v___x_1172_, 7, v_auxDeclNGen_1164_);
lean_ctor_set(v___x_1172_, 8, v_infoState_1165_);
lean_ctor_set(v___x_1172_, 9, v_traceState_1166_);
lean_ctor_set(v___x_1172_, 10, v_snapshotTasks_1167_);
lean_ctor_set(v___x_1172_, 11, v_prevLinterStates_1168_);
lean_ctor_set(v___x_1172_, 12, v_codeQualityEntryTasks_1169_);
v___x_1173_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__4);
v___x_1174_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_1175_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1175_, 0, v___x_1173_);
lean_ctor_set(v___x_1175_, 1, v___x_1174_);
lean_ctor_set(v___x_1175_, 2, v___x_1151_);
lean_ctor_set(v___x_1175_, 3, v___x_1141_);
lean_ctor_set_uint8(v___x_1175_, sizeof(void*)*4, v___y_1157_);
v___x_1176_ = l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4(v___x_1137_, v___x_1175_);
v___x_1177_ = lean_io_promise_resolve(v___x_1176_, v_new_1171_);
lean_dec(v_new_1171_);
return v___x_1172_;
}
v___jp_1178_:
{
lean_object* v___x_1180_; uint8_t v___x_1181_; uint8_t v___x_1182_; lean_object* v___x_1183_; lean_object* v___f_1184_; lean_object* v___x_1185_; uint8_t v___x_1186_; lean_object* v___x_1187_; lean_object* v_fst_1188_; lean_object* v___x_1189_; lean_object* v_env_1190_; lean_object* v_messages_1191_; lean_object* v_scopes_1192_; lean_object* v_usedQuotCtxts_1193_; lean_object* v_nextMacroScope_1194_; lean_object* v_maxRecDepth_1195_; lean_object* v_ngen_1196_; lean_object* v_auxDeclNGen_1197_; lean_object* v_infoState_1198_; lean_object* v_traceState_1199_; lean_object* v_snapshotTasks_1200_; lean_object* v_prevLinterStates_1201_; lean_object* v_codeQualityEntryTasks_1202_; lean_object* v___x_1203_; uint8_t v___x_1204_; 
v___x_1180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1180_, 0, v_cancelTk_1120_);
v___x_1181_ = 0;
v___x_1182_ = 0;
lean_inc(v_beginPos_1118_);
lean_inc_ref(v_fileMap_1148_);
lean_inc_ref(v_fileName_1147_);
v___x_1183_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1183_, 0, v_fileName_1147_);
lean_ctor_set(v___x_1183_, 1, v_fileMap_1148_);
lean_ctor_set(v___x_1183_, 2, v___x_1140_);
lean_ctor_set(v___x_1183_, 3, v_beginPos_1118_);
lean_ctor_set(v___x_1183_, 4, v___x_1150_);
lean_ctor_set(v___x_1183_, 5, v___x_1151_);
lean_ctor_set(v___x_1183_, 6, v___x_1152_);
lean_ctor_set(v___x_1183_, 7, v___x_1153_);
lean_ctor_set(v___x_1183_, 8, v___y_1179_);
lean_ctor_set(v___x_1183_, 9, v___x_1180_);
lean_ctor_set_uint8(v___x_1183_, sizeof(void*)*10, v___x_1181_);
lean_ctor_set_uint8(v___x_1183_, sizeof(void*)*10 + 1, v___x_1182_);
lean_inc(v___x_1145_);
v___f_1184_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___lam__1___boxed), 5, 3);
lean_closure_set(v___f_1184_, 0, v___f_1135_);
lean_closure_set(v___f_1184_, 1, v___x_1183_);
lean_closure_set(v___f_1184_, 2, v___x_1145_);
v___x_1185_ = l_Lean_Core_stderrAsMessages;
v___x_1186_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1149_, v___x_1185_);
lean_dec_ref(v_opts_1149_);
v___x_1187_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(v___f_1184_, v___x_1186_, v_a_1121_);
v_fst_1188_ = lean_ctor_get(v___x_1187_, 0);
lean_inc(v_fst_1188_);
lean_dec_ref(v___x_1187_);
v___x_1189_ = lean_st_ref_get(v___x_1145_);
lean_dec(v___x_1145_);
v_env_1190_ = lean_ctor_get(v___x_1189_, 0);
lean_inc_ref(v_env_1190_);
v_messages_1191_ = lean_ctor_get(v___x_1189_, 1);
lean_inc_ref(v_messages_1191_);
v_scopes_1192_ = lean_ctor_get(v___x_1189_, 2);
lean_inc(v_scopes_1192_);
v_usedQuotCtxts_1193_ = lean_ctor_get(v___x_1189_, 3);
lean_inc(v_usedQuotCtxts_1193_);
v_nextMacroScope_1194_ = lean_ctor_get(v___x_1189_, 4);
lean_inc(v_nextMacroScope_1194_);
v_maxRecDepth_1195_ = lean_ctor_get(v___x_1189_, 5);
lean_inc(v_maxRecDepth_1195_);
v_ngen_1196_ = lean_ctor_get(v___x_1189_, 6);
lean_inc_ref(v_ngen_1196_);
v_auxDeclNGen_1197_ = lean_ctor_get(v___x_1189_, 7);
lean_inc_ref(v_auxDeclNGen_1197_);
v_infoState_1198_ = lean_ctor_get(v___x_1189_, 8);
lean_inc_ref(v_infoState_1198_);
v_traceState_1199_ = lean_ctor_get(v___x_1189_, 9);
lean_inc_ref(v_traceState_1199_);
v_snapshotTasks_1200_ = lean_ctor_get(v___x_1189_, 10);
lean_inc_ref(v_snapshotTasks_1200_);
v_prevLinterStates_1201_ = lean_ctor_get(v___x_1189_, 11);
lean_inc(v_prevLinterStates_1201_);
v_codeQualityEntryTasks_1202_ = lean_ctor_get(v___x_1189_, 12);
lean_inc_ref(v_codeQualityEntryTasks_1202_);
lean_dec(v___x_1189_);
v___x_1203_ = lean_string_utf8_byte_size(v_fst_1188_);
v___x_1204_ = lean_nat_dec_eq(v___x_1203_, v___x_1140_);
if (v___x_1204_ == 0)
{
lean_object* v___x_1205_; uint8_t v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
lean_inc_ref(v_fileMap_1148_);
v___x_1205_ = l_Lean_FileMap_toPosition(v_fileMap_1148_, v_beginPos_1118_);
lean_dec(v_beginPos_1118_);
v___x_1206_ = 0;
v___x_1207_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1208_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1208_, 0, v_fst_1188_);
v___x_1209_ = l_Lean_MessageData_ofFormat(v___x_1208_);
lean_inc_ref(v_fileName_1147_);
v___x_1210_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1210_, 0, v_fileName_1147_);
lean_ctor_set(v___x_1210_, 1, v___x_1205_);
lean_ctor_set(v___x_1210_, 2, v___x_1151_);
lean_ctor_set(v___x_1210_, 3, v___x_1207_);
lean_ctor_set(v___x_1210_, 4, v___x_1209_);
lean_ctor_set_uint8(v___x_1210_, sizeof(void*)*5, v___x_1181_);
lean_ctor_set_uint8(v___x_1210_, sizeof(void*)*5 + 1, v___x_1206_);
lean_ctor_set_uint8(v___x_1210_, sizeof(void*)*5 + 2, v___x_1181_);
v___x_1211_ = l_Lean_MessageLog_add(v___x_1210_, v_messages_1191_);
v___y_1157_ = v___x_1181_;
v_env_1158_ = v_env_1190_;
v_scopes_1159_ = v_scopes_1192_;
v_usedQuotCtxts_1160_ = v_usedQuotCtxts_1193_;
v_nextMacroScope_1161_ = v_nextMacroScope_1194_;
v_maxRecDepth_1162_ = v_maxRecDepth_1195_;
v_ngen_1163_ = v_ngen_1196_;
v_auxDeclNGen_1164_ = v_auxDeclNGen_1197_;
v_infoState_1165_ = v_infoState_1198_;
v_traceState_1166_ = v_traceState_1199_;
v_snapshotTasks_1167_ = v_snapshotTasks_1200_;
v_prevLinterStates_1168_ = v_prevLinterStates_1201_;
v_codeQualityEntryTasks_1169_ = v_codeQualityEntryTasks_1202_;
v_messages_1170_ = v___x_1211_;
goto v___jp_1156_;
}
else
{
lean_dec(v_fst_1188_);
lean_dec(v_beginPos_1118_);
v___y_1157_ = v___x_1181_;
v_env_1158_ = v_env_1190_;
v_scopes_1159_ = v_scopes_1192_;
v_usedQuotCtxts_1160_ = v_usedQuotCtxts_1193_;
v_nextMacroScope_1161_ = v_nextMacroScope_1194_;
v_maxRecDepth_1162_ = v_maxRecDepth_1195_;
v_ngen_1163_ = v_ngen_1196_;
v_auxDeclNGen_1164_ = v_auxDeclNGen_1197_;
v_infoState_1165_ = v_infoState_1198_;
v_traceState_1166_ = v_traceState_1199_;
v_snapshotTasks_1167_ = v_snapshotTasks_1200_;
v_prevLinterStates_1168_ = v_prevLinterStates_1201_;
v_codeQualityEntryTasks_1169_ = v_codeQualityEntryTasks_1202_;
v_messages_1170_ = v_messages_1191_;
goto v___jp_1156_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___boxed(lean_object* v_stx_1219_, lean_object* v_revCmds_1220_, lean_object* v_cmdState_1221_, lean_object* v_beginPos_1222_, lean_object* v_snap_1223_, lean_object* v_cancelTk_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v_res_1227_; 
v_res_1227_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_stx_1219_, v_revCmds_1220_, v_cmdState_1221_, v_beginPos_1222_, v_snap_1223_, v_cancelTk_1224_, v_a_1225_);
lean_dec_ref(v_a_1225_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5(lean_object* v_00_u03b1_1228_, lean_object* v_h_1229_, lean_object* v_x_1230_, lean_object* v___y_1231_){
_start:
{
lean_object* v___x_1233_; 
v___x_1233_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___redArg(v_h_1229_, v_x_1230_, v___y_1231_);
return v___x_1233_;
}
}
LEAN_EXPORT lean_object* l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1234_, lean_object* v_h_1235_, lean_object* v_x_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l_IO_withStdin___at___00IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3_spec__5(v_00_u03b1_1234_, v_h_1235_, v_x_1236_, v___y_1237_);
lean_dec_ref(v___y_1237_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3(lean_object* v_00_u03b1_1240_, lean_object* v_x_1241_, uint8_t v_isolateStderr_1242_, lean_object* v___y_1243_){
_start:
{
lean_object* v___x_1245_; 
v___x_1245_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___redArg(v_x_1241_, v_isolateStderr_1242_, v___y_1243_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3___boxed(lean_object* v_00_u03b1_1246_, lean_object* v_x_1247_, lean_object* v_isolateStderr_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
uint8_t v_isolateStderr_boxed_1251_; lean_object* v_res_1252_; 
v_isolateStderr_boxed_1251_ = lean_unbox(v_isolateStderr_1248_);
v_res_1252_ = l_IO_FS_withIsolatedStreams___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__3(v_00_u03b1_1246_, v_x_1247_, v_isolateStderr_boxed_1251_, v___y_1249_);
lean_dec_ref(v___y_1249_);
return v_res_1252_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11(lean_object* v_msgData_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v___x_1257_; 
v___x_1257_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___redArg(v_msgData_1253_, v___y_1255_);
return v___x_1257_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11___boxed(lean_object* v_msgData_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_){
_start:
{
lean_object* v_res_1262_; 
v_res_1262_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10_spec__11(v_msgData_1258_, v___y_1259_, v___y_1260_);
lean_dec(v___y_1260_);
lean_dec_ref(v___y_1259_);
return v_res_1262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__0(lean_object* v_a_1263_){
_start:
{
lean_object* v_toSnapshotTreeM_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; 
v_toSnapshotTreeM_1264_ = lean_ctor_get(v_a_1263_, 1);
lean_inc_ref(v_toSnapshotTreeM_1264_);
lean_dec_ref(v_a_1263_);
v___x_1265_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1266_ = lean_apply_1(v_toSnapshotTreeM_1264_, v___x_1265_);
return v___x_1266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__1(lean_object* v_a_1267_){
_start:
{
lean_object* v_toSnapshot_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; 
v_toSnapshot_1268_ = lean_ctor_get(v_a_1267_, 0);
lean_inc_ref(v_toSnapshot_1268_);
lean_dec_ref(v_a_1267_);
v___x_1269_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1270_ = l_Lean_Language_Snapshot_transform(v_toSnapshot_1268_, v___x_1269_);
v___x_1271_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
v___x_1272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1270_);
lean_ctor_set(v___x_1272_, 1, v___x_1271_);
return v___x_1272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__2(lean_object* v_a_1273_){
_start:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1274_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1275_ = l_Lean_Language_Snapshot_transform(v_a_1273_, v___x_1274_);
v___x_1276_ = ((lean_object*)(l_Lean_Language_DynamicSnapshot_ofTyped___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__4___lam__0___closed__0));
v___x_1277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1277_, 0, v___x_1275_);
lean_ctor_set(v___x_1277_, 1, v___x_1276_);
return v___x_1277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(lean_object* v_opts_1278_, lean_object* v_opt_1279_){
_start:
{
lean_object* v_name_1280_; lean_object* v_defValue_1281_; lean_object* v_map_1282_; lean_object* v___x_1283_; 
v_name_1280_ = lean_ctor_get(v_opt_1279_, 0);
v_defValue_1281_ = lean_ctor_get(v_opt_1279_, 1);
v_map_1282_ = lean_ctor_get(v_opts_1278_, 0);
v___x_1283_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1282_, v_name_1280_);
if (lean_obj_tag(v___x_1283_) == 0)
{
lean_inc(v_defValue_1281_);
return v_defValue_1281_;
}
else
{
lean_object* v_val_1284_; 
v_val_1284_ = lean_ctor_get(v___x_1283_, 0);
lean_inc(v_val_1284_);
lean_dec_ref_known(v___x_1283_, 1);
if (lean_obj_tag(v_val_1284_) == 3)
{
lean_object* v_v_1285_; 
v_v_1285_ = lean_ctor_get(v_val_1284_, 0);
lean_inc(v_v_1285_);
lean_dec_ref_known(v_val_1284_, 1);
return v_v_1285_;
}
else
{
lean_dec(v_val_1284_);
lean_inc(v_defValue_1281_);
return v_defValue_1281_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3___boxed(lean_object* v_opts_1286_, lean_object* v_opt_1287_){
_start:
{
lean_object* v_res_1288_; 
v_res_1288_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(v_opts_1286_, v_opt_1287_);
lean_dec_ref(v_opt_1287_);
lean_dec_ref(v_opts_1286_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__5(lean_object* v_a_1289_){
_start:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1290_ = l_Lean_Language_instInhabitedSnapshotTreeTransform_default;
v___x_1291_ = l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go(v_a_1289_, v___x_1290_);
return v___x_1291_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3(void){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1297_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2));
v___x_1298_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1299_ = l_Lean_Name_append(v___x_1298_, v___x_1297_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4(lean_object* v___x_1300_, lean_object* v___x_1301_, uint8_t v_val_1302_, lean_object* v_val_1303_, lean_object* v_val_1304_, lean_object* v___x_1305_, lean_object* v___x_1306_, uint8_t v___x_1307_, lean_object* v_a_1308_, lean_object* v_pos_1309_, lean_object* v___x_1310_, lean_object* v_infoSt_1311_){
_start:
{
lean_object* v___y_1314_; lean_object* v_msgLog_1315_; lean_object* v___y_1321_; lean_object* v_trees_1353_; lean_object* v_size_1354_; uint8_t v___x_1355_; 
v_trees_1353_ = lean_ctor_get(v_infoSt_1311_, 2);
v_size_1354_ = lean_ctor_get(v_trees_1353_, 2);
v___x_1355_ = lean_nat_dec_lt(v___x_1306_, v_size_1354_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1356_; 
v___x_1356_ = l_outOfBounds___redArg(v___x_1310_);
v___y_1321_ = v___x_1356_;
goto v___jp_1320_;
}
else
{
lean_object* v___x_1357_; 
v___x_1357_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1310_, v_trees_1353_, v___x_1306_);
v___y_1321_ = v___x_1357_;
goto v___jp_1320_;
}
v___jp_1313_:
{
lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v___x_1316_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_msgLog_1315_);
v___x_1317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1317_, 0, v___y_1314_);
v___x_1318_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1318_, 0, v___x_1300_);
lean_ctor_set(v___x_1318_, 1, v___x_1316_);
lean_ctor_set(v___x_1318_, 2, v___x_1317_);
lean_ctor_set(v___x_1318_, 3, v___x_1301_);
lean_ctor_set_uint8(v___x_1318_, sizeof(void*)*4, v_val_1302_);
v___x_1319_ = lean_io_promise_resolve(v___x_1318_, v_val_1303_);
return v___x_1319_;
}
v___jp_1320_:
{
lean_object* v_scopes_1322_; lean_object* v___x_1323_; lean_object* v_opts_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; uint8_t v_hasTrace_1328_; 
v_scopes_1322_ = lean_ctor_get(v_val_1304_, 2);
v___x_1323_ = l_List_head_x21___redArg(v___x_1305_, v_scopes_1322_);
v_opts_1324_ = lean_ctor_get(v___x_1323_, 1);
lean_inc_ref(v_opts_1324_);
lean_dec(v___x_1323_);
v___x_1325_ = l_Lean_MessageLog_empty;
v___x_1326_ = l_Lean_inheritedTraceOptions;
v___x_1327_ = lean_st_ref_get(v___x_1326_);
v_hasTrace_1328_ = lean_ctor_get_uint8(v_opts_1324_, sizeof(void*)*1);
if (v_hasTrace_1328_ == 0)
{
lean_dec(v___x_1327_);
lean_dec_ref(v_opts_1324_);
v___y_1314_ = v___y_1321_;
v_msgLog_1315_ = v___x_1325_;
goto v___jp_1313_;
}
else
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; uint8_t v___x_1332_; 
v___x_1329_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__2));
v___x_1330_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1331_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___closed__3);
v___x_1332_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1327_, v_opts_1324_, v___x_1331_);
lean_dec_ref(v_opts_1324_);
lean_dec(v___x_1327_);
if (v___x_1332_ == 0)
{
v___y_1314_ = v___y_1321_;
v_msgLog_1315_ = v___x_1325_;
goto v___jp_1313_;
}
else
{
lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1333_ = lean_box(0);
lean_inc_ref(v___y_1321_);
v___x_1334_ = l_Lean_Elab_InfoTree_format(v___y_1321_, v___x_1333_);
if (lean_obj_tag(v___x_1334_) == 0)
{
lean_object* v_a_1335_; double v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v_toProcessingContext_1339_; lean_object* v_fileName_1340_; lean_object* v_fileMap_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; uint8_t v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; 
v_a_1335_ = lean_ctor_get(v___x_1334_, 0);
lean_inc(v_a_1335_);
lean_dec_ref_known(v___x_1334_, 1);
v___x_1336_ = lean_float_of_nat(v___x_1306_);
v___x_1337_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_1338_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1338_, 0, v___x_1329_);
lean_ctor_set(v___x_1338_, 1, v___x_1333_);
lean_ctor_set(v___x_1338_, 2, v___x_1337_);
lean_ctor_set_float(v___x_1338_, sizeof(void*)*3, v___x_1336_);
lean_ctor_set_float(v___x_1338_, sizeof(void*)*3 + 8, v___x_1336_);
lean_ctor_set_uint8(v___x_1338_, sizeof(void*)*3 + 16, v___x_1307_);
v_toProcessingContext_1339_ = lean_ctor_get(v_a_1308_, 0);
v_fileName_1340_ = lean_ctor_get(v_toProcessingContext_1339_, 1);
v_fileMap_1341_ = lean_ctor_get(v_toProcessingContext_1339_, 2);
v___x_1342_ = l_Lean_MessageData_nil;
v___x_1343_ = l_Lean_MessageData_ofFormat(v_a_1335_);
v___x_1344_ = lean_unsigned_to_nat(1u);
v___x_1345_ = lean_mk_empty_array_with_capacity(v___x_1344_);
v___x_1346_ = lean_array_push(v___x_1345_, v___x_1343_);
v___x_1347_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1338_);
lean_ctor_set(v___x_1347_, 1, v___x_1342_);
lean_ctor_set(v___x_1347_, 2, v___x_1346_);
v___x_1348_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1348_, 0, v___x_1330_);
lean_ctor_set(v___x_1348_, 1, v___x_1347_);
lean_inc_ref(v_fileMap_1341_);
v___x_1349_ = l_Lean_FileMap_toPosition(v_fileMap_1341_, v_pos_1309_);
v___x_1350_ = 0;
lean_inc_ref(v_fileName_1340_);
v___x_1351_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1351_, 0, v_fileName_1340_);
lean_ctor_set(v___x_1351_, 1, v___x_1349_);
lean_ctor_set(v___x_1351_, 2, v___x_1333_);
lean_ctor_set(v___x_1351_, 3, v___x_1337_);
lean_ctor_set(v___x_1351_, 4, v___x_1348_);
lean_ctor_set_uint8(v___x_1351_, sizeof(void*)*5, v_val_1302_);
lean_ctor_set_uint8(v___x_1351_, sizeof(void*)*5 + 1, v___x_1350_);
lean_ctor_set_uint8(v___x_1351_, sizeof(void*)*5 + 2, v_val_1302_);
v___x_1352_ = l_Lean_MessageLog_add(v___x_1351_, v___x_1325_);
v___y_1314_ = v___y_1321_;
v_msgLog_1315_ = v___x_1352_;
goto v___jp_1313_;
}
else
{
lean_dec_ref_known(v___x_1334_, 1);
v___y_1314_ = v___y_1321_;
v_msgLog_1315_ = v___x_1325_;
goto v___jp_1313_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed(lean_object* v___x_1358_, lean_object* v___x_1359_, lean_object* v_val_1360_, lean_object* v_val_1361_, lean_object* v_val_1362_, lean_object* v___x_1363_, lean_object* v___x_1364_, lean_object* v___x_1365_, lean_object* v_a_1366_, lean_object* v_pos_1367_, lean_object* v___x_1368_, lean_object* v_infoSt_1369_, lean_object* v___y_1370_){
_start:
{
uint8_t v_val_36808__boxed_1371_; uint8_t v___x_36813__boxed_1372_; lean_object* v_res_1373_; 
v_val_36808__boxed_1371_ = lean_unbox(v_val_1360_);
v___x_36813__boxed_1372_ = lean_unbox(v___x_1365_);
v_res_1373_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4(v___x_1358_, v___x_1359_, v_val_36808__boxed_1371_, v_val_1361_, v_val_1362_, v___x_1363_, v___x_1364_, v___x_36813__boxed_1372_, v_a_1366_, v_pos_1367_, v___x_1368_, v_infoSt_1369_);
lean_dec_ref(v_infoSt_1369_);
lean_dec_ref(v___x_1368_);
lean_dec(v_pos_1367_);
lean_dec_ref(v_a_1366_);
lean_dec(v___x_1364_);
lean_dec_ref(v___x_1363_);
lean_dec_ref(v_val_1362_);
lean_dec(v_val_1361_);
return v_res_1373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(lean_object* v___x_1374_, lean_object* v___x_1375_, lean_object* v___x_1376_, uint8_t v_val_1377_, lean_object* v_as_1378_, size_t v_sz_1379_, size_t v_i_1380_, lean_object* v_b_1381_){
_start:
{
uint8_t v___x_1383_; 
v___x_1383_ = lean_usize_dec_lt(v_i_1380_, v_sz_1379_);
if (v___x_1383_ == 0)
{
lean_dec_ref(v___x_1376_);
lean_dec_ref(v___x_1374_);
return v_b_1381_;
}
else
{
lean_object* v_snd_1384_; lean_object* v___x_1386_; uint8_t v_isShared_1387_; uint8_t v_isSharedCheck_1402_; 
v_snd_1384_ = lean_ctor_get(v_b_1381_, 1);
v_isSharedCheck_1402_ = !lean_is_exclusive(v_b_1381_);
if (v_isSharedCheck_1402_ == 0)
{
lean_object* v_unused_1403_; 
v_unused_1403_ = lean_ctor_get(v_b_1381_, 0);
lean_dec(v_unused_1403_);
v___x_1386_ = v_b_1381_;
v_isShared_1387_ = v_isSharedCheck_1402_;
goto v_resetjp_1385_;
}
else
{
lean_inc(v_snd_1384_);
lean_dec(v_b_1381_);
v___x_1386_ = lean_box(0);
v_isShared_1387_ = v_isSharedCheck_1402_;
goto v_resetjp_1385_;
}
v_resetjp_1385_:
{
lean_object* v_a_1388_; lean_object* v_msg_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1397_; 
v_a_1388_ = lean_array_uget_borrowed(v_as_1378_, v_i_1380_);
v_msg_1389_ = lean_ctor_get(v_a_1388_, 1);
v___x_1390_ = lean_box(0);
lean_inc_ref(v___x_1374_);
v___x_1391_ = l_Lean_FileMap_toPosition(v___x_1374_, v___x_1375_);
v___x_1392_ = 0;
v___x_1393_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1389_);
lean_inc_ref(v___x_1376_);
v___x_1394_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1394_, 0, v___x_1376_);
lean_ctor_set(v___x_1394_, 1, v___x_1391_);
lean_ctor_set(v___x_1394_, 2, v___x_1390_);
lean_ctor_set(v___x_1394_, 3, v___x_1393_);
lean_ctor_set(v___x_1394_, 4, v_msg_1389_);
lean_ctor_set_uint8(v___x_1394_, sizeof(void*)*5, v_val_1377_);
lean_ctor_set_uint8(v___x_1394_, sizeof(void*)*5 + 1, v___x_1392_);
lean_ctor_set_uint8(v___x_1394_, sizeof(void*)*5 + 2, v_val_1377_);
v___x_1395_ = l_Lean_MessageLog_add(v___x_1394_, v_snd_1384_);
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 1, v___x_1395_);
lean_ctor_set(v___x_1386_, 0, v___x_1390_);
v___x_1397_ = v___x_1386_;
goto v_reusejp_1396_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1390_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v___x_1395_);
v___x_1397_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1396_;
}
v_reusejp_1396_:
{
size_t v___x_1398_; size_t v___x_1399_; 
v___x_1398_ = ((size_t)1ULL);
v___x_1399_ = lean_usize_add(v_i_1380_, v___x_1398_);
v_i_1380_ = v___x_1399_;
v_b_1381_ = v___x_1397_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9___boxed(lean_object* v___x_1404_, lean_object* v___x_1405_, lean_object* v___x_1406_, lean_object* v_val_1407_, lean_object* v_as_1408_, lean_object* v_sz_1409_, lean_object* v_i_1410_, lean_object* v_b_1411_, lean_object* v___y_1412_){
_start:
{
uint8_t v_val_36921__boxed_1413_; size_t v_sz_boxed_1414_; size_t v_i_boxed_1415_; lean_object* v_res_1416_; 
v_val_36921__boxed_1413_ = lean_unbox(v_val_1407_);
v_sz_boxed_1414_ = lean_unbox_usize(v_sz_1409_);
lean_dec(v_sz_1409_);
v_i_boxed_1415_ = lean_unbox_usize(v_i_1410_);
lean_dec(v_i_1410_);
v_res_1416_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(v___x_1404_, v___x_1405_, v___x_1406_, v_val_36921__boxed_1413_, v_as_1408_, v_sz_boxed_1414_, v_i_boxed_1415_, v_b_1411_);
lean_dec_ref(v_as_1408_);
lean_dec(v___x_1405_);
return v_res_1416_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(lean_object* v___x_1417_, lean_object* v___x_1418_, lean_object* v___x_1419_, uint8_t v_val_1420_, lean_object* v_as_1421_, size_t v_sz_1422_, size_t v_i_1423_, lean_object* v_b_1424_){
_start:
{
uint8_t v___x_1426_; 
v___x_1426_ = lean_usize_dec_lt(v_i_1423_, v_sz_1422_);
if (v___x_1426_ == 0)
{
lean_dec_ref(v___x_1419_);
lean_dec_ref(v___x_1417_);
return v_b_1424_;
}
else
{
lean_object* v_snd_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1445_; 
v_snd_1427_ = lean_ctor_get(v_b_1424_, 1);
v_isSharedCheck_1445_ = !lean_is_exclusive(v_b_1424_);
if (v_isSharedCheck_1445_ == 0)
{
lean_object* v_unused_1446_; 
v_unused_1446_ = lean_ctor_get(v_b_1424_, 0);
lean_dec(v_unused_1446_);
v___x_1429_ = v_b_1424_;
v_isShared_1430_ = v_isSharedCheck_1445_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_snd_1427_);
lean_dec(v_b_1424_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1445_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v_a_1431_; lean_object* v_msg_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; uint8_t v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1440_; 
v_a_1431_ = lean_array_uget_borrowed(v_as_1421_, v_i_1423_);
v_msg_1432_ = lean_ctor_get(v_a_1431_, 1);
v___x_1433_ = lean_box(0);
lean_inc_ref(v___x_1417_);
v___x_1434_ = l_Lean_FileMap_toPosition(v___x_1417_, v___x_1418_);
v___x_1435_ = 0;
v___x_1436_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1432_);
lean_inc_ref(v___x_1419_);
v___x_1437_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1437_, 0, v___x_1419_);
lean_ctor_set(v___x_1437_, 1, v___x_1434_);
lean_ctor_set(v___x_1437_, 2, v___x_1433_);
lean_ctor_set(v___x_1437_, 3, v___x_1436_);
lean_ctor_set(v___x_1437_, 4, v_msg_1432_);
lean_ctor_set_uint8(v___x_1437_, sizeof(void*)*5, v_val_1420_);
lean_ctor_set_uint8(v___x_1437_, sizeof(void*)*5 + 1, v___x_1435_);
lean_ctor_set_uint8(v___x_1437_, sizeof(void*)*5 + 2, v_val_1420_);
v___x_1438_ = l_Lean_MessageLog_add(v___x_1437_, v_snd_1427_);
if (v_isShared_1430_ == 0)
{
lean_ctor_set(v___x_1429_, 1, v___x_1438_);
lean_ctor_set(v___x_1429_, 0, v___x_1433_);
v___x_1440_ = v___x_1429_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v___x_1433_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v___x_1438_);
v___x_1440_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
size_t v___x_1441_; size_t v___x_1442_; lean_object* v___x_1443_; 
v___x_1441_ = ((size_t)1ULL);
v___x_1442_ = lean_usize_add(v_i_1423_, v___x_1441_);
v___x_1443_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7_spec__9(v___x_1417_, v___x_1418_, v___x_1419_, v_val_1420_, v_as_1421_, v_sz_1422_, v___x_1442_, v___x_1440_);
return v___x_1443_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7___boxed(lean_object* v___x_1447_, lean_object* v___x_1448_, lean_object* v___x_1449_, lean_object* v_val_1450_, lean_object* v_as_1451_, lean_object* v_sz_1452_, lean_object* v_i_1453_, lean_object* v_b_1454_, lean_object* v___y_1455_){
_start:
{
uint8_t v_val_36973__boxed_1456_; size_t v_sz_boxed_1457_; size_t v_i_boxed_1458_; lean_object* v_res_1459_; 
v_val_36973__boxed_1456_ = lean_unbox(v_val_1450_);
v_sz_boxed_1457_ = lean_unbox_usize(v_sz_1452_);
lean_dec(v_sz_1452_);
v_i_boxed_1458_ = lean_unbox_usize(v_i_1453_);
lean_dec(v_i_1453_);
v_res_1459_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(v___x_1447_, v___x_1448_, v___x_1449_, v_val_36973__boxed_1456_, v_as_1451_, v_sz_boxed_1457_, v_i_boxed_1458_, v_b_1454_);
lean_dec_ref(v_as_1451_);
lean_dec(v___x_1448_);
return v_res_1459_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(lean_object* v_init_1460_, lean_object* v___x_1461_, lean_object* v___x_1462_, lean_object* v___x_1463_, uint8_t v_val_1464_, lean_object* v_n_1465_, lean_object* v_b_1466_){
_start:
{
if (lean_obj_tag(v_n_1465_) == 0)
{
lean_object* v_cs_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; size_t v_sz_1471_; size_t v___x_1472_; lean_object* v___x_1473_; lean_object* v_fst_1474_; 
v_cs_1468_ = lean_ctor_get(v_n_1465_, 0);
v___x_1469_ = lean_box(0);
v___x_1470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1470_, 0, v___x_1469_);
lean_ctor_set(v___x_1470_, 1, v_b_1466_);
v_sz_1471_ = lean_array_size(v_cs_1468_);
v___x_1472_ = ((size_t)0ULL);
v___x_1473_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(v_init_1460_, v___x_1461_, v___x_1462_, v___x_1463_, v_val_1464_, v_cs_1468_, v_sz_1471_, v___x_1472_, v___x_1470_);
v_fst_1474_ = lean_ctor_get(v___x_1473_, 0);
if (lean_obj_tag(v_fst_1474_) == 0)
{
lean_object* v_snd_1475_; lean_object* v___x_1476_; 
v_snd_1475_ = lean_ctor_get(v___x_1473_, 1);
lean_inc(v_snd_1475_);
lean_dec_ref(v___x_1473_);
v___x_1476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1476_, 0, v_snd_1475_);
return v___x_1476_;
}
else
{
lean_object* v_val_1477_; 
lean_inc_ref(v_fst_1474_);
lean_dec_ref(v___x_1473_);
v_val_1477_ = lean_ctor_get(v_fst_1474_, 0);
lean_inc(v_val_1477_);
lean_dec_ref_known(v_fst_1474_, 1);
return v_val_1477_;
}
}
else
{
lean_object* v_vs_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; size_t v_sz_1481_; size_t v___x_1482_; lean_object* v___x_1483_; lean_object* v_fst_1484_; 
v_vs_1478_ = lean_ctor_get(v_n_1465_, 0);
v___x_1479_ = lean_box(0);
v___x_1480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1479_);
lean_ctor_set(v___x_1480_, 1, v_b_1466_);
v_sz_1481_ = lean_array_size(v_vs_1478_);
v___x_1482_ = ((size_t)0ULL);
v___x_1483_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__7(v___x_1461_, v___x_1462_, v___x_1463_, v_val_1464_, v_vs_1478_, v_sz_1481_, v___x_1482_, v___x_1480_);
v_fst_1484_ = lean_ctor_get(v___x_1483_, 0);
if (lean_obj_tag(v_fst_1484_) == 0)
{
lean_object* v_snd_1485_; lean_object* v___x_1486_; 
v_snd_1485_ = lean_ctor_get(v___x_1483_, 1);
lean_inc(v_snd_1485_);
lean_dec_ref(v___x_1483_);
v___x_1486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1486_, 0, v_snd_1485_);
return v___x_1486_;
}
else
{
lean_object* v_val_1487_; 
lean_inc_ref(v_fst_1484_);
lean_dec_ref(v___x_1483_);
v_val_1487_ = lean_ctor_get(v_fst_1484_, 0);
lean_inc(v_val_1487_);
lean_dec_ref_known(v_fst_1484_, 1);
return v_val_1487_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(lean_object* v_init_1488_, lean_object* v___x_1489_, lean_object* v___x_1490_, lean_object* v___x_1491_, uint8_t v_val_1492_, lean_object* v_as_1493_, size_t v_sz_1494_, size_t v_i_1495_, lean_object* v_b_1496_){
_start:
{
uint8_t v___x_1498_; 
v___x_1498_ = lean_usize_dec_lt(v_i_1495_, v_sz_1494_);
if (v___x_1498_ == 0)
{
lean_dec_ref(v___x_1491_);
lean_dec_ref(v___x_1489_);
return v_b_1496_;
}
else
{
lean_object* v_snd_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1517_; 
v_snd_1499_ = lean_ctor_get(v_b_1496_, 1);
v_isSharedCheck_1517_ = !lean_is_exclusive(v_b_1496_);
if (v_isSharedCheck_1517_ == 0)
{
lean_object* v_unused_1518_; 
v_unused_1518_ = lean_ctor_get(v_b_1496_, 0);
lean_dec(v_unused_1518_);
v___x_1501_ = v_b_1496_;
v_isShared_1502_ = v_isSharedCheck_1517_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_snd_1499_);
lean_dec(v_b_1496_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1517_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
lean_object* v___x_1503_; lean_object* v_a_1504_; lean_object* v___x_1505_; 
v___x_1503_ = lean_box(0);
v_a_1504_ = lean_array_uget_borrowed(v_as_1493_, v_i_1495_);
lean_inc(v_snd_1499_);
lean_inc_ref(v___x_1491_);
lean_inc_ref(v___x_1489_);
v___x_1505_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1488_, v___x_1489_, v___x_1490_, v___x_1491_, v_val_1492_, v_a_1504_, v_snd_1499_);
if (lean_obj_tag(v___x_1505_) == 0)
{
lean_object* v___x_1506_; lean_object* v___x_1508_; 
lean_dec_ref(v___x_1491_);
lean_dec_ref(v___x_1489_);
v___x_1506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1506_, 0, v___x_1505_);
if (v_isShared_1502_ == 0)
{
lean_ctor_set(v___x_1501_, 0, v___x_1506_);
v___x_1508_ = v___x_1501_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1506_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_snd_1499_);
v___x_1508_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
return v___x_1508_;
}
}
else
{
lean_object* v_a_1510_; lean_object* v___x_1512_; 
lean_dec(v_snd_1499_);
v_a_1510_ = lean_ctor_get(v___x_1505_, 0);
lean_inc(v_a_1510_);
lean_dec_ref_known(v___x_1505_, 1);
if (v_isShared_1502_ == 0)
{
lean_ctor_set(v___x_1501_, 1, v_a_1510_);
lean_ctor_set(v___x_1501_, 0, v___x_1503_);
v___x_1512_ = v___x_1501_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1503_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v_a_1510_);
v___x_1512_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
size_t v___x_1513_; size_t v___x_1514_; 
v___x_1513_ = ((size_t)1ULL);
v___x_1514_ = lean_usize_add(v_i_1495_, v___x_1513_);
v_i_1495_ = v___x_1514_;
v_b_1496_ = v___x_1512_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6___boxed(lean_object* v_init_1519_, lean_object* v___x_1520_, lean_object* v___x_1521_, lean_object* v___x_1522_, lean_object* v_val_1523_, lean_object* v_as_1524_, lean_object* v_sz_1525_, lean_object* v_i_1526_, lean_object* v_b_1527_, lean_object* v___y_1528_){
_start:
{
uint8_t v_val_37024__boxed_1529_; size_t v_sz_boxed_1530_; size_t v_i_boxed_1531_; lean_object* v_res_1532_; 
v_val_37024__boxed_1529_ = lean_unbox(v_val_1523_);
v_sz_boxed_1530_ = lean_unbox_usize(v_sz_1525_);
lean_dec(v_sz_1525_);
v_i_boxed_1531_ = lean_unbox_usize(v_i_1526_);
lean_dec(v_i_1526_);
v_res_1532_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4_spec__6(v_init_1519_, v___x_1520_, v___x_1521_, v___x_1522_, v_val_37024__boxed_1529_, v_as_1524_, v_sz_boxed_1530_, v_i_boxed_1531_, v_b_1527_);
lean_dec_ref(v_as_1524_);
lean_dec(v___x_1521_);
lean_dec_ref(v_init_1519_);
return v_res_1532_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4___boxed(lean_object* v_init_1533_, lean_object* v___x_1534_, lean_object* v___x_1535_, lean_object* v___x_1536_, lean_object* v_val_1537_, lean_object* v_n_1538_, lean_object* v_b_1539_, lean_object* v___y_1540_){
_start:
{
uint8_t v_val_37040__boxed_1541_; lean_object* v_res_1542_; 
v_val_37040__boxed_1541_ = lean_unbox(v_val_1537_);
v_res_1542_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1533_, v___x_1534_, v___x_1535_, v___x_1536_, v_val_37040__boxed_1541_, v_n_1538_, v_b_1539_);
lean_dec_ref(v_n_1538_);
lean_dec(v___x_1535_);
lean_dec_ref(v_init_1533_);
return v_res_1542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(lean_object* v___x_1543_, lean_object* v___x_1544_, lean_object* v___x_1545_, uint8_t v_val_1546_, lean_object* v_as_1547_, size_t v_sz_1548_, size_t v_i_1549_, lean_object* v_b_1550_){
_start:
{
uint8_t v___x_1552_; 
v___x_1552_ = lean_usize_dec_lt(v_i_1549_, v_sz_1548_);
if (v___x_1552_ == 0)
{
lean_dec_ref(v___x_1545_);
lean_dec_ref(v___x_1543_);
return v_b_1550_;
}
else
{
lean_object* v_snd_1553_; lean_object* v___x_1555_; uint8_t v_isShared_1556_; uint8_t v_isSharedCheck_1571_; 
v_snd_1553_ = lean_ctor_get(v_b_1550_, 1);
v_isSharedCheck_1571_ = !lean_is_exclusive(v_b_1550_);
if (v_isSharedCheck_1571_ == 0)
{
lean_object* v_unused_1572_; 
v_unused_1572_ = lean_ctor_get(v_b_1550_, 0);
lean_dec(v_unused_1572_);
v___x_1555_ = v_b_1550_;
v_isShared_1556_ = v_isSharedCheck_1571_;
goto v_resetjp_1554_;
}
else
{
lean_inc(v_snd_1553_);
lean_dec(v_b_1550_);
v___x_1555_ = lean_box(0);
v_isShared_1556_ = v_isSharedCheck_1571_;
goto v_resetjp_1554_;
}
v_resetjp_1554_:
{
lean_object* v_a_1557_; lean_object* v_msg_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1566_; 
v_a_1557_ = lean_array_uget_borrowed(v_as_1547_, v_i_1549_);
v_msg_1558_ = lean_ctor_get(v_a_1557_, 1);
v___x_1559_ = lean_box(0);
lean_inc_ref(v___x_1543_);
v___x_1560_ = l_Lean_FileMap_toPosition(v___x_1543_, v___x_1544_);
v___x_1561_ = 0;
v___x_1562_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1558_);
lean_inc_ref(v___x_1545_);
v___x_1563_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1563_, 0, v___x_1545_);
lean_ctor_set(v___x_1563_, 1, v___x_1560_);
lean_ctor_set(v___x_1563_, 2, v___x_1559_);
lean_ctor_set(v___x_1563_, 3, v___x_1562_);
lean_ctor_set(v___x_1563_, 4, v_msg_1558_);
lean_ctor_set_uint8(v___x_1563_, sizeof(void*)*5, v_val_1546_);
lean_ctor_set_uint8(v___x_1563_, sizeof(void*)*5 + 1, v___x_1561_);
lean_ctor_set_uint8(v___x_1563_, sizeof(void*)*5 + 2, v_val_1546_);
v___x_1564_ = l_Lean_MessageLog_add(v___x_1563_, v_snd_1553_);
if (v_isShared_1556_ == 0)
{
lean_ctor_set(v___x_1555_, 1, v___x_1564_);
lean_ctor_set(v___x_1555_, 0, v___x_1559_);
v___x_1566_ = v___x_1555_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v___x_1559_);
lean_ctor_set(v_reuseFailAlloc_1570_, 1, v___x_1564_);
v___x_1566_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
size_t v___x_1567_; size_t v___x_1568_; 
v___x_1567_ = ((size_t)1ULL);
v___x_1568_ = lean_usize_add(v_i_1549_, v___x_1567_);
v_i_1549_ = v___x_1568_;
v_b_1550_ = v___x_1566_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9___boxed(lean_object* v___x_1573_, lean_object* v___x_1574_, lean_object* v___x_1575_, lean_object* v_val_1576_, lean_object* v_as_1577_, lean_object* v_sz_1578_, lean_object* v_i_1579_, lean_object* v_b_1580_, lean_object* v___y_1581_){
_start:
{
uint8_t v_val_37122__boxed_1582_; size_t v_sz_boxed_1583_; size_t v_i_boxed_1584_; lean_object* v_res_1585_; 
v_val_37122__boxed_1582_ = lean_unbox(v_val_1576_);
v_sz_boxed_1583_ = lean_unbox_usize(v_sz_1578_);
lean_dec(v_sz_1578_);
v_i_boxed_1584_ = lean_unbox_usize(v_i_1579_);
lean_dec(v_i_1579_);
v_res_1585_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(v___x_1573_, v___x_1574_, v___x_1575_, v_val_37122__boxed_1582_, v_as_1577_, v_sz_boxed_1583_, v_i_boxed_1584_, v_b_1580_);
lean_dec_ref(v_as_1577_);
lean_dec(v___x_1574_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(lean_object* v___x_1586_, lean_object* v___x_1587_, lean_object* v___x_1588_, uint8_t v_val_1589_, lean_object* v_as_1590_, size_t v_sz_1591_, size_t v_i_1592_, lean_object* v_b_1593_){
_start:
{
uint8_t v___x_1595_; 
v___x_1595_ = lean_usize_dec_lt(v_i_1592_, v_sz_1591_);
if (v___x_1595_ == 0)
{
lean_dec_ref(v___x_1588_);
lean_dec_ref(v___x_1586_);
return v_b_1593_;
}
else
{
lean_object* v_snd_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1614_; 
v_snd_1596_ = lean_ctor_get(v_b_1593_, 1);
v_isSharedCheck_1614_ = !lean_is_exclusive(v_b_1593_);
if (v_isSharedCheck_1614_ == 0)
{
lean_object* v_unused_1615_; 
v_unused_1615_ = lean_ctor_get(v_b_1593_, 0);
lean_dec(v_unused_1615_);
v___x_1598_ = v_b_1593_;
v_isShared_1599_ = v_isSharedCheck_1614_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_snd_1596_);
lean_dec(v_b_1593_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1614_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v_a_1600_; lean_object* v_msg_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; uint8_t v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1609_; 
v_a_1600_ = lean_array_uget_borrowed(v_as_1590_, v_i_1592_);
v_msg_1601_ = lean_ctor_get(v_a_1600_, 1);
v___x_1602_ = lean_box(0);
lean_inc_ref(v___x_1586_);
v___x_1603_ = l_Lean_FileMap_toPosition(v___x_1586_, v___x_1587_);
v___x_1604_ = 0;
v___x_1605_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
lean_inc_ref(v_msg_1601_);
lean_inc_ref(v___x_1588_);
v___x_1606_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1606_, 0, v___x_1588_);
lean_ctor_set(v___x_1606_, 1, v___x_1603_);
lean_ctor_set(v___x_1606_, 2, v___x_1602_);
lean_ctor_set(v___x_1606_, 3, v___x_1605_);
lean_ctor_set(v___x_1606_, 4, v_msg_1601_);
lean_ctor_set_uint8(v___x_1606_, sizeof(void*)*5, v_val_1589_);
lean_ctor_set_uint8(v___x_1606_, sizeof(void*)*5 + 1, v___x_1604_);
lean_ctor_set_uint8(v___x_1606_, sizeof(void*)*5 + 2, v_val_1589_);
v___x_1607_ = l_Lean_MessageLog_add(v___x_1606_, v_snd_1596_);
if (v_isShared_1599_ == 0)
{
lean_ctor_set(v___x_1598_, 1, v___x_1607_);
lean_ctor_set(v___x_1598_, 0, v___x_1602_);
v___x_1609_ = v___x_1598_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1613_; 
v_reuseFailAlloc_1613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1613_, 0, v___x_1602_);
lean_ctor_set(v_reuseFailAlloc_1613_, 1, v___x_1607_);
v___x_1609_ = v_reuseFailAlloc_1613_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
size_t v___x_1610_; size_t v___x_1611_; lean_object* v___x_1612_; 
v___x_1610_ = ((size_t)1ULL);
v___x_1611_ = lean_usize_add(v_i_1592_, v___x_1610_);
v___x_1612_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5_spec__9(v___x_1586_, v___x_1587_, v___x_1588_, v_val_1589_, v_as_1590_, v_sz_1591_, v___x_1611_, v___x_1609_);
return v___x_1612_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5___boxed(lean_object* v___x_1616_, lean_object* v___x_1617_, lean_object* v___x_1618_, lean_object* v_val_1619_, lean_object* v_as_1620_, lean_object* v_sz_1621_, lean_object* v_i_1622_, lean_object* v_b_1623_, lean_object* v___y_1624_){
_start:
{
uint8_t v_val_37174__boxed_1625_; size_t v_sz_boxed_1626_; size_t v_i_boxed_1627_; lean_object* v_res_1628_; 
v_val_37174__boxed_1625_ = lean_unbox(v_val_1619_);
v_sz_boxed_1626_ = lean_unbox_usize(v_sz_1621_);
lean_dec(v_sz_1621_);
v_i_boxed_1627_ = lean_unbox_usize(v_i_1622_);
lean_dec(v_i_1622_);
v_res_1628_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(v___x_1616_, v___x_1617_, v___x_1618_, v_val_37174__boxed_1625_, v_as_1620_, v_sz_boxed_1626_, v_i_boxed_1627_, v_b_1623_);
lean_dec_ref(v_as_1620_);
lean_dec(v___x_1617_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(lean_object* v___x_1629_, lean_object* v___x_1630_, lean_object* v___x_1631_, uint8_t v_val_1632_, lean_object* v_t_1633_, lean_object* v_init_1634_){
_start:
{
lean_object* v_root_1636_; lean_object* v_tail_1637_; lean_object* v___x_1638_; 
v_root_1636_ = lean_ctor_get(v_t_1633_, 0);
v_tail_1637_ = lean_ctor_get(v_t_1633_, 1);
lean_inc_ref(v___x_1631_);
lean_inc_ref(v___x_1629_);
lean_inc_ref(v_init_1634_);
v___x_1638_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__4(v_init_1634_, v___x_1629_, v___x_1630_, v___x_1631_, v_val_1632_, v_root_1636_, v_init_1634_);
lean_dec_ref(v_init_1634_);
if (lean_obj_tag(v___x_1638_) == 0)
{
lean_object* v_a_1639_; 
lean_dec_ref(v___x_1631_);
lean_dec_ref(v___x_1629_);
v_a_1639_ = lean_ctor_get(v___x_1638_, 0);
lean_inc(v_a_1639_);
lean_dec_ref_known(v___x_1638_, 1);
return v_a_1639_;
}
else
{
lean_object* v_a_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; size_t v_sz_1643_; size_t v___x_1644_; lean_object* v___x_1645_; lean_object* v_fst_1646_; 
v_a_1640_ = lean_ctor_get(v___x_1638_, 0);
lean_inc(v_a_1640_);
lean_dec_ref_known(v___x_1638_, 1);
v___x_1641_ = lean_box(0);
v___x_1642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1641_);
lean_ctor_set(v___x_1642_, 1, v_a_1640_);
v_sz_1643_ = lean_array_size(v_tail_1637_);
v___x_1644_ = ((size_t)0ULL);
v___x_1645_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4_spec__5(v___x_1629_, v___x_1630_, v___x_1631_, v_val_1632_, v_tail_1637_, v_sz_1643_, v___x_1644_, v___x_1642_);
v_fst_1646_ = lean_ctor_get(v___x_1645_, 0);
if (lean_obj_tag(v_fst_1646_) == 0)
{
lean_object* v_snd_1647_; 
v_snd_1647_ = lean_ctor_get(v___x_1645_, 1);
lean_inc(v_snd_1647_);
lean_dec_ref(v___x_1645_);
return v_snd_1647_;
}
else
{
lean_object* v_val_1648_; 
lean_inc_ref(v_fst_1646_);
lean_dec_ref(v___x_1645_);
v_val_1648_ = lean_ctor_get(v_fst_1646_, 0);
lean_inc(v_val_1648_);
lean_dec_ref_known(v_fst_1646_, 1);
return v_val_1648_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4___boxed(lean_object* v___x_1649_, lean_object* v___x_1650_, lean_object* v___x_1651_, lean_object* v_val_1652_, lean_object* v_t_1653_, lean_object* v_init_1654_, lean_object* v___y_1655_){
_start:
{
uint8_t v_val_37225__boxed_1656_; lean_object* v_res_1657_; 
v_val_37225__boxed_1656_ = lean_unbox(v_val_1652_);
v_res_1657_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(v___x_1649_, v___x_1650_, v___x_1651_, v_val_37225__boxed_1656_, v_t_1653_, v_init_1654_);
lean_dec_ref(v_t_1653_);
lean_dec(v___x_1650_);
return v_res_1657_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0(void){
_start:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1658_ = lean_unsigned_to_nat(1u);
v___x_1659_ = l_Lean_firstFrontendMacroScope;
v___x_1660_ = lean_nat_add(v___x_1659_, v___x_1658_);
return v___x_1660_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4(void){
_start:
{
lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1667_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_1668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1667_);
return v___x_1668_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5(void){
_start:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1669_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4);
v___x_1670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1670_, 0, v___x_1669_);
lean_ctor_set(v___x_1670_, 1, v___x_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3(lean_object* v_a_1671_, lean_object* v_opts_1672_, lean_object* v___x_1673_, lean_object* v___x_1674_, lean_object* v___x_1675_, size_t v___x_1676_, uint8_t v___x_1677_, lean_object* v_env_1678_, lean_object* v___x_1679_, lean_object* v___x_1680_, lean_object* v_pos_1681_, uint8_t v_val_1682_, lean_object* v___x_1683_, lean_object* v___x_1684_, lean_object* v___x_1685_, lean_object* v___x_1686_, lean_object* v___x_1687_, uint8_t v___x_1688_, lean_object* v_x_1689_){
_start:
{
lean_object* v_toProcessingContext_1691_; lean_object* v_fileName_1692_; lean_object* v_fileMap_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; uint16_t v___x_1698_; uint8_t v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v_fileName_1718_; lean_object* v_fileMap_1719_; lean_object* v_currNamespace_1720_; lean_object* v_openDecls_1721_; lean_object* v_initHeartbeats_1722_; lean_object* v_maxHeartbeats_1723_; lean_object* v_quotContext_1724_; lean_object* v_currMacroScope_1725_; lean_object* v_cancelTk_x3f_1726_; lean_object* v_inheritedTraceOptions_1727_; lean_object* v_currRecDepth_1728_; lean_object* v_ref_1729_; uint8_t v_suppressElabErrors_1730_; uint8_t v_checkDeprecated_1731_; uint8_t v_isRecordingDeps_1732_; lean_object* v___x_1749_; lean_object* v___x_1750_; uint8_t v___y_1752_; lean_object* v_env_1773_; uint8_t v___x_1774_; uint16_t v___x_1775_; uint16_t v___x_1776_; uint16_t v___x_1777_; uint8_t v___x_1778_; 
v_toProcessingContext_1691_ = lean_ctor_get(v_a_1671_, 0);
v_fileName_1692_ = lean_ctor_get(v_toProcessingContext_1691_, 1);
v_fileMap_1693_ = lean_ctor_get(v_toProcessingContext_1691_, 2);
v___x_1694_ = lean_box(0);
v___x_1695_ = l_Lean_Core_getMaxHeartbeats(v_opts_1672_);
v___x_1696_ = l_Lean_firstFrontendMacroScope;
v___x_1697_ = lean_box(0);
v___x_1698_ = l_Lean_OptionFlags_ofOptions(v_opts_1672_);
v___x_1699_ = 0;
v___x_1700_ = lean_unsigned_to_nat(1u);
v___x_1701_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_1702_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
lean_inc(v___x_1673_);
v___x_1703_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1673_);
lean_ctor_set(v___x_1703_, 1, v___x_1700_);
lean_ctor_set(v___x_1703_, 2, v___x_1694_);
v___x_1704_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__4);
v___x_1705_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__5);
v___x_1706_ = lean_mk_empty_array_with_capacity(v___x_1674_);
v___x_1707_ = l_Lean_Options_empty;
lean_inc_n(v___x_1674_, 5);
lean_inc_ref_n(v___x_1706_, 5);
v___x_1708_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1706_);
lean_ctor_set(v___x_1708_, 1, v___x_1707_);
lean_ctor_set(v___x_1708_, 2, v___x_1706_);
lean_ctor_set(v___x_1708_, 3, v___x_1674_);
lean_ctor_set(v___x_1708_, 4, v___x_1674_);
lean_ctor_set(v___x_1708_, 5, v___x_1674_);
lean_ctor_set(v___x_1708_, 6, v___x_1706_);
lean_ctor_set(v___x_1708_, 7, v___x_1706_);
v___x_1709_ = lean_mk_empty_array_with_capacity(v___x_1675_);
lean_inc_ref(v___x_1709_);
v___x_1710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
v___x_1711_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1711_, 0, v___x_1710_);
lean_ctor_set(v___x_1711_, 1, v___x_1709_);
lean_ctor_set(v___x_1711_, 2, v___x_1674_);
lean_ctor_set(v___x_1711_, 3, v___x_1674_);
lean_ctor_set_usize(v___x_1711_, 4, v___x_1676_);
v___x_1712_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_1711_, 2);
v___x_1713_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1711_);
lean_ctor_set(v___x_1713_, 1, v___x_1711_);
lean_ctor_set(v___x_1713_, 2, v___x_1712_);
v___x_1714_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1714_, 0, v___x_1704_);
lean_ctor_set(v___x_1714_, 1, v___x_1704_);
lean_ctor_set(v___x_1714_, 2, v___x_1711_);
lean_ctor_set_uint8(v___x_1714_, sizeof(void*)*3, v___x_1677_);
lean_inc_ref(v___x_1679_);
v___x_1715_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1715_, 0, v_env_1678_);
lean_ctor_set(v___x_1715_, 1, v___x_1701_);
lean_ctor_set(v___x_1715_, 2, v___x_1702_);
lean_ctor_set(v___x_1715_, 3, v___x_1703_);
lean_ctor_set(v___x_1715_, 4, v___x_1679_);
lean_ctor_set(v___x_1715_, 5, v___x_1705_);
lean_ctor_set(v___x_1715_, 6, v___x_1708_);
lean_ctor_set(v___x_1715_, 7, v___x_1713_);
lean_ctor_set(v___x_1715_, 8, v___x_1714_);
lean_ctor_set(v___x_1715_, 9, v___x_1706_);
v___x_1716_ = lean_st_mk_ref(v___x_1715_);
v___x_1749_ = lean_st_ref_get(v___x_1686_);
v___x_1750_ = lean_st_ref_get(v___x_1716_);
v_env_1773_ = lean_ctor_get(v___x_1750_, 0);
lean_inc_ref(v_env_1773_);
lean_dec(v___x_1750_);
v___x_1774_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1773_);
lean_dec_ref(v_env_1773_);
v___x_1775_ = 512;
v___x_1776_ = lean_uint16_land(v___x_1698_, v___x_1775_);
v___x_1777_ = 0;
v___x_1778_ = lean_uint16_dec_eq(v___x_1776_, v___x_1777_);
if (v___x_1778_ == 0)
{
if (v___x_1774_ == 0)
{
v___y_1752_ = v___x_1688_;
goto v___jp_1751_;
}
else
{
lean_inc(v___x_1674_);
lean_inc(v___x_1673_);
lean_inc_ref(v_fileMap_1693_);
lean_inc_ref(v_fileName_1692_);
v_fileName_1718_ = v_fileName_1692_;
v_fileMap_1719_ = v_fileMap_1693_;
v_currNamespace_1720_ = v___x_1673_;
v_openDecls_1721_ = v___x_1694_;
v_initHeartbeats_1722_ = v___x_1674_;
v_maxHeartbeats_1723_ = v___x_1695_;
v_quotContext_1724_ = v___x_1673_;
v_currMacroScope_1725_ = v___x_1696_;
v_cancelTk_x3f_1726_ = v___x_1687_;
v_inheritedTraceOptions_1727_ = v___x_1749_;
v_currRecDepth_1728_ = v___x_1674_;
v_ref_1729_ = v___x_1697_;
v_suppressElabErrors_1730_ = v_val_1682_;
v_checkDeprecated_1731_ = v___x_1699_;
v_isRecordingDeps_1732_ = v_val_1682_;
goto v___jp_1717_;
}
}
else
{
if (v___x_1774_ == 0)
{
lean_inc(v___x_1674_);
lean_inc(v___x_1673_);
lean_inc_ref(v_fileMap_1693_);
lean_inc_ref(v_fileName_1692_);
v_fileName_1718_ = v_fileName_1692_;
v_fileMap_1719_ = v_fileMap_1693_;
v_currNamespace_1720_ = v___x_1673_;
v_openDecls_1721_ = v___x_1694_;
v_initHeartbeats_1722_ = v___x_1674_;
v_maxHeartbeats_1723_ = v___x_1695_;
v_quotContext_1724_ = v___x_1673_;
v_currMacroScope_1725_ = v___x_1696_;
v_cancelTk_x3f_1726_ = v___x_1687_;
v_inheritedTraceOptions_1727_ = v___x_1749_;
v_currRecDepth_1728_ = v___x_1674_;
v_ref_1729_ = v___x_1697_;
v_suppressElabErrors_1730_ = v_val_1682_;
v_checkDeprecated_1731_ = v___x_1699_;
v_isRecordingDeps_1732_ = v_val_1682_;
goto v___jp_1717_;
}
else
{
v___y_1752_ = v_val_1682_;
goto v___jp_1751_;
}
}
v___jp_1717_:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1733_ = l_Lean_maxRecDepth;
v___x_1734_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__3(v_opts_1672_, v___x_1733_);
lean_inc(v_currMacroScope_1725_);
lean_inc(v_openDecls_1721_);
v___x_1735_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1735_, 0, v_fileName_1718_);
lean_ctor_set(v___x_1735_, 1, v_fileMap_1719_);
lean_ctor_set(v___x_1735_, 2, v_opts_1672_);
lean_ctor_set(v___x_1735_, 3, v___x_1734_);
lean_ctor_set(v___x_1735_, 4, v_currNamespace_1720_);
lean_ctor_set(v___x_1735_, 5, v_openDecls_1721_);
lean_ctor_set(v___x_1735_, 6, v_initHeartbeats_1722_);
lean_ctor_set(v___x_1735_, 7, v_maxHeartbeats_1723_);
lean_ctor_set(v___x_1735_, 8, v_quotContext_1724_);
lean_ctor_set(v___x_1735_, 9, v_currMacroScope_1725_);
lean_ctor_set(v___x_1735_, 10, v_cancelTk_x3f_1726_);
lean_ctor_set(v___x_1735_, 11, v_inheritedTraceOptions_1727_);
lean_inc(v_ref_1729_);
v___x_1736_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1736_, 0, v___x_1735_);
lean_ctor_set(v___x_1736_, 1, v_currRecDepth_1728_);
lean_ctor_set(v___x_1736_, 2, v_ref_1729_);
lean_ctor_set_uint16(v___x_1736_, sizeof(void*)*3, v___x_1698_);
lean_ctor_set_uint8(v___x_1736_, sizeof(void*)*3 + 2, v_suppressElabErrors_1730_);
lean_ctor_set_uint8(v___x_1736_, sizeof(void*)*3 + 3, v_checkDeprecated_1731_);
lean_ctor_set_uint8(v___x_1736_, sizeof(void*)*3 + 4, v_isRecordingDeps_1732_);
v___x_1737_ = l_Lean_Language_SnapshotTree_trace(v___x_1680_, v___x_1736_, v___x_1716_);
lean_dec_ref_known(v___x_1736_, 3);
if (lean_obj_tag(v___x_1737_) == 0)
{
lean_object* v___x_1738_; lean_object* v_traceState_1739_; lean_object* v_traces_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; 
lean_dec_ref_known(v___x_1737_, 1);
lean_dec_ref(v___x_1685_);
v___x_1738_ = lean_st_ref_get(v___x_1716_);
lean_dec(v___x_1716_);
v_traceState_1739_ = lean_ctor_get(v___x_1738_, 4);
lean_inc_ref(v_traceState_1739_);
lean_dec(v___x_1738_);
v_traces_1740_ = lean_ctor_get(v_traceState_1739_, 0);
lean_inc_ref(v_traces_1740_);
lean_dec_ref(v_traceState_1739_);
v___x_1741_ = l_Lean_MessageLog_empty;
lean_inc_ref(v_fileName_1692_);
lean_inc_ref(v_fileMap_1693_);
v___x_1742_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__4(v_fileMap_1693_, v_pos_1681_, v_fileName_1692_, v_val_1682_, v_traces_1740_, v___x_1741_);
lean_dec_ref(v_traces_1740_);
v___x_1743_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v___x_1742_);
v___x_1744_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1744_, 0, v___x_1683_);
lean_ctor_set(v___x_1744_, 1, v___x_1743_);
lean_ctor_set(v___x_1744_, 2, v___x_1684_);
lean_ctor_set(v___x_1744_, 3, v___x_1679_);
lean_ctor_set_uint8(v___x_1744_, sizeof(void*)*4, v_val_1682_);
v___x_1745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1744_);
lean_ctor_set(v___x_1745_, 1, v___x_1706_);
v___x_1746_ = lean_task_pure(v___x_1745_);
return v___x_1746_;
}
else
{
lean_object* v___x_1747_; lean_object* v___x_1748_; 
lean_dec_ref_known(v___x_1737_, 1);
lean_dec(v___x_1716_);
lean_dec(v___x_1684_);
lean_dec_ref(v___x_1683_);
lean_dec_ref(v___x_1679_);
v___x_1747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1685_);
lean_ctor_set(v___x_1747_, 1, v___x_1706_);
v___x_1748_ = lean_task_pure(v___x_1747_);
return v___x_1748_;
}
}
v___jp_1751_:
{
lean_object* v___x_1753_; lean_object* v_env_1754_; lean_object* v_nextMacroScope_1755_; lean_object* v_ngen_1756_; lean_object* v_auxDeclNGen_1757_; lean_object* v_traceState_1758_; lean_object* v_recordedDeps_1759_; lean_object* v_messages_1760_; lean_object* v_infoState_1761_; lean_object* v_snapshotTasks_1762_; lean_object* v___x_1764_; uint8_t v_isShared_1765_; uint8_t v_isSharedCheck_1771_; 
v___x_1753_ = lean_st_ref_take(v___x_1716_);
v_env_1754_ = lean_ctor_get(v___x_1753_, 0);
v_nextMacroScope_1755_ = lean_ctor_get(v___x_1753_, 1);
v_ngen_1756_ = lean_ctor_get(v___x_1753_, 2);
v_auxDeclNGen_1757_ = lean_ctor_get(v___x_1753_, 3);
v_traceState_1758_ = lean_ctor_get(v___x_1753_, 4);
v_recordedDeps_1759_ = lean_ctor_get(v___x_1753_, 6);
v_messages_1760_ = lean_ctor_get(v___x_1753_, 7);
v_infoState_1761_ = lean_ctor_get(v___x_1753_, 8);
v_snapshotTasks_1762_ = lean_ctor_get(v___x_1753_, 9);
v_isSharedCheck_1771_ = !lean_is_exclusive(v___x_1753_);
if (v_isSharedCheck_1771_ == 0)
{
lean_object* v_unused_1772_; 
v_unused_1772_ = lean_ctor_get(v___x_1753_, 5);
lean_dec(v_unused_1772_);
v___x_1764_ = v___x_1753_;
v_isShared_1765_ = v_isSharedCheck_1771_;
goto v_resetjp_1763_;
}
else
{
lean_inc(v_snapshotTasks_1762_);
lean_inc(v_infoState_1761_);
lean_inc(v_messages_1760_);
lean_inc(v_recordedDeps_1759_);
lean_inc(v_traceState_1758_);
lean_inc(v_auxDeclNGen_1757_);
lean_inc(v_ngen_1756_);
lean_inc(v_nextMacroScope_1755_);
lean_inc(v_env_1754_);
lean_dec(v___x_1753_);
v___x_1764_ = lean_box(0);
v_isShared_1765_ = v_isSharedCheck_1771_;
goto v_resetjp_1763_;
}
v_resetjp_1763_:
{
lean_object* v___x_1766_; lean_object* v___x_1768_; 
v___x_1766_ = l_Lean_Kernel_enableDiag(v_env_1754_, v___y_1752_);
if (v_isShared_1765_ == 0)
{
lean_ctor_set(v___x_1764_, 5, v___x_1705_);
lean_ctor_set(v___x_1764_, 0, v___x_1766_);
v___x_1768_ = v___x_1764_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v___x_1766_);
lean_ctor_set(v_reuseFailAlloc_1770_, 1, v_nextMacroScope_1755_);
lean_ctor_set(v_reuseFailAlloc_1770_, 2, v_ngen_1756_);
lean_ctor_set(v_reuseFailAlloc_1770_, 3, v_auxDeclNGen_1757_);
lean_ctor_set(v_reuseFailAlloc_1770_, 4, v_traceState_1758_);
lean_ctor_set(v_reuseFailAlloc_1770_, 5, v___x_1705_);
lean_ctor_set(v_reuseFailAlloc_1770_, 6, v_recordedDeps_1759_);
lean_ctor_set(v_reuseFailAlloc_1770_, 7, v_messages_1760_);
lean_ctor_set(v_reuseFailAlloc_1770_, 8, v_infoState_1761_);
lean_ctor_set(v_reuseFailAlloc_1770_, 9, v_snapshotTasks_1762_);
v___x_1768_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
lean_object* v___x_1769_; 
v___x_1769_ = lean_st_ref_put(v___x_1716_, v___x_1768_);
lean_inc(v___x_1674_);
lean_inc(v___x_1673_);
lean_inc_ref(v_fileMap_1693_);
lean_inc_ref(v_fileName_1692_);
v_fileName_1718_ = v_fileName_1692_;
v_fileMap_1719_ = v_fileMap_1693_;
v_currNamespace_1720_ = v___x_1673_;
v_openDecls_1721_ = v___x_1694_;
v_initHeartbeats_1722_ = v___x_1674_;
v_maxHeartbeats_1723_ = v___x_1695_;
v_quotContext_1724_ = v___x_1673_;
v_currMacroScope_1725_ = v___x_1696_;
v_cancelTk_x3f_1726_ = v___x_1687_;
v_inheritedTraceOptions_1727_ = v___x_1749_;
v_currRecDepth_1728_ = v___x_1674_;
v_ref_1729_ = v___x_1697_;
v_suppressElabErrors_1730_ = v_val_1682_;
v_checkDeprecated_1731_ = v___x_1699_;
v_isRecordingDeps_1732_ = v_val_1682_;
goto v___jp_1717_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed(lean_object** _args){
lean_object* v_a_1779_ = _args[0];
lean_object* v_opts_1780_ = _args[1];
lean_object* v___x_1781_ = _args[2];
lean_object* v___x_1782_ = _args[3];
lean_object* v___x_1783_ = _args[4];
lean_object* v___x_1784_ = _args[5];
lean_object* v___x_1785_ = _args[6];
lean_object* v_env_1786_ = _args[7];
lean_object* v___x_1787_ = _args[8];
lean_object* v___x_1788_ = _args[9];
lean_object* v_pos_1789_ = _args[10];
lean_object* v_val_1790_ = _args[11];
lean_object* v___x_1791_ = _args[12];
lean_object* v___x_1792_ = _args[13];
lean_object* v___x_1793_ = _args[14];
lean_object* v___x_1794_ = _args[15];
lean_object* v___x_1795_ = _args[16];
lean_object* v___x_1796_ = _args[17];
lean_object* v_x_1797_ = _args[18];
lean_object* v___y_1798_ = _args[19];
_start:
{
size_t v___x_37285__boxed_1799_; uint8_t v___x_37286__boxed_1800_; uint8_t v_val_37289__boxed_1801_; uint8_t v___x_37295__boxed_1802_; lean_object* v_res_1803_; 
v___x_37285__boxed_1799_ = lean_unbox_usize(v___x_1784_);
lean_dec(v___x_1784_);
v___x_37286__boxed_1800_ = lean_unbox(v___x_1785_);
v_val_37289__boxed_1801_ = lean_unbox(v_val_1790_);
v___x_37295__boxed_1802_ = lean_unbox(v___x_1796_);
v_res_1803_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3(v_a_1779_, v_opts_1780_, v___x_1781_, v___x_1782_, v___x_1783_, v___x_37285__boxed_1799_, v___x_37286__boxed_1800_, v_env_1786_, v___x_1787_, v___x_1788_, v_pos_1789_, v_val_37289__boxed_1801_, v___x_1791_, v___x_1792_, v___x_1793_, v___x_1794_, v___x_1795_, v___x_37295__boxed_1802_, v_x_1797_);
lean_dec(v___x_1794_);
lean_dec(v_pos_1789_);
lean_dec(v___x_1783_);
lean_dec_ref(v_a_1779_);
return v_res_1803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2(lean_object* v_a_1804_, lean_object* v___x_1805_, lean_object* v_parserState_1806_, lean_object* v_x_1807_){
_start:
{
lean_object* v_toProcessingContext_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v_toProcessingContext_1808_ = lean_ctor_get(v_a_1804_, 0);
v___x_1809_ = l_Lean_MessageLog_empty;
lean_inc_ref(v_toProcessingContext_1808_);
v___x_1810_ = l_Lean_Parser_parseCommand(v_toProcessingContext_1808_, v___x_1805_, v_parserState_1806_, v___x_1809_);
return v___x_1810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2___boxed(lean_object* v_a_1811_, lean_object* v___x_1812_, lean_object* v_parserState_1813_, lean_object* v_x_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2(v_a_1811_, v___x_1812_, v_parserState_1813_, v_x_1814_);
lean_dec_ref(v_a_1811_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(lean_object* v_as_1817_, size_t v_i_1818_, size_t v_stop_1819_, lean_object* v_b_1820_){
_start:
{
uint8_t v___x_1822_; 
v___x_1822_ = lean_usize_dec_eq(v_i_1818_, v_stop_1819_);
if (v___x_1822_ == 0)
{
lean_object* v___f_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; size_t v___x_1826_; size_t v___x_1827_; 
v___f_1823_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___closed__0));
v___x_1824_ = lean_array_uget_borrowed(v_as_1817_, v_i_1818_);
lean_inc(v___x_1824_);
v___x_1825_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___f_1823_, v___x_1824_);
v___x_1826_ = ((size_t)1ULL);
v___x_1827_ = lean_usize_add(v_i_1818_, v___x_1826_);
v_i_1818_ = v___x_1827_;
v_b_1820_ = v___x_1825_;
goto _start;
}
else
{
return v_b_1820_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg___boxed(lean_object* v_as_1829_, lean_object* v_i_1830_, lean_object* v_stop_1831_, lean_object* v_b_1832_, lean_object* v___y_1833_){
_start:
{
size_t v_i_boxed_1834_; size_t v_stop_boxed_1835_; lean_object* v_res_1836_; 
v_i_boxed_1834_ = lean_unbox_usize(v_i_1830_);
lean_dec(v_i_1830_);
v_stop_boxed_1835_ = lean_unbox_usize(v_stop_1831_);
lean_dec(v_stop_1831_);
v_res_1836_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_as_1829_, v_i_boxed_1834_, v_stop_boxed_1835_, v_b_1832_);
lean_dec_ref(v_as_1829_);
return v_res_1836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0___boxed(lean_object* v_oldResult_1837_, lean_object* v_stx_1838_, lean_object* v_revCmds_1839_, lean_object* v_newParserState_1840_, lean_object* v_val_1841_, lean_object* v_sync_1842_, lean_object* v_val_1843_, lean_object* v_a_1844_, lean_object* v_oldNext_1845_, lean_object* v___y_1846_){
_start:
{
uint8_t v_sync_boxed_1847_; lean_object* v_res_1848_; 
v_sync_boxed_1847_ = lean_unbox(v_sync_1842_);
v_res_1848_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0(v_oldResult_1837_, v_stx_1838_, v_revCmds_1839_, v_newParserState_1840_, v_val_1841_, v_sync_boxed_1847_, v_val_1843_, v_a_1844_, v_oldNext_1845_);
lean_dec_ref(v_a_1844_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1(lean_object* v_val_1849_, lean_object* v_stx_1850_, lean_object* v_revCmds_1851_, lean_object* v_newParserState_1852_, lean_object* v_val_1853_, uint8_t v_sync_1854_, lean_object* v_val_1855_, lean_object* v_a_1856_, lean_object* v_oldResult_1857_){
_start:
{
lean_object* v_task_1859_; lean_object* v___x_1860_; lean_object* v___f_1861_; lean_object* v___x_1862_; uint8_t v___x_1863_; lean_object* v___x_1864_; 
v_task_1859_ = lean_ctor_get(v_val_1849_, 3);
lean_inc_ref(v_task_1859_);
lean_dec_ref(v_val_1849_);
v___x_1860_ = lean_box(v_sync_1854_);
lean_inc_ref(v_a_1856_);
v___f_1861_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0___boxed), 10, 8);
lean_closure_set(v___f_1861_, 0, v_oldResult_1857_);
lean_closure_set(v___f_1861_, 1, v_stx_1850_);
lean_closure_set(v___f_1861_, 2, v_revCmds_1851_);
lean_closure_set(v___f_1861_, 3, v_newParserState_1852_);
lean_closure_set(v___f_1861_, 4, v_val_1853_);
lean_closure_set(v___f_1861_, 5, v___x_1860_);
lean_closure_set(v___f_1861_, 6, v_val_1855_);
lean_closure_set(v___f_1861_, 7, v_a_1856_);
v___x_1862_ = lean_unsigned_to_nat(0u);
v___x_1863_ = 1;
v___x_1864_ = l_BaseIO_chainTask___redArg(v_task_1859_, v___f_1861_, v___x_1862_, v___x_1863_);
return v___x_1864_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1___boxed(lean_object* v_val_1865_, lean_object* v_stx_1866_, lean_object* v_revCmds_1867_, lean_object* v_newParserState_1868_, lean_object* v_val_1869_, lean_object* v_sync_1870_, lean_object* v_val_1871_, lean_object* v_a_1872_, lean_object* v_oldResult_1873_, lean_object* v___y_1874_){
_start:
{
uint8_t v_sync_boxed_1875_; lean_object* v_res_1876_; 
v_sync_boxed_1875_ = lean_unbox(v_sync_1870_);
v_res_1876_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1(v_val_1865_, v_stx_1866_, v_revCmds_1867_, v_newParserState_1868_, v_val_1869_, v_sync_boxed_1875_, v_val_1871_, v_a_1872_, v_oldResult_1873_);
lean_dec_ref(v_a_1872_);
return v_res_1876_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2(void){
_start:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1884_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__1));
v___x_1885_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Language_Lean_setOption_spec__0___closed__1));
v___x_1886_ = l_Lean_Name_append(v___x_1885_, v___x_1884_);
return v___x_1886_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3(void){
_start:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1887_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree___closed__0);
v___x_1888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1888_, 0, v___x_1887_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(lean_object* v___x_1890_, lean_object* v_val_1891_, lean_object* v_fst_1892_, lean_object* v_revCmds_1893_, lean_object* v_fst_1894_, uint8_t v_val_1895_, lean_object* v_a_1896_, lean_object* v_snd_1897_, lean_object* v___x_1898_, uint8_t v___x_1899_, lean_object* v_fst_1900_, lean_object* v_val_1901_, lean_object* v_val_1902_, lean_object* v___x_1903_, lean_object* v___f_1904_, lean_object* v___f_1905_, lean_object* v___f_1906_, lean_object* v_pos_1907_, lean_object* v_cmdState_1908_, lean_object* v_val_1909_, lean_object* v___x_1910_, lean_object* v_opts_1911_, lean_object* v___x_1912_, lean_object* v_snd_1913_, lean_object* v_prom_1914_, lean_object* v_old_x3f_1915_, lean_object* v_parseCancelTk_1916_, lean_object* v_next_x3f_1917_){
_start:
{
lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v_snapshotTasks_1924_; lean_object* v___y_1925_; lean_object* v_traceTask_1926_; lean_object* v___y_1937_; lean_object* v___y_1938_; lean_object* v___y_1939_; lean_object* v___y_1940_; lean_object* v___y_1941_; lean_object* v___y_1942_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v___y_1951_; lean_object* v___y_1952_; lean_object* v___y_1953_; size_t v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v_env_1963_; lean_object* v_messages_1964_; lean_object* v_scopes_1965_; lean_object* v_infoState_1966_; lean_object* v_traceState_1967_; lean_object* v_snapshotTasks_1968_; lean_object* v_codeQualityEntryTasks_1969_; lean_object* v___y_1970_; lean_object* v___y_1971_; lean_object* v___y_1972_; lean_object* v___y_1973_; lean_object* v___y_1974_; lean_object* v___y_1975_; lean_object* v___y_1976_; lean_object* v_reportedCmdState_1977_; lean_object* v___y_2012_; lean_object* v___y_2013_; lean_object* v___y_2014_; lean_object* v___y_2015_; lean_object* v___y_2016_; lean_object* v___y_2017_; size_t v___y_2018_; lean_object* v___y_2019_; lean_object* v___y_2020_; lean_object* v___y_2021_; lean_object* v___y_2022_; lean_object* v___y_2023_; lean_object* v___y_2024_; lean_object* v___y_2025_; lean_object* v___y_2026_; lean_object* v___y_2027_; lean_object* v___y_2028_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2031_; lean_object* v___y_2032_; lean_object* v___y_2033_; lean_object* v_reportedCmdState_2034_; lean_object* v___y_2043_; lean_object* v___y_2044_; lean_object* v___y_2045_; lean_object* v___y_2046_; lean_object* v___y_2047_; lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v___y_2050_; size_t v___y_2051_; lean_object* v___y_2052_; lean_object* v___y_2053_; lean_object* v___y_2054_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; lean_object* v___y_2092_; 
if (lean_obj_tag(v_next_x3f_1917_) == 0)
{
lean_object* v___x_2145_; 
lean_dec_ref(v_parseCancelTk_1916_);
v___x_2145_ = lean_box(0);
v___y_2092_ = v___x_2145_;
goto v___jp_2091_;
}
else
{
lean_object* v_toProcessingContext_2146_; lean_object* v_val_2147_; lean_object* v_pos_2148_; lean_object* v_endPos_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v_toProcessingContext_2146_ = lean_ctor_get(v_a_1896_, 0);
v_val_2147_ = lean_ctor_get(v_next_x3f_1917_, 0);
v_pos_2148_ = lean_ctor_get(v_fst_1894_, 0);
v_endPos_2149_ = lean_ctor_get(v_toProcessingContext_2146_, 3);
v___x_2150_ = lean_box(0);
lean_inc(v_endPos_2149_);
lean_inc(v_pos_2148_);
v___x_2151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2151_, 0, v_pos_2148_);
lean_ctor_set(v___x_2151_, 1, v_endPos_2149_);
v___x_2152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2152_, 0, v___x_2151_);
v___x_2153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2153_, 0, v_parseCancelTk_1916_);
v___x_2154_ = l_IO_Promise_result_x21___redArg(v_val_2147_);
v___x_2155_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2150_);
lean_ctor_set(v___x_2155_, 1, v___x_2152_);
lean_ctor_set(v___x_2155_, 2, v___x_2153_);
lean_ctor_set(v___x_2155_, 3, v___x_2154_);
v___x_2156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
v___y_2092_ = v___x_2156_;
goto v___jp_2091_;
}
v___jp_1919_:
{
lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; 
v___x_1927_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1927_, 0, v___y_1921_);
lean_ctor_set(v___x_1927_, 1, v___x_1890_);
lean_ctor_set(v___x_1927_, 2, v___y_1920_);
lean_ctor_set(v___x_1927_, 3, v_traceTask_1926_);
v___x_1928_ = lean_array_push(v_snapshotTasks_1924_, v___x_1927_);
v___x_1929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___y_1922_);
lean_ctor_set(v___x_1929_, 1, v___x_1928_);
v___x_1930_ = lean_io_promise_resolve(v___x_1929_, v_val_1891_);
if (lean_obj_tag(v_next_x3f_1917_) == 1)
{
lean_object* v_val_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; 
v_val_1931_ = lean_ctor_get(v_next_x3f_1917_, 0);
lean_inc(v_val_1931_);
lean_dec_ref_known(v_next_x3f_1917_, 1);
v___x_1932_ = lean_box(0);
v___x_1933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1933_, 0, v_fst_1892_);
lean_ctor_set(v___x_1933_, 1, v_revCmds_1893_);
v___x_1934_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_1932_, v_fst_1894_, v___y_1923_, v_val_1931_, v_val_1895_, v___y_1925_, v___x_1933_, v_a_1896_);
return v___x_1934_;
}
else
{
lean_object* v___x_1935_; 
lean_dec_ref(v___y_1925_);
lean_dec_ref(v___y_1923_);
lean_dec(v_next_x3f_1917_);
lean_dec_ref(v_fst_1894_);
lean_dec(v_revCmds_1893_);
lean_dec(v_fst_1892_);
v___x_1935_ = lean_box(0);
return v___x_1935_;
}
}
v___jp_1936_:
{
lean_object* v_snapshotTasks_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; 
v_snapshotTasks_1943_ = lean_ctor_get(v___y_1940_, 10);
lean_inc_ref(v_snapshotTasks_1943_);
v___x_1944_ = lean_mk_empty_array_with_capacity(v___y_1938_);
lean_dec(v___y_1938_);
lean_inc_ref(v___y_1941_);
v___x_1945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1945_, 0, v___y_1941_);
lean_ctor_set(v___x_1945_, 1, v___x_1944_);
v___x_1946_ = lean_task_pure(v___x_1945_);
v___y_1920_ = v___y_1937_;
v___y_1921_ = v___y_1939_;
v___y_1922_ = v___y_1941_;
v___y_1923_ = v___y_1940_;
v_snapshotTasks_1924_ = v_snapshotTasks_1943_;
v___y_1925_ = v___y_1942_;
v_traceTask_1926_ = v___x_1946_;
goto v___jp_1919_;
}
v___jp_1947_:
{
lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v_opts_1987_; uint8_t v_hasTrace_1988_; 
v___x_1978_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_messages_1964_);
v___x_1979_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1979_, 0, v___y_1974_);
lean_ctor_set(v___x_1979_, 1, v___x_1978_);
lean_ctor_set(v___x_1979_, 2, v___y_1958_);
lean_ctor_set(v___x_1979_, 3, v_traceState_1967_);
lean_ctor_set_uint8(v___x_1979_, sizeof(void*)*4, v_val_1895_);
v___x_1980_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1980_, 0, v___x_1979_);
lean_ctor_set(v___x_1980_, 1, v_reportedCmdState_1977_);
lean_ctor_set(v___x_1980_, 2, v_codeQualityEntryTasks_1969_);
v___x_1981_ = lean_io_promise_resolve(v___x_1980_, v_val_1902_);
v___x_1982_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_1966_);
lean_inc(v___y_1971_);
v___x_1983_ = l_BaseIO_chainTask___redArg(v___x_1982_, v___y_1960_, v___y_1971_, v___x_1899_);
v___x_1984_ = l_Lean_inheritedTraceOptions;
v___x_1985_ = lean_st_ref_get(v___x_1984_);
v___x_1986_ = l_List_head_x21___redArg(v___x_1903_, v_scopes_1965_);
lean_dec(v_scopes_1965_);
lean_dec_ref(v___x_1903_);
v_opts_1987_ = lean_ctor_get(v___x_1986_, 1);
lean_inc_ref(v_opts_1987_);
lean_dec(v___x_1986_);
v_hasTrace_1988_ = lean_ctor_get_uint8(v_opts_1987_, sizeof(void*)*1);
if (v_hasTrace_1988_ == 0)
{
lean_dec_ref(v_opts_1987_);
lean_dec(v___x_1985_);
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec_ref(v___y_1970_);
lean_dec_ref(v_snapshotTasks_1968_);
lean_dec_ref(v_env_1963_);
lean_dec(v___y_1961_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1955_);
lean_dec(v___y_1953_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec(v_pos_1907_);
lean_dec_ref(v___f_1906_);
lean_dec_ref(v___f_1905_);
lean_dec_ref(v___f_1904_);
lean_dec(v___x_1898_);
v___y_1937_ = v___y_1956_;
v___y_1938_ = v___y_1971_;
v___y_1939_ = v___y_1959_;
v___y_1940_ = v___y_1962_;
v___y_1941_ = v___y_1975_;
v___y_1942_ = v___y_1976_;
goto v___jp_1936_;
}
else
{
lean_object* v___x_1989_; uint8_t v___x_1990_; 
v___x_1989_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2);
v___x_1990_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1985_, v_opts_1987_, v___x_1989_);
lean_dec(v___x_1985_);
if (v___x_1990_ == 0)
{
lean_dec_ref(v_opts_1987_);
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec_ref(v___y_1970_);
lean_dec_ref(v_snapshotTasks_1968_);
lean_dec_ref(v_env_1963_);
lean_dec(v___y_1961_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1955_);
lean_dec(v___y_1953_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec(v_pos_1907_);
lean_dec_ref(v___f_1906_);
lean_dec_ref(v___f_1905_);
lean_dec_ref(v___f_1904_);
lean_dec(v___x_1898_);
v___y_1937_ = v___y_1956_;
v___y_1938_ = v___y_1971_;
v___y_1939_ = v___y_1959_;
v___y_1940_ = v___y_1962_;
v___y_1941_ = v___y_1975_;
v___y_1942_ = v___y_1976_;
goto v___jp_1936_;
}
else
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___f_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; 
lean_inc_n(v___y_1971_, 3);
v___x_1991_ = lean_task_map(v___f_1904_, v___y_1972_, v___y_1971_, v___x_1899_);
lean_inc_n(v___y_1956_, 3);
lean_inc_n(v___y_1973_, 2);
lean_inc_n(v___y_1961_, 2);
v___x_1992_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1992_, 0, v___y_1961_);
lean_ctor_set(v___x_1992_, 1, v___y_1973_);
lean_ctor_set(v___x_1992_, 2, v___y_1956_);
lean_ctor_set(v___x_1992_, 3, v___x_1991_);
v___x_1993_ = lean_task_map(v___f_1905_, v___y_1970_, v___y_1971_, v___x_1899_);
v___x_1994_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1994_, 0, v___y_1961_);
lean_ctor_set(v___x_1994_, 1, v___y_1973_);
lean_ctor_set(v___x_1994_, 2, v___y_1956_);
lean_ctor_set(v___x_1994_, 3, v___x_1993_);
v___x_1995_ = lean_task_map(v___f_1906_, v___y_1957_, v___y_1971_, v___x_1899_);
v___x_1996_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1996_, 0, v___y_1961_);
lean_ctor_set(v___x_1996_, 1, v___y_1973_);
lean_ctor_set(v___x_1996_, 2, v___y_1956_);
lean_ctor_set(v___x_1996_, 3, v___x_1995_);
v___x_1997_ = lean_unsigned_to_nat(3u);
v___x_1998_ = lean_mk_empty_array_with_capacity(v___x_1997_);
v___x_1999_ = lean_array_push(v___x_1998_, v___x_1992_);
v___x_2000_ = lean_array_push(v___x_1999_, v___x_1994_);
v___x_2001_ = lean_array_push(v___x_2000_, v___x_1996_);
v___x_2002_ = l_Array_append___redArg(v___x_2001_, v_snapshotTasks_1968_);
lean_inc_ref(v___y_1975_);
v___x_2003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2003_, 0, v___y_1975_);
lean_ctor_set(v___x_2003_, 1, v___x_2002_);
v___x_2004_ = lean_box_usize(v___y_1954_);
v___x_2005_ = lean_box(v___x_1899_);
v___x_2006_ = lean_box(v_val_1895_);
v___x_2007_ = lean_box(v___x_1990_);
lean_inc_ref(v___x_2003_);
lean_inc_ref(v___y_1951_);
lean_inc_ref(v_a_1896_);
v___f_2008_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed), 20, 18);
lean_closure_set(v___f_2008_, 0, v_a_1896_);
lean_closure_set(v___f_2008_, 1, v_opts_1987_);
lean_closure_set(v___f_2008_, 2, v___x_1898_);
lean_closure_set(v___f_2008_, 3, v___y_1953_);
lean_closure_set(v___f_2008_, 4, v___y_1952_);
lean_closure_set(v___f_2008_, 5, v___x_2004_);
lean_closure_set(v___f_2008_, 6, v___x_2005_);
lean_closure_set(v___f_2008_, 7, v_env_1963_);
lean_closure_set(v___f_2008_, 8, v___y_1951_);
lean_closure_set(v___f_2008_, 9, v___x_2003_);
lean_closure_set(v___f_2008_, 10, v_pos_1907_);
lean_closure_set(v___f_2008_, 11, v___x_2006_);
lean_closure_set(v___f_2008_, 12, v___y_1950_);
lean_closure_set(v___f_2008_, 13, v___y_1955_);
lean_closure_set(v___f_2008_, 14, v___y_1949_);
lean_closure_set(v___f_2008_, 15, v___x_1984_);
lean_closure_set(v___f_2008_, 16, v___y_1948_);
lean_closure_set(v___f_2008_, 17, v___x_2007_);
v___x_2009_ = l_Lean_Language_SnapshotTree_waitAll(v___x_2003_);
v___x_2010_ = lean_io_bind_task(v___x_2009_, v___f_2008_, v___y_1971_, v_val_1895_);
v___y_1920_ = v___y_1956_;
v___y_1921_ = v___y_1959_;
v___y_1922_ = v___y_1975_;
v___y_1923_ = v___y_1962_;
v_snapshotTasks_1924_ = v_snapshotTasks_1968_;
v___y_1925_ = v___y_1976_;
v_traceTask_1926_ = v___x_2010_;
goto v___jp_1919_;
}
}
}
v___jp_2011_:
{
lean_object* v_env_2035_; lean_object* v_messages_2036_; lean_object* v_scopes_2037_; lean_object* v_infoState_2038_; lean_object* v_traceState_2039_; lean_object* v_snapshotTasks_2040_; lean_object* v_codeQualityEntryTasks_2041_; 
v_env_2035_ = lean_ctor_get(v___y_2026_, 0);
lean_inc_ref(v_env_2035_);
v_messages_2036_ = lean_ctor_get(v___y_2026_, 1);
lean_inc_ref(v_messages_2036_);
v_scopes_2037_ = lean_ctor_get(v___y_2026_, 2);
lean_inc(v_scopes_2037_);
v_infoState_2038_ = lean_ctor_get(v___y_2026_, 8);
lean_inc_ref(v_infoState_2038_);
v_traceState_2039_ = lean_ctor_get(v___y_2026_, 9);
lean_inc_ref(v_traceState_2039_);
v_snapshotTasks_2040_ = lean_ctor_get(v___y_2026_, 10);
lean_inc_ref(v_snapshotTasks_2040_);
v_codeQualityEntryTasks_2041_ = lean_ctor_get(v___y_2026_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2041_);
v___y_1948_ = v___y_2012_;
v___y_1949_ = v___y_2014_;
v___y_1950_ = v___y_2013_;
v___y_1951_ = v___y_2016_;
v___y_1952_ = v___y_2015_;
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
v_env_1963_ = v_env_2035_;
v_messages_1964_ = v_messages_2036_;
v_scopes_1965_ = v_scopes_2037_;
v_infoState_1966_ = v_infoState_2038_;
v_traceState_1967_ = v_traceState_2039_;
v_snapshotTasks_1968_ = v_snapshotTasks_2040_;
v_codeQualityEntryTasks_1969_ = v_codeQualityEntryTasks_2041_;
v___y_1970_ = v___y_2027_;
v___y_1971_ = v___y_2028_;
v___y_1972_ = v___y_2029_;
v___y_1973_ = v___y_2030_;
v___y_1974_ = v___y_2031_;
v___y_1975_ = v___y_2032_;
v___y_1976_ = v___y_2033_;
v_reportedCmdState_1977_ = v_reportedCmdState_2034_;
goto v___jp_1947_;
}
v___jp_2042_:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___f_2063_; uint8_t v___x_2064_; 
v___x_2059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2059_, 0, v___y_2058_);
lean_ctor_set(v___x_2059_, 1, v_val_1901_);
lean_inc_ref(v___y_2053_);
lean_inc_n(v_pos_1907_, 2);
lean_inc(v_revCmds_1893_);
lean_inc(v_fst_1892_);
v___x_2060_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_fst_1892_, v_revCmds_1893_, v_cmdState_1908_, v_pos_1907_, v___x_2059_, v___y_2053_, v_a_1896_);
v___x_2061_ = lean_box(v_val_1895_);
v___x_2062_ = lean_box(v___x_1899_);
lean_inc_ref(v_a_1896_);
lean_inc(v___y_2050_);
lean_inc_ref(v___x_1903_);
lean_inc_ref(v___x_2060_);
lean_inc_ref(v___y_2048_);
lean_inc_ref(v___y_2045_);
v___f_2063_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed), 13, 11);
lean_closure_set(v___f_2063_, 0, v___y_2045_);
lean_closure_set(v___f_2063_, 1, v___y_2048_);
lean_closure_set(v___f_2063_, 2, v___x_2061_);
lean_closure_set(v___f_2063_, 3, v_val_1909_);
lean_closure_set(v___f_2063_, 4, v___x_2060_);
lean_closure_set(v___f_2063_, 5, v___x_1903_);
lean_closure_set(v___f_2063_, 6, v___y_2050_);
lean_closure_set(v___f_2063_, 7, v___x_2062_);
lean_closure_set(v___f_2063_, 8, v_a_1896_);
lean_closure_set(v___f_2063_, 9, v_pos_1907_);
lean_closure_set(v___f_2063_, 10, v___x_1910_);
v___x_2064_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_1911_, v___x_1912_);
if (v___x_2064_ == 0)
{
lean_inc_ref(v___x_2060_);
lean_inc(v___y_2054_);
lean_inc(v___y_2050_);
lean_inc_ref(v___y_2044_);
lean_inc_ref(v___y_2045_);
lean_inc(v___y_2043_);
v___y_2012_ = v___y_2043_;
v___y_2013_ = v___y_2045_;
v___y_2014_ = v___y_2044_;
v___y_2015_ = v___y_2047_;
v___y_2016_ = v___y_2048_;
v___y_2017_ = v___y_2050_;
v___y_2018_ = v___y_2051_;
v___y_2019_ = v___y_2054_;
v___y_2020_ = v___y_2043_;
v___y_2021_ = v___y_2055_;
v___y_2022_ = v___y_2054_;
v___y_2023_ = v___y_2056_;
v___y_2024_ = v___f_2063_;
v___y_2025_ = v___y_2046_;
v___y_2026_ = v___x_2060_;
v___y_2027_ = v___y_2057_;
v___y_2028_ = v___y_2050_;
v___y_2029_ = v___y_2052_;
v___y_2030_ = v___y_2049_;
v___y_2031_ = v___y_2045_;
v___y_2032_ = v___y_2044_;
v___y_2033_ = v___y_2053_;
v_reportedCmdState_2034_ = v___x_2060_;
goto v___jp_2011_;
}
else
{
uint8_t v___x_2065_; 
lean_inc(v_fst_1892_);
v___x_2065_ = l_Lean_Parser_isTerminalCommand(v_fst_1892_);
if (v___x_2065_ == 0)
{
lean_object* v_env_2066_; lean_object* v_messages_2067_; lean_object* v_scopes_2068_; lean_object* v_infoState_2069_; lean_object* v_traceState_2070_; lean_object* v_snapshotTasks_2071_; lean_object* v_codeQualityEntryTasks_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; 
v_env_2066_ = lean_ctor_get(v___x_2060_, 0);
lean_inc_ref_n(v_env_2066_, 2);
v_messages_2067_ = lean_ctor_get(v___x_2060_, 1);
lean_inc_ref(v_messages_2067_);
v_scopes_2068_ = lean_ctor_get(v___x_2060_, 2);
lean_inc(v_scopes_2068_);
v_infoState_2069_ = lean_ctor_get(v___x_2060_, 8);
lean_inc_ref(v_infoState_2069_);
v_traceState_2070_ = lean_ctor_get(v___x_2060_, 9);
lean_inc_ref(v_traceState_2070_);
v_snapshotTasks_2071_ = lean_ctor_get(v___x_2060_, 10);
lean_inc_ref(v_snapshotTasks_2071_);
v_codeQualityEntryTasks_2072_ = lean_ctor_get(v___x_2060_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2072_);
v___x_2073_ = lean_mk_empty_array_with_capacity(v___y_2047_);
lean_inc_ref(v___x_2073_);
v___x_2074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2073_);
lean_inc_n(v___y_2050_, 4);
v___x_2075_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
lean_ctor_set(v___x_2075_, 1, v___x_2073_);
lean_ctor_set(v___x_2075_, 2, v___y_2050_);
lean_ctor_set(v___x_2075_, 3, v___y_2050_);
lean_ctor_set_usize(v___x_2075_, 4, v___y_2051_);
v___x_2076_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_2075_, 2);
v___x_2077_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2077_, 0, v___x_2075_);
lean_ctor_set(v___x_2077_, 1, v___x_2075_);
lean_ctor_set(v___x_2077_, 2, v___x_2076_);
v___x_2078_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2079_ = l_Lean_Options_empty;
v___x_2080_ = lean_box(0);
v___x_2081_ = lean_mk_empty_array_with_capacity(v___y_2050_);
lean_inc_ref_n(v___x_2081_, 3);
lean_inc_n(v___x_1898_, 2);
v___x_2082_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v___x_2082_, 0, v___x_2078_);
lean_ctor_set(v___x_2082_, 1, v___x_2079_);
lean_ctor_set(v___x_2082_, 2, v___x_1898_);
lean_ctor_set(v___x_2082_, 3, v___x_2080_);
lean_ctor_set(v___x_2082_, 4, v___x_2080_);
lean_ctor_set(v___x_2082_, 5, v___x_2081_);
lean_ctor_set(v___x_2082_, 6, v___x_2081_);
lean_ctor_set(v___x_2082_, 7, v___x_2080_);
lean_ctor_set(v___x_2082_, 8, v___x_2080_);
lean_ctor_set(v___x_2082_, 9, v___x_2080_);
lean_ctor_set_uint8(v___x_2082_, sizeof(void*)*10, v_val_1895_);
lean_ctor_set_uint8(v___x_2082_, sizeof(void*)*10 + 1, v_val_1895_);
lean_ctor_set_uint8(v___x_2082_, sizeof(void*)*10 + 2, v_val_1895_);
v___x_2083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2082_);
lean_ctor_set(v___x_2083_, 1, v___x_2080_);
v___x_2084_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_2085_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
v___x_2086_ = l_Lean_DeclNameGenerator_ofPrefix(v___x_1898_);
v___x_2087_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2088_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2088_, 0, v___x_2087_);
lean_ctor_set(v___x_2088_, 1, v___x_2087_);
lean_ctor_set(v___x_2088_, 2, v___x_2075_);
lean_ctor_set_uint8(v___x_2088_, sizeof(void*)*3, v___x_1899_);
v___x_2089_ = lean_box(0);
lean_inc_ref(v___y_2048_);
v___x_2090_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2090_, 0, v_env_2066_);
lean_ctor_set(v___x_2090_, 1, v___x_2077_);
lean_ctor_set(v___x_2090_, 2, v___x_2083_);
lean_ctor_set(v___x_2090_, 3, v___x_2076_);
lean_ctor_set(v___x_2090_, 4, v___x_2084_);
lean_ctor_set(v___x_2090_, 5, v___y_2050_);
lean_ctor_set(v___x_2090_, 6, v___x_2085_);
lean_ctor_set(v___x_2090_, 7, v___x_2086_);
lean_ctor_set(v___x_2090_, 8, v___x_2088_);
lean_ctor_set(v___x_2090_, 9, v___y_2048_);
lean_ctor_set(v___x_2090_, 10, v___x_2081_);
lean_ctor_set(v___x_2090_, 11, v___x_2089_);
lean_ctor_set(v___x_2090_, 12, v___x_2081_);
lean_inc(v___y_2054_);
lean_inc_ref(v___y_2045_);
lean_inc_ref(v___y_2044_);
lean_inc(v___y_2043_);
v___y_1948_ = v___y_2043_;
v___y_1949_ = v___y_2044_;
v___y_1950_ = v___y_2045_;
v___y_1951_ = v___y_2048_;
v___y_1952_ = v___y_2047_;
v___y_1953_ = v___y_2050_;
v___y_1954_ = v___y_2051_;
v___y_1955_ = v___y_2054_;
v___y_1956_ = v___y_2043_;
v___y_1957_ = v___y_2055_;
v___y_1958_ = v___y_2054_;
v___y_1959_ = v___y_2056_;
v___y_1960_ = v___f_2063_;
v___y_1961_ = v___y_2046_;
v___y_1962_ = v___x_2060_;
v_env_1963_ = v_env_2066_;
v_messages_1964_ = v_messages_2067_;
v_scopes_1965_ = v_scopes_2068_;
v_infoState_1966_ = v_infoState_2069_;
v_traceState_1967_ = v_traceState_2070_;
v_snapshotTasks_1968_ = v_snapshotTasks_2071_;
v_codeQualityEntryTasks_1969_ = v_codeQualityEntryTasks_2072_;
v___y_1970_ = v___y_2057_;
v___y_1971_ = v___y_2050_;
v___y_1972_ = v___y_2052_;
v___y_1973_ = v___y_2049_;
v___y_1974_ = v___y_2045_;
v___y_1975_ = v___y_2044_;
v___y_1976_ = v___y_2053_;
v_reportedCmdState_1977_ = v___x_2090_;
goto v___jp_1947_;
}
else
{
lean_inc_ref(v___x_2060_);
lean_inc(v___y_2054_);
lean_inc(v___y_2050_);
lean_inc_ref(v___y_2044_);
lean_inc_ref(v___y_2045_);
lean_inc(v___y_2043_);
v___y_2012_ = v___y_2043_;
v___y_2013_ = v___y_2045_;
v___y_2014_ = v___y_2044_;
v___y_2015_ = v___y_2047_;
v___y_2016_ = v___y_2048_;
v___y_2017_ = v___y_2050_;
v___y_2018_ = v___y_2051_;
v___y_2019_ = v___y_2054_;
v___y_2020_ = v___y_2043_;
v___y_2021_ = v___y_2055_;
v___y_2022_ = v___y_2054_;
v___y_2023_ = v___y_2056_;
v___y_2024_ = v___f_2063_;
v___y_2025_ = v___y_2046_;
v___y_2026_ = v___x_2060_;
v___y_2027_ = v___y_2057_;
v___y_2028_ = v___y_2050_;
v___y_2029_ = v___y_2052_;
v___y_2030_ = v___y_2049_;
v___y_2031_ = v___y_2045_;
v___y_2032_ = v___y_2044_;
v___y_2033_ = v___y_2053_;
v_reportedCmdState_2034_ = v___x_2060_;
goto v___jp_2011_;
}
}
}
v___jp_2091_:
{
lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; size_t v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; 
v___x_2093_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_1897_);
v___x_2094_ = l_IO_CancelToken_new();
v___x_2095_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
lean_inc(v___x_1898_);
v___x_2096_ = l_Lean_Name_str___override(v___x_1898_, v___x_2095_);
v___x_2097_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2098_ = l_Lean_Name_str___override(v___x_2096_, v___x_2097_);
v___x_2099_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2100_ = l_Lean_Name_str___override(v___x_2098_, v___x_2099_);
v___x_2101_ = l_Lean_Name_str___override(v___x_2100_, v___x_2097_);
v___x_2102_ = lean_unsigned_to_nat(0u);
v___x_2103_ = l_Lean_Name_num___override(v___x_2101_, v___x_2102_);
v___x_2104_ = l_Lean_Name_str___override(v___x_2103_, v___x_2097_);
v___x_2105_ = l_Lean_Name_str___override(v___x_2104_, v___x_2099_);
v___x_2106_ = l_Lean_Name_str___override(v___x_2105_, v___x_2097_);
v___x_2107_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2108_ = l_Lean_Name_str___override(v___x_2106_, v___x_2107_);
v___x_2109_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2110_ = l_Lean_Name_str___override(v___x_2108_, v___x_2109_);
v___x_2111_ = l_Lean_Name_toString(v___x_2110_, v___x_1899_);
v___x_2112_ = lean_box(0);
v___x_2113_ = lean_unsigned_to_nat(32u);
v___x_2114_ = ((size_t)5ULL);
v___x_2115_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
lean_inc_ref_n(v___x_2111_, 2);
v___x_2116_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2116_, 0, v___x_2111_);
lean_ctor_set(v___x_2116_, 1, v___x_2093_);
lean_ctor_set(v___x_2116_, 2, v___x_2112_);
lean_ctor_set(v___x_2116_, 3, v___x_2115_);
lean_ctor_set_uint8(v___x_2116_, sizeof(void*)*4, v_val_1895_);
v___x_2117_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2118_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2118_, 0, v___x_2111_);
lean_ctor_set(v___x_2118_, 1, v___x_2117_);
lean_ctor_set(v___x_2118_, 2, v___x_2112_);
lean_ctor_set(v___x_2118_, 3, v___x_2115_);
lean_ctor_set_uint8(v___x_2118_, sizeof(void*)*4, v_val_1895_);
lean_inc(v_fst_1900_);
v___x_2119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2119_, 0, v_fst_1900_);
v___x_2120_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2119_);
lean_inc_ref(v___x_2094_);
v___x_2121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2094_);
v___x_2122_ = l_IO_Promise_result_x21___redArg(v_val_1901_);
lean_inc_ref(v___x_2122_);
lean_inc(v___x_2120_);
lean_inc_ref_n(v___x_2119_, 3);
v___x_2123_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2119_);
lean_ctor_set(v___x_2123_, 1, v___x_2120_);
lean_ctor_set(v___x_2123_, 2, v___x_2121_);
lean_ctor_set(v___x_2123_, 3, v___x_2122_);
v___x_2124_ = l_IO_Promise_result_x21___redArg(v_val_1902_);
lean_inc_ref(v___x_2124_);
lean_inc_n(v___x_1890_, 3);
v___x_2125_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2119_);
lean_ctor_set(v___x_2125_, 1, v___x_1890_);
lean_ctor_set(v___x_2125_, 2, v___x_2112_);
lean_ctor_set(v___x_2125_, 3, v___x_2124_);
v___x_2126_ = l_IO_Promise_result_x21___redArg(v_val_1909_);
lean_inc_ref(v___x_2126_);
v___x_2127_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2119_);
lean_ctor_set(v___x_2127_, 1, v___x_1890_);
lean_ctor_set(v___x_2127_, 2, v___x_2112_);
lean_ctor_set(v___x_2127_, 3, v___x_2126_);
v___x_2128_ = l_IO_Promise_result_x21___redArg(v_val_1891_);
v___x_2129_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2112_);
lean_ctor_set(v___x_2129_, 1, v___x_1890_);
lean_ctor_set(v___x_2129_, 2, v___x_2112_);
lean_ctor_set(v___x_2129_, 3, v___x_2128_);
lean_inc_ref(v___x_2118_);
v___x_2130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2130_, 0, v___x_2118_);
lean_ctor_set(v___x_2130_, 1, v___x_2123_);
lean_ctor_set(v___x_2130_, 2, v___x_2125_);
lean_ctor_set(v___x_2130_, 3, v___x_2127_);
lean_ctor_set(v___x_2130_, 4, v___x_2129_);
v___x_2131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2116_);
lean_ctor_set(v___x_2131_, 1, v_fst_1900_);
lean_ctor_set(v___x_2131_, 2, v_snd_1913_);
lean_ctor_set(v___x_2131_, 3, v___x_2130_);
lean_ctor_set(v___x_2131_, 4, v___y_2092_);
v___x_2132_ = lean_io_promise_resolve(v___x_2131_, v_prom_1914_);
if (lean_obj_tag(v_old_x3f_1915_) == 0)
{
v___y_2043_ = v___x_2112_;
v___y_2044_ = v___x_2118_;
v___y_2045_ = v___x_2111_;
v___y_2046_ = v___x_2119_;
v___y_2047_ = v___x_2113_;
v___y_2048_ = v___x_2115_;
v___y_2049_ = v___x_2120_;
v___y_2050_ = v___x_2102_;
v___y_2051_ = v___x_2114_;
v___y_2052_ = v___x_2122_;
v___y_2053_ = v___x_2094_;
v___y_2054_ = v___x_2112_;
v___y_2055_ = v___x_2126_;
v___y_2056_ = v___x_2112_;
v___y_2057_ = v___x_2124_;
v___y_2058_ = v___x_2112_;
goto v___jp_2042_;
}
else
{
lean_object* v_val_2133_; lean_object* v___x_2135_; uint8_t v_isShared_2136_; uint8_t v_isSharedCheck_2144_; 
v_val_2133_ = lean_ctor_get(v_old_x3f_1915_, 0);
v_isSharedCheck_2144_ = !lean_is_exclusive(v_old_x3f_1915_);
if (v_isSharedCheck_2144_ == 0)
{
v___x_2135_ = v_old_x3f_1915_;
v_isShared_2136_ = v_isSharedCheck_2144_;
goto v_resetjp_2134_;
}
else
{
lean_inc(v_val_2133_);
lean_dec(v_old_x3f_1915_);
v___x_2135_ = lean_box(0);
v_isShared_2136_ = v_isSharedCheck_2144_;
goto v_resetjp_2134_;
}
v_resetjp_2134_:
{
lean_object* v_elabSnap_2137_; lean_object* v_stx_2138_; lean_object* v_elabSnap_2139_; lean_object* v___x_2140_; lean_object* v___x_2142_; 
v_elabSnap_2137_ = lean_ctor_get(v_val_2133_, 3);
lean_inc_ref(v_elabSnap_2137_);
v_stx_2138_ = lean_ctor_get(v_val_2133_, 1);
lean_inc(v_stx_2138_);
lean_dec(v_val_2133_);
v_elabSnap_2139_ = lean_ctor_get(v_elabSnap_2137_, 1);
lean_inc_ref(v_elabSnap_2139_);
lean_dec_ref(v_elabSnap_2137_);
v___x_2140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2140_, 0, v_stx_2138_);
lean_ctor_set(v___x_2140_, 1, v_elabSnap_2139_);
if (v_isShared_2136_ == 0)
{
lean_ctor_set(v___x_2135_, 0, v___x_2140_);
v___x_2142_ = v___x_2135_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v___x_2140_);
v___x_2142_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
v___y_2043_ = v___x_2112_;
v___y_2044_ = v___x_2118_;
v___y_2045_ = v___x_2111_;
v___y_2046_ = v___x_2119_;
v___y_2047_ = v___x_2113_;
v___y_2048_ = v___x_2115_;
v___y_2049_ = v___x_2120_;
v___y_2050_ = v___x_2102_;
v___y_2051_ = v___x_2114_;
v___y_2052_ = v___x_2122_;
v___y_2053_ = v___x_2094_;
v___y_2054_ = v___x_2112_;
v___y_2055_ = v___x_2126_;
v___y_2056_ = v___x_2112_;
v___y_2057_ = v___x_2124_;
v___y_2058_ = v___x_2142_;
goto v___jp_2042_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3(void){
_start:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; 
v___x_2157_ = l_Lean_Language_instInhabitedDynamicSnapshot;
v___x_2158_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2157_);
return v___x_2158_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5(void){
_start:
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2161_ = l_Lean_Language_instInhabitedSnapshotTree_default;
v___x_2162_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2161_);
return v___x_2162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8(lean_object* v_fst_2163_, lean_object* v_revCmds_2164_, lean_object* v_fst_2165_, uint8_t v_val_2166_, lean_object* v_a_2167_, lean_object* v_snd_2168_, lean_object* v___x_2169_, uint8_t v___x_2170_, lean_object* v___x_2171_, lean_object* v___f_2172_, lean_object* v___f_2173_, lean_object* v___f_2174_, lean_object* v_pos_2175_, lean_object* v_cmdState_2176_, lean_object* v___x_2177_, lean_object* v_opts_2178_, lean_object* v_prom_2179_, lean_object* v_old_x3f_2180_, lean_object* v_parseCancelTk_2181_){
_start:
{
lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___y_2188_; lean_object* v___y_2189_; lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v___y_2192_; lean_object* v___y_2193_; lean_object* v_snapshotTasks_2194_; lean_object* v___y_2195_; lean_object* v_traceTask_2196_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2213_; lean_object* v___y_2214_; lean_object* v___y_2220_; size_t v___y_2221_; lean_object* v___y_2222_; lean_object* v___y_2223_; lean_object* v___y_2224_; lean_object* v___y_2225_; lean_object* v___y_2226_; lean_object* v___y_2227_; lean_object* v___y_2228_; lean_object* v___y_2229_; lean_object* v___y_2230_; lean_object* v___y_2231_; lean_object* v___y_2232_; lean_object* v___y_2233_; lean_object* v___y_2234_; lean_object* v___y_2235_; lean_object* v___y_2236_; lean_object* v___y_2237_; lean_object* v___y_2238_; lean_object* v___y_2239_; lean_object* v___y_2240_; lean_object* v___y_2241_; lean_object* v_env_2242_; lean_object* v_messages_2243_; lean_object* v_scopes_2244_; lean_object* v_infoState_2245_; lean_object* v_traceState_2246_; lean_object* v_snapshotTasks_2247_; lean_object* v_codeQualityEntryTasks_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v_reportedCmdState_2251_; lean_object* v___y_2286_; size_t v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2294_; lean_object* v___y_2295_; lean_object* v___y_2296_; lean_object* v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v_reportedCmdState_2310_; lean_object* v___x_2318_; lean_object* v___y_2320_; size_t v___y_2321_; lean_object* v___y_2322_; lean_object* v___y_2323_; lean_object* v___y_2324_; lean_object* v___y_2325_; lean_object* v___y_2326_; lean_object* v___y_2327_; lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v___y_2336_; lean_object* v___y_2337_; lean_object* v___y_2371_; lean_object* v___y_2372_; lean_object* v___y_2373_; lean_object* v___y_2374_; lean_object* v___y_2375_; lean_object* v___y_2430_; lean_object* v___y_2431_; lean_object* v___y_2432_; lean_object* v_fst_2449_; lean_object* v_snd_2450_; uint8_t v___x_2462_; 
v___x_2183_ = lean_io_promise_new();
v___x_2184_ = lean_io_promise_new();
v___x_2185_ = lean_io_promise_new();
v___x_2186_ = lean_io_promise_new();
v___x_2318_ = l_Lean_internal_cmdlineSnapshots;
v___x_2462_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2178_, v___x_2318_);
if (v___x_2462_ == 0)
{
lean_inc_ref(v_fst_2165_);
lean_inc(v_fst_2163_);
v_fst_2449_ = v_fst_2163_;
v_snd_2450_ = v_fst_2165_;
goto v___jp_2448_;
}
else
{
uint8_t v___x_2463_; 
lean_inc(v_fst_2163_);
v___x_2463_ = l_Lean_Parser_isTerminalCommand(v_fst_2163_);
if (v___x_2463_ == 0)
{
lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2464_ = lean_box(0);
v___x_2465_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v_fst_2449_ = v___x_2464_;
v_snd_2450_ = v___x_2465_;
goto v___jp_2448_;
}
else
{
lean_inc_ref(v_fst_2165_);
lean_inc(v_fst_2163_);
v_fst_2449_ = v_fst_2163_;
v_snd_2450_ = v_fst_2165_;
goto v___jp_2448_;
}
}
v___jp_2187_:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v___x_2197_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2197_, 0, v___y_2192_);
lean_ctor_set(v___x_2197_, 1, v___y_2195_);
lean_ctor_set(v___x_2197_, 2, v___y_2190_);
lean_ctor_set(v___x_2197_, 3, v_traceTask_2196_);
v___x_2198_ = lean_array_push(v_snapshotTasks_2194_, v___x_2197_);
v___x_2199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2199_, 0, v___y_2191_);
lean_ctor_set(v___x_2199_, 1, v___x_2198_);
v___x_2200_ = lean_io_promise_resolve(v___x_2199_, v___x_2186_);
lean_dec(v___x_2186_);
if (lean_obj_tag(v___y_2188_) == 1)
{
lean_object* v_val_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v_val_2201_ = lean_ctor_get(v___y_2188_, 0);
lean_inc(v_val_2201_);
lean_dec_ref_known(v___y_2188_, 1);
v___x_2202_ = lean_box(0);
v___x_2203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2203_, 0, v_fst_2163_);
lean_ctor_set(v___x_2203_, 1, v_revCmds_2164_);
v___x_2204_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2202_, v_fst_2165_, v___y_2193_, v_val_2201_, v_val_2166_, v___y_2189_, v___x_2203_, v_a_2167_);
return v___x_2204_;
}
else
{
lean_object* v___x_2205_; 
lean_dec_ref(v___y_2193_);
lean_dec_ref(v___y_2189_);
lean_dec(v___y_2188_);
lean_dec_ref(v_fst_2165_);
lean_dec(v_revCmds_2164_);
lean_dec(v_fst_2163_);
v___x_2205_ = lean_box(0);
return v___x_2205_;
}
}
v___jp_2206_:
{
lean_object* v_snapshotTasks_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; 
v_snapshotTasks_2215_ = lean_ctor_get(v___y_2211_, 10);
lean_inc_ref(v_snapshotTasks_2215_);
v___x_2216_ = lean_mk_empty_array_with_capacity(v___y_2208_);
lean_dec(v___y_2208_);
lean_inc_ref(v___y_2213_);
v___x_2217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2217_, 0, v___y_2213_);
lean_ctor_set(v___x_2217_, 1, v___x_2216_);
v___x_2218_ = lean_task_pure(v___x_2217_);
v___y_2188_ = v___y_2207_;
v___y_2189_ = v___y_2209_;
v___y_2190_ = v___y_2210_;
v___y_2191_ = v___y_2213_;
v___y_2192_ = v___y_2212_;
v___y_2193_ = v___y_2211_;
v_snapshotTasks_2194_ = v_snapshotTasks_2215_;
v___y_2195_ = v___y_2214_;
v_traceTask_2196_ = v___x_2218_;
goto v___jp_2187_;
}
v___jp_2219_:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v_opts_2261_; uint8_t v_hasTrace_2262_; 
v___x_2252_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_messages_2243_);
v___x_2253_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2253_, 0, v___y_2234_);
lean_ctor_set(v___x_2253_, 1, v___x_2252_);
lean_ctor_set(v___x_2253_, 2, v___y_2250_);
lean_ctor_set(v___x_2253_, 3, v_traceState_2246_);
lean_ctor_set_uint8(v___x_2253_, sizeof(void*)*4, v_val_2166_);
v___x_2254_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2253_);
lean_ctor_set(v___x_2254_, 1, v_reportedCmdState_2251_);
lean_ctor_set(v___x_2254_, 2, v_codeQualityEntryTasks_2248_);
v___x_2255_ = lean_io_promise_resolve(v___x_2254_, v___x_2184_);
lean_dec(v___x_2184_);
v___x_2256_ = l_Lean_Elab_InfoState_substituteLazy(v_infoState_2245_);
lean_inc(v___y_2236_);
v___x_2257_ = l_BaseIO_chainTask___redArg(v___x_2256_, v___y_2231_, v___y_2236_, v___x_2170_);
v___x_2258_ = l_Lean_inheritedTraceOptions;
v___x_2259_ = lean_st_ref_get(v___x_2258_);
v___x_2260_ = l_List_head_x21___redArg(v___x_2171_, v_scopes_2244_);
lean_dec(v_scopes_2244_);
lean_dec_ref(v___x_2171_);
v_opts_2261_ = lean_ctor_get(v___x_2260_, 1);
lean_inc_ref(v_opts_2261_);
lean_dec(v___x_2260_);
v_hasTrace_2262_ = lean_ctor_get_uint8(v_opts_2261_, sizeof(void*)*1);
if (v_hasTrace_2262_ == 0)
{
lean_dec_ref(v_opts_2261_);
lean_dec(v___x_2259_);
lean_dec_ref(v_snapshotTasks_2247_);
lean_dec_ref(v_env_2242_);
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec_ref(v___y_2237_);
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec(v___y_2225_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec_ref(v___y_2222_);
lean_dec(v___y_2220_);
lean_dec(v_pos_2175_);
lean_dec_ref(v___f_2174_);
lean_dec_ref(v___f_2173_);
lean_dec_ref(v___f_2172_);
lean_dec(v___x_2169_);
v___y_2207_ = v___y_2235_;
v___y_2208_ = v___y_2236_;
v___y_2209_ = v___y_2238_;
v___y_2210_ = v___y_2230_;
v___y_2211_ = v___y_2241_;
v___y_2212_ = v___y_2249_;
v___y_2213_ = v___y_2232_;
v___y_2214_ = v___y_2233_;
goto v___jp_2206_;
}
else
{
lean_object* v___x_2263_; uint8_t v___x_2264_; 
v___x_2263_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__2);
v___x_2264_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_2259_, v_opts_2261_, v___x_2263_);
lean_dec(v___x_2259_);
if (v___x_2264_ == 0)
{
lean_dec_ref(v_opts_2261_);
lean_dec_ref(v_snapshotTasks_2247_);
lean_dec_ref(v_env_2242_);
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec_ref(v___y_2237_);
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec(v___y_2225_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec_ref(v___y_2222_);
lean_dec(v___y_2220_);
lean_dec(v_pos_2175_);
lean_dec_ref(v___f_2174_);
lean_dec_ref(v___f_2173_);
lean_dec_ref(v___f_2172_);
lean_dec(v___x_2169_);
v___y_2207_ = v___y_2235_;
v___y_2208_ = v___y_2236_;
v___y_2209_ = v___y_2238_;
v___y_2210_ = v___y_2230_;
v___y_2211_ = v___y_2241_;
v___y_2212_ = v___y_2249_;
v___y_2213_ = v___y_2232_;
v___y_2214_ = v___y_2233_;
goto v___jp_2206_;
}
else
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___f_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
lean_inc_n(v___y_2236_, 3);
v___x_2265_ = lean_task_map(v___f_2172_, v___y_2239_, v___y_2236_, v___x_2170_);
lean_inc_n(v___y_2230_, 3);
lean_inc_n(v___y_2229_, 2);
lean_inc_n(v___y_2240_, 2);
v___x_2266_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2266_, 0, v___y_2240_);
lean_ctor_set(v___x_2266_, 1, v___y_2229_);
lean_ctor_set(v___x_2266_, 2, v___y_2230_);
lean_ctor_set(v___x_2266_, 3, v___x_2265_);
v___x_2267_ = lean_task_map(v___f_2173_, v___y_2228_, v___y_2236_, v___x_2170_);
v___x_2268_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2268_, 0, v___y_2240_);
lean_ctor_set(v___x_2268_, 1, v___y_2229_);
lean_ctor_set(v___x_2268_, 2, v___y_2230_);
lean_ctor_set(v___x_2268_, 3, v___x_2267_);
v___x_2269_ = lean_task_map(v___f_2174_, v___y_2237_, v___y_2236_, v___x_2170_);
v___x_2270_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2270_, 0, v___y_2240_);
lean_ctor_set(v___x_2270_, 1, v___y_2229_);
lean_ctor_set(v___x_2270_, 2, v___y_2230_);
lean_ctor_set(v___x_2270_, 3, v___x_2269_);
v___x_2271_ = lean_unsigned_to_nat(3u);
v___x_2272_ = lean_mk_empty_array_with_capacity(v___x_2271_);
v___x_2273_ = lean_array_push(v___x_2272_, v___x_2266_);
v___x_2274_ = lean_array_push(v___x_2273_, v___x_2268_);
v___x_2275_ = lean_array_push(v___x_2274_, v___x_2270_);
v___x_2276_ = l_Array_append___redArg(v___x_2275_, v_snapshotTasks_2247_);
lean_inc_ref(v___y_2232_);
v___x_2277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2277_, 0, v___y_2232_);
lean_ctor_set(v___x_2277_, 1, v___x_2276_);
v___x_2278_ = lean_box_usize(v___y_2221_);
v___x_2279_ = lean_box(v___x_2170_);
v___x_2280_ = lean_box(v_val_2166_);
v___x_2281_ = lean_box(v___x_2264_);
lean_inc_ref(v___x_2277_);
lean_inc_ref(v___y_2226_);
lean_inc_ref(v_a_2167_);
v___f_2282_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___boxed), 20, 18);
lean_closure_set(v___f_2282_, 0, v_a_2167_);
lean_closure_set(v___f_2282_, 1, v_opts_2261_);
lean_closure_set(v___f_2282_, 2, v___x_2169_);
lean_closure_set(v___f_2282_, 3, v___y_2224_);
lean_closure_set(v___f_2282_, 4, v___y_2227_);
lean_closure_set(v___f_2282_, 5, v___x_2278_);
lean_closure_set(v___f_2282_, 6, v___x_2279_);
lean_closure_set(v___f_2282_, 7, v_env_2242_);
lean_closure_set(v___f_2282_, 8, v___y_2226_);
lean_closure_set(v___f_2282_, 9, v___x_2277_);
lean_closure_set(v___f_2282_, 10, v_pos_2175_);
lean_closure_set(v___f_2282_, 11, v___x_2280_);
lean_closure_set(v___f_2282_, 12, v___y_2223_);
lean_closure_set(v___f_2282_, 13, v___y_2220_);
lean_closure_set(v___f_2282_, 14, v___y_2222_);
lean_closure_set(v___f_2282_, 15, v___x_2258_);
lean_closure_set(v___f_2282_, 16, v___y_2225_);
lean_closure_set(v___f_2282_, 17, v___x_2281_);
v___x_2283_ = l_Lean_Language_SnapshotTree_waitAll(v___x_2277_);
v___x_2284_ = lean_io_bind_task(v___x_2283_, v___f_2282_, v___y_2236_, v_val_2166_);
v___y_2188_ = v___y_2235_;
v___y_2189_ = v___y_2238_;
v___y_2190_ = v___y_2230_;
v___y_2191_ = v___y_2232_;
v___y_2192_ = v___y_2249_;
v___y_2193_ = v___y_2241_;
v_snapshotTasks_2194_ = v_snapshotTasks_2247_;
v___y_2195_ = v___y_2233_;
v_traceTask_2196_ = v___x_2284_;
goto v___jp_2187_;
}
}
}
v___jp_2285_:
{
lean_object* v_env_2311_; lean_object* v_messages_2312_; lean_object* v_scopes_2313_; lean_object* v_infoState_2314_; lean_object* v_traceState_2315_; lean_object* v_snapshotTasks_2316_; lean_object* v_codeQualityEntryTasks_2317_; 
v_env_2311_ = lean_ctor_get(v___y_2307_, 0);
lean_inc_ref(v_env_2311_);
v_messages_2312_ = lean_ctor_get(v___y_2307_, 1);
lean_inc_ref(v_messages_2312_);
v_scopes_2313_ = lean_ctor_get(v___y_2307_, 2);
lean_inc(v_scopes_2313_);
v_infoState_2314_ = lean_ctor_get(v___y_2307_, 8);
lean_inc_ref(v_infoState_2314_);
v_traceState_2315_ = lean_ctor_get(v___y_2307_, 9);
lean_inc_ref(v_traceState_2315_);
v_snapshotTasks_2316_ = lean_ctor_get(v___y_2307_, 10);
lean_inc_ref(v_snapshotTasks_2316_);
v_codeQualityEntryTasks_2317_ = lean_ctor_get(v___y_2307_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2317_);
v___y_2220_ = v___y_2286_;
v___y_2221_ = v___y_2287_;
v___y_2222_ = v___y_2288_;
v___y_2223_ = v___y_2289_;
v___y_2224_ = v___y_2290_;
v___y_2225_ = v___y_2291_;
v___y_2226_ = v___y_2293_;
v___y_2227_ = v___y_2292_;
v___y_2228_ = v___y_2294_;
v___y_2229_ = v___y_2295_;
v___y_2230_ = v___y_2296_;
v___y_2231_ = v___y_2297_;
v___y_2232_ = v___y_2298_;
v___y_2233_ = v___y_2299_;
v___y_2234_ = v___y_2300_;
v___y_2235_ = v___y_2301_;
v___y_2236_ = v___y_2302_;
v___y_2237_ = v___y_2303_;
v___y_2238_ = v___y_2304_;
v___y_2239_ = v___y_2305_;
v___y_2240_ = v___y_2306_;
v___y_2241_ = v___y_2307_;
v_env_2242_ = v_env_2311_;
v_messages_2243_ = v_messages_2312_;
v_scopes_2244_ = v_scopes_2313_;
v_infoState_2245_ = v_infoState_2314_;
v_traceState_2246_ = v_traceState_2315_;
v_snapshotTasks_2247_ = v_snapshotTasks_2316_;
v_codeQualityEntryTasks_2248_ = v_codeQualityEntryTasks_2317_;
v___y_2249_ = v___y_2308_;
v___y_2250_ = v___y_2309_;
v_reportedCmdState_2251_ = v_reportedCmdState_2310_;
goto v___jp_2219_;
}
v___jp_2319_:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___f_2342_; uint8_t v___x_2343_; 
v___x_2338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2338_, 0, v___y_2337_);
lean_ctor_set(v___x_2338_, 1, v___x_2183_);
lean_inc_ref(v___y_2327_);
lean_inc_n(v_pos_2175_, 2);
lean_inc(v_revCmds_2164_);
lean_inc(v_fst_2163_);
v___x_2339_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab(v_fst_2163_, v_revCmds_2164_, v_cmdState_2176_, v_pos_2175_, v___x_2338_, v___y_2327_, v_a_2167_);
v___x_2340_ = lean_box(v_val_2166_);
v___x_2341_ = lean_box(v___x_2170_);
lean_inc_ref(v_a_2167_);
lean_inc(v___y_2326_);
lean_inc_ref(v___x_2171_);
lean_inc_ref(v___x_2339_);
lean_inc_ref(v___y_2331_);
lean_inc_ref(v___y_2325_);
v___f_2342_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__4___boxed), 13, 11);
lean_closure_set(v___f_2342_, 0, v___y_2325_);
lean_closure_set(v___f_2342_, 1, v___y_2331_);
lean_closure_set(v___f_2342_, 2, v___x_2340_);
lean_closure_set(v___f_2342_, 3, v___x_2185_);
lean_closure_set(v___f_2342_, 4, v___x_2339_);
lean_closure_set(v___f_2342_, 5, v___x_2171_);
lean_closure_set(v___f_2342_, 6, v___y_2326_);
lean_closure_set(v___f_2342_, 7, v___x_2341_);
lean_closure_set(v___f_2342_, 8, v_a_2167_);
lean_closure_set(v___f_2342_, 9, v_pos_2175_);
lean_closure_set(v___f_2342_, 10, v___x_2177_);
v___x_2343_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2178_, v___x_2318_);
if (v___x_2343_ == 0)
{
lean_inc_ref(v___x_2339_);
lean_inc(v___y_2328_);
lean_inc(v___y_2326_);
lean_inc_ref(v___y_2325_);
lean_inc_ref(v___y_2322_);
lean_inc(v___y_2320_);
v___y_2286_ = v___y_2320_;
v___y_2287_ = v___y_2321_;
v___y_2288_ = v___y_2322_;
v___y_2289_ = v___y_2325_;
v___y_2290_ = v___y_2326_;
v___y_2291_ = v___y_2328_;
v___y_2292_ = v___y_2330_;
v___y_2293_ = v___y_2331_;
v___y_2294_ = v___y_2332_;
v___y_2295_ = v___y_2323_;
v___y_2296_ = v___y_2328_;
v___y_2297_ = v___f_2342_;
v___y_2298_ = v___y_2322_;
v___y_2299_ = v___y_2333_;
v___y_2300_ = v___y_2325_;
v___y_2301_ = v___y_2334_;
v___y_2302_ = v___y_2326_;
v___y_2303_ = v___y_2335_;
v___y_2304_ = v___y_2327_;
v___y_2305_ = v___y_2324_;
v___y_2306_ = v___y_2329_;
v___y_2307_ = v___x_2339_;
v___y_2308_ = v___y_2336_;
v___y_2309_ = v___y_2320_;
v_reportedCmdState_2310_ = v___x_2339_;
goto v___jp_2285_;
}
else
{
uint8_t v___x_2344_; 
lean_inc(v_fst_2163_);
v___x_2344_ = l_Lean_Parser_isTerminalCommand(v_fst_2163_);
if (v___x_2344_ == 0)
{
lean_object* v_env_2345_; lean_object* v_messages_2346_; lean_object* v_scopes_2347_; lean_object* v_infoState_2348_; lean_object* v_traceState_2349_; lean_object* v_snapshotTasks_2350_; lean_object* v_codeQualityEntryTasks_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; 
v_env_2345_ = lean_ctor_get(v___x_2339_, 0);
lean_inc_ref_n(v_env_2345_, 2);
v_messages_2346_ = lean_ctor_get(v___x_2339_, 1);
lean_inc_ref(v_messages_2346_);
v_scopes_2347_ = lean_ctor_get(v___x_2339_, 2);
lean_inc(v_scopes_2347_);
v_infoState_2348_ = lean_ctor_get(v___x_2339_, 8);
lean_inc_ref(v_infoState_2348_);
v_traceState_2349_ = lean_ctor_get(v___x_2339_, 9);
lean_inc_ref(v_traceState_2349_);
v_snapshotTasks_2350_ = lean_ctor_get(v___x_2339_, 10);
lean_inc_ref(v_snapshotTasks_2350_);
v_codeQualityEntryTasks_2351_ = lean_ctor_get(v___x_2339_, 12);
lean_inc_ref(v_codeQualityEntryTasks_2351_);
v___x_2352_ = lean_mk_empty_array_with_capacity(v___y_2330_);
lean_inc_ref(v___x_2352_);
v___x_2353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2353_, 0, v___x_2352_);
lean_inc_n(v___y_2326_, 4);
v___x_2354_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2354_, 0, v___x_2353_);
lean_ctor_set(v___x_2354_, 1, v___x_2352_);
lean_ctor_set(v___x_2354_, 2, v___y_2326_);
lean_ctor_set(v___x_2354_, 3, v___y_2326_);
lean_ctor_set_usize(v___x_2354_, 4, v___y_2321_);
v___x_2355_ = l_Lean_NameSet_empty;
lean_inc_ref_n(v___x_2354_, 2);
v___x_2356_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2356_, 0, v___x_2354_);
lean_ctor_set(v___x_2356_, 1, v___x_2354_);
lean_ctor_set(v___x_2356_, 2, v___x_2355_);
v___x_2357_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2358_ = l_Lean_Options_empty;
v___x_2359_ = lean_box(0);
v___x_2360_ = lean_mk_empty_array_with_capacity(v___y_2326_);
lean_inc_ref_n(v___x_2360_, 3);
lean_inc_n(v___x_2169_, 2);
v___x_2361_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v___x_2361_, 0, v___x_2357_);
lean_ctor_set(v___x_2361_, 1, v___x_2358_);
lean_ctor_set(v___x_2361_, 2, v___x_2169_);
lean_ctor_set(v___x_2361_, 3, v___x_2359_);
lean_ctor_set(v___x_2361_, 4, v___x_2359_);
lean_ctor_set(v___x_2361_, 5, v___x_2360_);
lean_ctor_set(v___x_2361_, 6, v___x_2360_);
lean_ctor_set(v___x_2361_, 7, v___x_2359_);
lean_ctor_set(v___x_2361_, 8, v___x_2359_);
lean_ctor_set(v___x_2361_, 9, v___x_2359_);
lean_ctor_set_uint8(v___x_2361_, sizeof(void*)*10, v_val_2166_);
lean_ctor_set_uint8(v___x_2361_, sizeof(void*)*10 + 1, v_val_2166_);
lean_ctor_set_uint8(v___x_2361_, sizeof(void*)*10 + 2, v_val_2166_);
v___x_2362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2362_, 0, v___x_2361_);
lean_ctor_set(v___x_2362_, 1, v___x_2359_);
v___x_2363_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__0);
v___x_2364_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__3___closed__3));
v___x_2365_ = l_Lean_DeclNameGenerator_ofPrefix(v___x_2169_);
v___x_2366_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2367_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2367_, 0, v___x_2366_);
lean_ctor_set(v___x_2367_, 1, v___x_2366_);
lean_ctor_set(v___x_2367_, 2, v___x_2354_);
lean_ctor_set_uint8(v___x_2367_, sizeof(void*)*3, v___x_2170_);
v___x_2368_ = lean_box(0);
lean_inc_ref(v___y_2331_);
v___x_2369_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v___x_2369_, 0, v_env_2345_);
lean_ctor_set(v___x_2369_, 1, v___x_2356_);
lean_ctor_set(v___x_2369_, 2, v___x_2362_);
lean_ctor_set(v___x_2369_, 3, v___x_2355_);
lean_ctor_set(v___x_2369_, 4, v___x_2363_);
lean_ctor_set(v___x_2369_, 5, v___y_2326_);
lean_ctor_set(v___x_2369_, 6, v___x_2364_);
lean_ctor_set(v___x_2369_, 7, v___x_2365_);
lean_ctor_set(v___x_2369_, 8, v___x_2367_);
lean_ctor_set(v___x_2369_, 9, v___y_2331_);
lean_ctor_set(v___x_2369_, 10, v___x_2360_);
lean_ctor_set(v___x_2369_, 11, v___x_2368_);
lean_ctor_set(v___x_2369_, 12, v___x_2360_);
lean_inc(v___y_2328_);
lean_inc_ref(v___y_2325_);
lean_inc_ref(v___y_2322_);
lean_inc(v___y_2320_);
v___y_2220_ = v___y_2320_;
v___y_2221_ = v___y_2321_;
v___y_2222_ = v___y_2322_;
v___y_2223_ = v___y_2325_;
v___y_2224_ = v___y_2326_;
v___y_2225_ = v___y_2328_;
v___y_2226_ = v___y_2331_;
v___y_2227_ = v___y_2330_;
v___y_2228_ = v___y_2332_;
v___y_2229_ = v___y_2323_;
v___y_2230_ = v___y_2328_;
v___y_2231_ = v___f_2342_;
v___y_2232_ = v___y_2322_;
v___y_2233_ = v___y_2333_;
v___y_2234_ = v___y_2325_;
v___y_2235_ = v___y_2334_;
v___y_2236_ = v___y_2326_;
v___y_2237_ = v___y_2335_;
v___y_2238_ = v___y_2327_;
v___y_2239_ = v___y_2324_;
v___y_2240_ = v___y_2329_;
v___y_2241_ = v___x_2339_;
v_env_2242_ = v_env_2345_;
v_messages_2243_ = v_messages_2346_;
v_scopes_2244_ = v_scopes_2347_;
v_infoState_2245_ = v_infoState_2348_;
v_traceState_2246_ = v_traceState_2349_;
v_snapshotTasks_2247_ = v_snapshotTasks_2350_;
v_codeQualityEntryTasks_2248_ = v_codeQualityEntryTasks_2351_;
v___y_2249_ = v___y_2336_;
v___y_2250_ = v___y_2320_;
v_reportedCmdState_2251_ = v___x_2369_;
goto v___jp_2219_;
}
else
{
lean_inc_ref(v___x_2339_);
lean_inc(v___y_2328_);
lean_inc(v___y_2326_);
lean_inc_ref(v___y_2325_);
lean_inc_ref(v___y_2322_);
lean_inc(v___y_2320_);
v___y_2286_ = v___y_2320_;
v___y_2287_ = v___y_2321_;
v___y_2288_ = v___y_2322_;
v___y_2289_ = v___y_2325_;
v___y_2290_ = v___y_2326_;
v___y_2291_ = v___y_2328_;
v___y_2292_ = v___y_2330_;
v___y_2293_ = v___y_2331_;
v___y_2294_ = v___y_2332_;
v___y_2295_ = v___y_2323_;
v___y_2296_ = v___y_2328_;
v___y_2297_ = v___f_2342_;
v___y_2298_ = v___y_2322_;
v___y_2299_ = v___y_2333_;
v___y_2300_ = v___y_2325_;
v___y_2301_ = v___y_2334_;
v___y_2302_ = v___y_2326_;
v___y_2303_ = v___y_2335_;
v___y_2304_ = v___y_2327_;
v___y_2305_ = v___y_2324_;
v___y_2306_ = v___y_2329_;
v___y_2307_ = v___x_2339_;
v___y_2308_ = v___y_2336_;
v___y_2309_ = v___y_2320_;
v_reportedCmdState_2310_ = v___x_2339_;
goto v___jp_2285_;
}
}
}
v___jp_2370_:
{
lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; size_t v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; 
v___x_2376_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_2168_);
v___x_2377_ = l_IO_CancelToken_new();
v___x_2378_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
lean_inc(v___x_2169_);
v___x_2379_ = l_Lean_Name_str___override(v___x_2169_, v___x_2378_);
v___x_2380_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2381_ = l_Lean_Name_str___override(v___x_2379_, v___x_2380_);
v___x_2382_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2383_ = l_Lean_Name_str___override(v___x_2381_, v___x_2382_);
v___x_2384_ = l_Lean_Name_str___override(v___x_2383_, v___x_2380_);
v___x_2385_ = lean_unsigned_to_nat(0u);
v___x_2386_ = l_Lean_Name_num___override(v___x_2384_, v___x_2385_);
v___x_2387_ = l_Lean_Name_str___override(v___x_2386_, v___x_2380_);
v___x_2388_ = l_Lean_Name_str___override(v___x_2387_, v___x_2382_);
v___x_2389_ = l_Lean_Name_str___override(v___x_2388_, v___x_2380_);
v___x_2390_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2391_ = l_Lean_Name_str___override(v___x_2389_, v___x_2390_);
v___x_2392_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2393_ = l_Lean_Name_str___override(v___x_2391_, v___x_2392_);
v___x_2394_ = l_Lean_Name_toString(v___x_2393_, v___x_2170_);
v___x_2395_ = lean_box(0);
v___x_2396_ = lean_unsigned_to_nat(32u);
v___x_2397_ = lean_mk_empty_array_with_capacity(v___x_2396_);
lean_dec_ref(v___x_2397_);
v___x_2398_ = ((size_t)5ULL);
v___x_2399_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
lean_inc_ref_n(v___x_2394_, 2);
v___x_2400_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2400_, 0, v___x_2394_);
lean_ctor_set(v___x_2400_, 1, v___x_2376_);
lean_ctor_set(v___x_2400_, 2, v___x_2395_);
lean_ctor_set(v___x_2400_, 3, v___x_2399_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*4, v_val_2166_);
v___x_2401_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2402_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2402_, 0, v___x_2394_);
lean_ctor_set(v___x_2402_, 1, v___x_2401_);
lean_ctor_set(v___x_2402_, 2, v___x_2395_);
lean_ctor_set(v___x_2402_, 3, v___x_2399_);
lean_ctor_set_uint8(v___x_2402_, sizeof(void*)*4, v_val_2166_);
lean_inc(v___y_2374_);
v___x_2403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2403_, 0, v___y_2374_);
v___x_2404_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2403_);
lean_inc_ref(v___x_2377_);
v___x_2405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2405_, 0, v___x_2377_);
v___x_2406_ = l_IO_Promise_result_x21___redArg(v___x_2183_);
lean_inc_ref(v___x_2406_);
lean_inc(v___x_2404_);
lean_inc_ref_n(v___x_2403_, 3);
v___x_2407_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2407_, 0, v___x_2403_);
lean_ctor_set(v___x_2407_, 1, v___x_2404_);
lean_ctor_set(v___x_2407_, 2, v___x_2405_);
lean_ctor_set(v___x_2407_, 3, v___x_2406_);
v___x_2408_ = l_IO_Promise_result_x21___redArg(v___x_2184_);
lean_inc_ref(v___x_2408_);
lean_inc_n(v___y_2373_, 3);
v___x_2409_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2409_, 0, v___x_2403_);
lean_ctor_set(v___x_2409_, 1, v___y_2373_);
lean_ctor_set(v___x_2409_, 2, v___x_2395_);
lean_ctor_set(v___x_2409_, 3, v___x_2408_);
v___x_2410_ = l_IO_Promise_result_x21___redArg(v___x_2185_);
lean_inc_ref(v___x_2410_);
v___x_2411_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2403_);
lean_ctor_set(v___x_2411_, 1, v___y_2373_);
lean_ctor_set(v___x_2411_, 2, v___x_2395_);
lean_ctor_set(v___x_2411_, 3, v___x_2410_);
v___x_2412_ = l_IO_Promise_result_x21___redArg(v___x_2186_);
v___x_2413_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2395_);
lean_ctor_set(v___x_2413_, 1, v___y_2373_);
lean_ctor_set(v___x_2413_, 2, v___x_2395_);
lean_ctor_set(v___x_2413_, 3, v___x_2412_);
lean_inc_ref(v___x_2402_);
v___x_2414_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2414_, 0, v___x_2402_);
lean_ctor_set(v___x_2414_, 1, v___x_2407_);
lean_ctor_set(v___x_2414_, 2, v___x_2409_);
lean_ctor_set(v___x_2414_, 3, v___x_2411_);
lean_ctor_set(v___x_2414_, 4, v___x_2413_);
v___x_2415_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2400_);
lean_ctor_set(v___x_2415_, 1, v___y_2374_);
lean_ctor_set(v___x_2415_, 2, v___y_2372_);
lean_ctor_set(v___x_2415_, 3, v___x_2414_);
lean_ctor_set(v___x_2415_, 4, v___y_2375_);
v___x_2416_ = lean_io_promise_resolve(v___x_2415_, v_prom_2179_);
if (lean_obj_tag(v_old_x3f_2180_) == 0)
{
v___y_2320_ = v___x_2395_;
v___y_2321_ = v___x_2398_;
v___y_2322_ = v___x_2402_;
v___y_2323_ = v___x_2404_;
v___y_2324_ = v___x_2406_;
v___y_2325_ = v___x_2394_;
v___y_2326_ = v___x_2385_;
v___y_2327_ = v___x_2377_;
v___y_2328_ = v___x_2395_;
v___y_2329_ = v___x_2403_;
v___y_2330_ = v___x_2396_;
v___y_2331_ = v___x_2399_;
v___y_2332_ = v___x_2408_;
v___y_2333_ = v___y_2373_;
v___y_2334_ = v___y_2371_;
v___y_2335_ = v___x_2410_;
v___y_2336_ = v___x_2395_;
v___y_2337_ = v___x_2395_;
goto v___jp_2319_;
}
else
{
lean_object* v_val_2417_; lean_object* v___x_2419_; uint8_t v_isShared_2420_; uint8_t v_isSharedCheck_2428_; 
v_val_2417_ = lean_ctor_get(v_old_x3f_2180_, 0);
v_isSharedCheck_2428_ = !lean_is_exclusive(v_old_x3f_2180_);
if (v_isSharedCheck_2428_ == 0)
{
v___x_2419_ = v_old_x3f_2180_;
v_isShared_2420_ = v_isSharedCheck_2428_;
goto v_resetjp_2418_;
}
else
{
lean_inc(v_val_2417_);
lean_dec(v_old_x3f_2180_);
v___x_2419_ = lean_box(0);
v_isShared_2420_ = v_isSharedCheck_2428_;
goto v_resetjp_2418_;
}
v_resetjp_2418_:
{
lean_object* v_elabSnap_2421_; lean_object* v_stx_2422_; lean_object* v_elabSnap_2423_; lean_object* v___x_2424_; lean_object* v___x_2426_; 
v_elabSnap_2421_ = lean_ctor_get(v_val_2417_, 3);
lean_inc_ref(v_elabSnap_2421_);
v_stx_2422_ = lean_ctor_get(v_val_2417_, 1);
lean_inc(v_stx_2422_);
lean_dec(v_val_2417_);
v_elabSnap_2423_ = lean_ctor_get(v_elabSnap_2421_, 1);
lean_inc_ref(v_elabSnap_2423_);
lean_dec_ref(v_elabSnap_2421_);
v___x_2424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2424_, 0, v_stx_2422_);
lean_ctor_set(v___x_2424_, 1, v_elabSnap_2423_);
if (v_isShared_2420_ == 0)
{
lean_ctor_set(v___x_2419_, 0, v___x_2424_);
v___x_2426_ = v___x_2419_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v___x_2424_);
v___x_2426_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
v___y_2320_ = v___x_2395_;
v___y_2321_ = v___x_2398_;
v___y_2322_ = v___x_2402_;
v___y_2323_ = v___x_2404_;
v___y_2324_ = v___x_2406_;
v___y_2325_ = v___x_2394_;
v___y_2326_ = v___x_2385_;
v___y_2327_ = v___x_2377_;
v___y_2328_ = v___x_2395_;
v___y_2329_ = v___x_2403_;
v___y_2330_ = v___x_2396_;
v___y_2331_ = v___x_2399_;
v___y_2332_ = v___x_2408_;
v___y_2333_ = v___y_2373_;
v___y_2334_ = v___y_2371_;
v___y_2335_ = v___x_2410_;
v___y_2336_ = v___x_2395_;
v___y_2337_ = v___x_2426_;
goto v___jp_2319_;
}
}
}
}
v___jp_2429_:
{
lean_object* v___x_2433_; uint8_t v___x_2434_; 
v___x_2433_ = l_Lean_Language_SnapshotTask_ReportingRange_ofOptionInheriting(v___y_2432_);
lean_inc(v_fst_2163_);
v___x_2434_ = l_Lean_Parser_isTerminalCommand(v_fst_2163_);
if (v___x_2434_ == 0)
{
lean_object* v___x_2435_; lean_object* v_toProcessingContext_2436_; lean_object* v_pos_2437_; lean_object* v_endPos_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; 
v___x_2435_ = lean_io_promise_new();
v_toProcessingContext_2436_ = lean_ctor_get(v_a_2167_, 0);
v_pos_2437_ = lean_ctor_get(v_fst_2165_, 0);
v_endPos_2438_ = lean_ctor_get(v_toProcessingContext_2436_, 3);
lean_inc(v___x_2435_);
v___x_2439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2439_, 0, v___x_2435_);
v___x_2440_ = lean_box(0);
lean_inc(v_endPos_2438_);
lean_inc(v_pos_2437_);
v___x_2441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2441_, 0, v_pos_2437_);
lean_ctor_set(v___x_2441_, 1, v_endPos_2438_);
v___x_2442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2442_, 0, v___x_2441_);
v___x_2443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2443_, 0, v_parseCancelTk_2181_);
v___x_2444_ = l_IO_Promise_result_x21___redArg(v___x_2435_);
lean_dec(v___x_2435_);
v___x_2445_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2445_, 0, v___x_2440_);
lean_ctor_set(v___x_2445_, 1, v___x_2442_);
lean_ctor_set(v___x_2445_, 2, v___x_2443_);
lean_ctor_set(v___x_2445_, 3, v___x_2444_);
v___x_2446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2446_, 0, v___x_2445_);
v___y_2371_ = v___x_2439_;
v___y_2372_ = v___y_2430_;
v___y_2373_ = v___x_2433_;
v___y_2374_ = v___y_2431_;
v___y_2375_ = v___x_2446_;
goto v___jp_2370_;
}
else
{
lean_object* v___x_2447_; 
lean_dec_ref(v_parseCancelTk_2181_);
v___x_2447_ = lean_box(0);
v___y_2371_ = v___x_2447_;
v___y_2372_ = v___y_2430_;
v___y_2373_ = v___x_2433_;
v___y_2374_ = v___y_2431_;
v___y_2375_ = v___x_2447_;
goto v___jp_2370_;
}
}
v___jp_2448_:
{
lean_object* v___x_2451_; 
lean_inc(v_fst_2163_);
v___x_2451_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(v_fst_2163_);
if (lean_obj_tag(v___x_2451_) == 0)
{
lean_object* v___x_2452_; 
v___x_2452_ = lean_box(0);
v___y_2430_ = v_snd_2450_;
v___y_2431_ = v_fst_2449_;
v___y_2432_ = v___x_2452_;
goto v___jp_2429_;
}
else
{
lean_object* v_val_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2461_; 
v_val_2453_ = lean_ctor_get(v___x_2451_, 0);
v_isSharedCheck_2461_ = !lean_is_exclusive(v___x_2451_);
if (v_isSharedCheck_2461_ == 0)
{
v___x_2455_ = v___x_2451_;
v_isShared_2456_ = v_isSharedCheck_2461_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_val_2453_);
lean_dec(v___x_2451_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2461_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
lean_object* v___x_2457_; lean_object* v___x_2459_; 
lean_inc(v_val_2453_);
v___x_2457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2457_, 0, v_val_2453_);
lean_ctor_set(v___x_2457_, 1, v_val_2453_);
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 0, v___x_2457_);
v___x_2459_ = v___x_2455_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v___x_2457_);
v___x_2459_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
v___y_2430_ = v_snd_2450_;
v___y_2431_ = v_fst_2449_;
v___y_2432_ = v___x_2459_;
goto v___jp_2429_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8___boxed(lean_object** _args){
lean_object* v_fst_2466_ = _args[0];
lean_object* v_revCmds_2467_ = _args[1];
lean_object* v_fst_2468_ = _args[2];
lean_object* v_val_2469_ = _args[3];
lean_object* v_a_2470_ = _args[4];
lean_object* v_snd_2471_ = _args[5];
lean_object* v___x_2472_ = _args[6];
lean_object* v___x_2473_ = _args[7];
lean_object* v___x_2474_ = _args[8];
lean_object* v___f_2475_ = _args[9];
lean_object* v___f_2476_ = _args[10];
lean_object* v___f_2477_ = _args[11];
lean_object* v_pos_2478_ = _args[12];
lean_object* v_cmdState_2479_ = _args[13];
lean_object* v___x_2480_ = _args[14];
lean_object* v_opts_2481_ = _args[15];
lean_object* v_prom_2482_ = _args[16];
lean_object* v_old_x3f_2483_ = _args[17];
lean_object* v_parseCancelTk_2484_ = _args[18];
lean_object* v___y_2485_ = _args[19];
_start:
{
uint8_t v_val_38120__boxed_2486_; uint8_t v___x_38123__boxed_2487_; lean_object* v_res_2488_; 
v_val_38120__boxed_2486_ = lean_unbox(v_val_2469_);
v___x_38123__boxed_2487_ = lean_unbox(v___x_2473_);
v_res_2488_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8(v_fst_2466_, v_revCmds_2467_, v_fst_2468_, v_val_38120__boxed_2486_, v_a_2470_, v_snd_2471_, v___x_2472_, v___x_38123__boxed_2487_, v___x_2474_, v___f_2475_, v___f_2476_, v___f_2477_, v_pos_2478_, v_cmdState_2479_, v___x_2480_, v_opts_2481_, v_prom_2482_, v_old_x3f_2483_, v_parseCancelTk_2484_);
lean_dec(v_prom_2482_);
lean_dec_ref(v_opts_2481_);
lean_dec_ref(v_a_2470_);
return v_res_2488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(lean_object* v_old_x3f_2491_, lean_object* v_parserState_2492_, lean_object* v_cmdState_2493_, lean_object* v_prom_2494_, uint8_t v_sync_2495_, lean_object* v_parseCancelTk_2496_, lean_object* v_revCmds_2497_, lean_object* v_a_2498_){
_start:
{
lean_object* v_toSnapshot_2501_; lean_object* v_stx_2502_; lean_object* v_parserState_2503_; lean_object* v_elabSnap_2504_; lean_object* v_val_2505_; lean_object* v_newParserState_2506_; lean_object* v___y_2540_; lean_object* v___f_2541_; lean_object* v___f_2542_; lean_object* v___f_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; uint8_t v___y_2547_; lean_object* v___y_2548_; lean_object* v___y_2549_; lean_object* v___y_2550_; lean_object* v___y_2551_; lean_object* v___y_2552_; lean_object* v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v___y_2557_; uint8_t v___y_2558_; lean_object* v___y_2559_; lean_object* v___y_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; lean_object* v___y_2563_; uint8_t v___y_2572_; lean_object* v___y_2573_; lean_object* v___y_2574_; lean_object* v___y_2575_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2579_; uint8_t v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v_fst_2586_; lean_object* v_snd_2587_; lean_object* v___y_2600_; uint8_t v___y_2601_; lean_object* v___y_2602_; lean_object* v___y_2637_; lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; lean_object* v___x_2673_; 
v___f_2541_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__0));
v___f_2542_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__1));
v___f_2543_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__2));
v___x_2544_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2545_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_2673_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__6));
if (lean_obj_tag(v_old_x3f_2491_) == 1)
{
lean_object* v_val_2706_; lean_object* v_nextCmdSnap_x3f_2707_; 
v_val_2706_ = lean_ctor_get(v_old_x3f_2491_, 0);
v_nextCmdSnap_x3f_2707_ = lean_ctor_get(v_val_2706_, 4);
if (lean_obj_tag(v_nextCmdSnap_x3f_2707_) == 0)
{
goto v___jp_2674_;
}
else
{
lean_object* v_toSnapshot_2708_; lean_object* v_stx_2709_; lean_object* v_parserState_2710_; lean_object* v_elabSnap_2711_; lean_object* v_val_2712_; lean_object* v___x_2713_; 
v_toSnapshot_2708_ = lean_ctor_get(v_val_2706_, 0);
v_stx_2709_ = lean_ctor_get(v_val_2706_, 1);
v_parserState_2710_ = lean_ctor_get(v_val_2706_, 2);
v_elabSnap_2711_ = lean_ctor_get(v_val_2706_, 3);
v_val_2712_ = lean_ctor_get(v_nextCmdSnap_x3f_2707_, 0);
lean_inc(v_val_2712_);
v___x_2713_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_2712_);
if (lean_obj_tag(v___x_2713_) == 1)
{
lean_object* v_val_2714_; lean_object* v_nextCmdSnap_x3f_2715_; 
v_val_2714_ = lean_ctor_get(v___x_2713_, 0);
lean_inc(v_val_2714_);
lean_dec_ref_known(v___x_2713_, 1);
v_nextCmdSnap_x3f_2715_ = lean_ctor_get(v_val_2714_, 4);
lean_inc(v_nextCmdSnap_x3f_2715_);
lean_dec(v_val_2714_);
if (lean_obj_tag(v_nextCmdSnap_x3f_2715_) == 0)
{
goto v___jp_2674_;
}
else
{
lean_object* v_val_2716_; lean_object* v___x_2717_; 
v_val_2716_ = lean_ctor_get(v_nextCmdSnap_x3f_2715_, 0);
lean_inc(v_val_2716_);
lean_dec_ref_known(v_nextCmdSnap_x3f_2715_, 1);
v___x_2717_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_2716_);
if (lean_obj_tag(v___x_2717_) == 1)
{
lean_object* v_val_2718_; lean_object* v_parserState_2719_; lean_object* v_pos_2720_; uint8_t v___x_2721_; 
v_val_2718_ = lean_ctor_get(v___x_2717_, 0);
lean_inc(v_val_2718_);
lean_dec_ref_known(v___x_2717_, 1);
v_parserState_2719_ = lean_ctor_get(v_val_2718_, 2);
lean_inc_ref(v_parserState_2719_);
lean_dec(v_val_2718_);
v_pos_2720_ = lean_ctor_get(v_parserState_2719_, 0);
lean_inc(v_pos_2720_);
lean_dec_ref(v_parserState_2719_);
v___x_2721_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_2720_, v_a_2498_);
lean_dec(v_pos_2720_);
if (v___x_2721_ == 0)
{
goto v___jp_2674_;
}
else
{
lean_inc(v_val_2712_);
lean_inc_ref(v_elabSnap_2711_);
lean_inc_ref_n(v_parserState_2710_, 2);
lean_inc(v_stx_2709_);
lean_inc_ref(v_toSnapshot_2708_);
lean_dec_ref_known(v_old_x3f_2491_, 1);
lean_dec_ref(v_parseCancelTk_2496_);
lean_dec_ref(v_cmdState_2493_);
lean_dec_ref(v_parserState_2492_);
v_toSnapshot_2501_ = v_toSnapshot_2708_;
v_stx_2502_ = v_stx_2709_;
v_parserState_2503_ = v_parserState_2710_;
v_elabSnap_2504_ = v_elabSnap_2711_;
v_val_2505_ = v_val_2712_;
v_newParserState_2506_ = v_parserState_2710_;
goto v___jp_2500_;
}
}
else
{
lean_dec(v___x_2717_);
goto v___jp_2674_;
}
}
}
else
{
lean_dec(v___x_2713_);
goto v___jp_2674_;
}
}
}
else
{
goto v___jp_2674_;
}
v___jp_2500_:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v_resultSnap_2509_; lean_object* v_task_2510_; lean_object* v___x_2512_; uint8_t v_isShared_2513_; uint8_t v_isSharedCheck_2533_; 
v___x_2507_ = lean_io_promise_new();
v___x_2508_ = l_IO_CancelToken_new();
v_resultSnap_2509_ = lean_ctor_get(v_elabSnap_2504_, 2);
lean_inc_ref(v_resultSnap_2509_);
v_task_2510_ = lean_ctor_get(v_resultSnap_2509_, 3);
v_isSharedCheck_2533_ = !lean_is_exclusive(v_resultSnap_2509_);
if (v_isSharedCheck_2533_ == 0)
{
lean_object* v_unused_2534_; lean_object* v_unused_2535_; lean_object* v_unused_2536_; 
v_unused_2534_ = lean_ctor_get(v_resultSnap_2509_, 2);
lean_dec(v_unused_2534_);
v_unused_2535_ = lean_ctor_get(v_resultSnap_2509_, 1);
lean_dec(v_unused_2535_);
v_unused_2536_ = lean_ctor_get(v_resultSnap_2509_, 0);
lean_dec(v_unused_2536_);
v___x_2512_ = v_resultSnap_2509_;
v_isShared_2513_ = v_isSharedCheck_2533_;
goto v_resetjp_2511_;
}
else
{
lean_inc(v_task_2510_);
lean_dec(v_resultSnap_2509_);
v___x_2512_ = lean_box(0);
v_isShared_2513_ = v_isSharedCheck_2533_;
goto v_resetjp_2511_;
}
v_resetjp_2511_:
{
lean_object* v___x_2514_; lean_object* v___f_2515_; lean_object* v___x_2516_; uint8_t v___x_2517_; lean_object* v___x_2518_; lean_object* v_toProcessingContext_2519_; lean_object* v_pos_2520_; lean_object* v_endPos_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2528_; 
v___x_2514_ = lean_box(v_sync_2495_);
lean_inc_ref(v_a_2498_);
lean_inc_ref(v___x_2508_);
lean_inc(v___x_2507_);
lean_inc_ref(v_newParserState_2506_);
lean_inc(v_stx_2502_);
v___f_2515_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__1___boxed), 10, 8);
lean_closure_set(v___f_2515_, 0, v_val_2505_);
lean_closure_set(v___f_2515_, 1, v_stx_2502_);
lean_closure_set(v___f_2515_, 2, v_revCmds_2497_);
lean_closure_set(v___f_2515_, 3, v_newParserState_2506_);
lean_closure_set(v___f_2515_, 4, v___x_2507_);
lean_closure_set(v___f_2515_, 5, v___x_2514_);
lean_closure_set(v___f_2515_, 6, v___x_2508_);
lean_closure_set(v___f_2515_, 7, v_a_2498_);
v___x_2516_ = lean_unsigned_to_nat(0u);
v___x_2517_ = 1;
v___x_2518_ = l_BaseIO_chainTask___redArg(v_task_2510_, v___f_2515_, v___x_2516_, v___x_2517_);
v_toProcessingContext_2519_ = lean_ctor_get(v_a_2498_, 0);
v_pos_2520_ = lean_ctor_get(v_newParserState_2506_, 0);
lean_inc(v_pos_2520_);
lean_dec_ref(v_newParserState_2506_);
v_endPos_2521_ = lean_ctor_get(v_toProcessingContext_2519_, 3);
v___x_2522_ = lean_box(0);
lean_inc(v_endPos_2521_);
v___x_2523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2523_, 0, v_pos_2520_);
lean_ctor_set(v___x_2523_, 1, v_endPos_2521_);
v___x_2524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2524_, 0, v___x_2523_);
v___x_2525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2525_, 0, v___x_2508_);
v___x_2526_ = l_IO_Promise_result_x21___redArg(v___x_2507_);
lean_dec(v___x_2507_);
if (v_isShared_2513_ == 0)
{
lean_ctor_set(v___x_2512_, 3, v___x_2526_);
lean_ctor_set(v___x_2512_, 2, v___x_2525_);
lean_ctor_set(v___x_2512_, 1, v___x_2524_);
lean_ctor_set(v___x_2512_, 0, v___x_2522_);
v___x_2528_ = v___x_2512_;
goto v_reusejp_2527_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2532_, 1, v___x_2524_);
lean_ctor_set(v_reuseFailAlloc_2532_, 2, v___x_2525_);
lean_ctor_set(v_reuseFailAlloc_2532_, 3, v___x_2526_);
v___x_2528_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2527_;
}
v_reusejp_2527_:
{
lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; 
v___x_2529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2528_);
v___x_2530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2530_, 0, v_toSnapshot_2501_);
lean_ctor_set(v___x_2530_, 1, v_stx_2502_);
lean_ctor_set(v___x_2530_, 2, v_parserState_2503_);
lean_ctor_set(v___x_2530_, 3, v_elabSnap_2504_);
lean_ctor_set(v___x_2530_, 4, v___x_2529_);
v___x_2531_ = lean_io_promise_resolve(v___x_2530_, v_prom_2494_);
lean_dec(v_prom_2494_);
return v___x_2531_;
}
}
}
v___jp_2537_:
{
lean_object* v___x_2538_; 
v___x_2538_ = lean_box(0);
return v___x_2538_;
}
v___jp_2539_:
{
goto v___jp_2537_;
}
v___jp_2546_:
{
lean_object* v___x_2564_; uint8_t v___x_2565_; 
v___x_2564_ = l_Lean_Language_SnapshotTask_ReportingRange_ofOptionInheriting(v___y_2563_);
v___x_2565_ = l_Lean_Parser_isTerminalCommand(v___y_2551_);
if (v___x_2565_ == 0)
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; 
v___x_2566_ = lean_io_promise_new();
v___x_2567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2567_, 0, v___x_2566_);
v___x_2568_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2564_, v___y_2552_, v___y_2555_, v_revCmds_2497_, v___y_2557_, v___y_2547_, v_a_2498_, v___y_2556_, v___y_2562_, v___y_2558_, v___y_2549_, v___y_2559_, v___y_2560_, v___x_2544_, v___f_2543_, v___f_2542_, v___f_2541_, v___y_2554_, v_cmdState_2493_, v___y_2561_, v___x_2545_, v___y_2553_, v___y_2550_, v___y_2548_, v_prom_2494_, v_old_x3f_2491_, v_parseCancelTk_2496_, v___x_2567_);
lean_dec(v_prom_2494_);
lean_dec_ref(v___y_2553_);
lean_dec(v___y_2560_);
lean_dec(v___y_2552_);
v___y_2540_ = v___x_2568_;
goto v___jp_2539_;
}
else
{
lean_object* v___x_2569_; lean_object* v___x_2570_; 
v___x_2569_ = lean_box(0);
v___x_2570_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2564_, v___y_2552_, v___y_2555_, v_revCmds_2497_, v___y_2557_, v___y_2547_, v_a_2498_, v___y_2556_, v___y_2562_, v___y_2558_, v___y_2549_, v___y_2559_, v___y_2560_, v___x_2544_, v___f_2543_, v___f_2542_, v___f_2541_, v___y_2554_, v_cmdState_2493_, v___y_2561_, v___x_2545_, v___y_2553_, v___y_2550_, v___y_2548_, v_prom_2494_, v_old_x3f_2491_, v_parseCancelTk_2496_, v___x_2569_);
lean_dec(v_prom_2494_);
lean_dec_ref(v___y_2553_);
lean_dec(v___y_2560_);
lean_dec(v___y_2552_);
v___y_2540_ = v___x_2570_;
goto v___jp_2539_;
}
}
v___jp_2571_:
{
lean_object* v___x_2588_; 
lean_inc(v___y_2585_);
v___x_2588_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_getNiceCommandStartPos_x3f(v___y_2585_);
if (lean_obj_tag(v___x_2588_) == 0)
{
lean_object* v___x_2589_; 
v___x_2589_ = lean_box(0);
v___y_2547_ = v___y_2572_;
v___y_2548_ = v_snd_2587_;
v___y_2549_ = v_fst_2586_;
v___y_2550_ = v___y_2573_;
v___y_2551_ = v___y_2585_;
v___y_2552_ = v___y_2574_;
v___y_2553_ = v___y_2575_;
v___y_2554_ = v___y_2576_;
v___y_2555_ = v___y_2577_;
v___y_2556_ = v___y_2578_;
v___y_2557_ = v___y_2579_;
v___y_2558_ = v___y_2580_;
v___y_2559_ = v___y_2581_;
v___y_2560_ = v___y_2582_;
v___y_2561_ = v___y_2583_;
v___y_2562_ = v___y_2584_;
v___y_2563_ = v___x_2589_;
goto v___jp_2546_;
}
else
{
lean_object* v_val_2590_; lean_object* v___x_2592_; uint8_t v_isShared_2593_; uint8_t v_isSharedCheck_2598_; 
v_val_2590_ = lean_ctor_get(v___x_2588_, 0);
v_isSharedCheck_2598_ = !lean_is_exclusive(v___x_2588_);
if (v_isSharedCheck_2598_ == 0)
{
v___x_2592_ = v___x_2588_;
v_isShared_2593_ = v_isSharedCheck_2598_;
goto v_resetjp_2591_;
}
else
{
lean_inc(v_val_2590_);
lean_dec(v___x_2588_);
v___x_2592_ = lean_box(0);
v_isShared_2593_ = v_isSharedCheck_2598_;
goto v_resetjp_2591_;
}
v_resetjp_2591_:
{
lean_object* v___x_2594_; lean_object* v___x_2596_; 
lean_inc(v_val_2590_);
v___x_2594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2594_, 0, v_val_2590_);
lean_ctor_set(v___x_2594_, 1, v_val_2590_);
if (v_isShared_2593_ == 0)
{
lean_ctor_set(v___x_2592_, 0, v___x_2594_);
v___x_2596_ = v___x_2592_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v___x_2594_);
v___x_2596_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
v___y_2547_ = v___y_2572_;
v___y_2548_ = v_snd_2587_;
v___y_2549_ = v_fst_2586_;
v___y_2550_ = v___y_2573_;
v___y_2551_ = v___y_2585_;
v___y_2552_ = v___y_2574_;
v___y_2553_ = v___y_2575_;
v___y_2554_ = v___y_2576_;
v___y_2555_ = v___y_2577_;
v___y_2556_ = v___y_2578_;
v___y_2557_ = v___y_2579_;
v___y_2558_ = v___y_2580_;
v___y_2559_ = v___y_2581_;
v___y_2560_ = v___y_2582_;
v___y_2561_ = v___y_2583_;
v___y_2562_ = v___y_2584_;
v___y_2563_ = v___x_2596_;
goto v___jp_2546_;
}
}
}
}
v___jp_2599_:
{
lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; uint8_t v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
v___x_2603_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__0));
v___x_2604_ = l_Lean_Name_str___override(v___y_2602_, v___x_2603_);
v___x_2605_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2606_ = l_Lean_Name_str___override(v___x_2604_, v___x_2605_);
v___x_2607_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2608_ = l_Lean_Name_str___override(v___x_2606_, v___x_2607_);
v___x_2609_ = l_Lean_Name_str___override(v___x_2608_, v___x_2605_);
v___x_2610_ = lean_unsigned_to_nat(0u);
v___x_2611_ = l_Lean_Name_num___override(v___x_2609_, v___x_2610_);
v___x_2612_ = l_Lean_Name_str___override(v___x_2611_, v___x_2605_);
v___x_2613_ = l_Lean_Name_str___override(v___x_2612_, v___x_2607_);
v___x_2614_ = l_Lean_Name_str___override(v___x_2613_, v___x_2605_);
v___x_2615_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2616_ = l_Lean_Name_str___override(v___x_2614_, v___x_2615_);
v___x_2617_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__4));
v___x_2618_ = l_Lean_Name_str___override(v___x_2616_, v___x_2617_);
v___x_2619_ = l_Lean_Name_toString(v___x_2618_, v___y_2601_);
v___x_2620_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2621_ = lean_box(0);
v___x_2622_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_2623_ = 0;
v___x_2624_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2624_, 0, v___x_2619_);
lean_ctor_set(v___x_2624_, 1, v___x_2620_);
lean_ctor_set(v___x_2624_, 2, v___x_2621_);
lean_ctor_set(v___x_2624_, 3, v___x_2622_);
lean_ctor_set_uint8(v___x_2624_, sizeof(void*)*4, v___x_2623_);
v___x_2625_ = lean_box(0);
v___x_2626_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3);
v___x_2627_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4));
lean_inc_ref_n(v___x_2624_, 3);
v___x_2628_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2628_, 0, v___x_2624_);
lean_ctor_set(v___x_2628_, 1, v_cmdState_2493_);
lean_ctor_set(v___x_2628_, 2, v___x_2627_);
v___x_2629_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_2621_, v___x_2628_);
v___x_2630_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_2621_, v___x_2624_);
v___x_2631_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5);
v___x_2632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2624_);
lean_ctor_set(v___x_2632_, 1, v___x_2626_);
lean_ctor_set(v___x_2632_, 2, v___x_2629_);
lean_ctor_set(v___x_2632_, 3, v___x_2630_);
lean_ctor_set(v___x_2632_, 4, v___x_2631_);
v___x_2633_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2633_, 0, v___x_2624_);
lean_ctor_set(v___x_2633_, 1, v___x_2625_);
lean_ctor_set(v___x_2633_, 2, v___y_2600_);
lean_ctor_set(v___x_2633_, 3, v___x_2632_);
lean_ctor_set(v___x_2633_, 4, v___x_2621_);
v___x_2634_ = lean_io_promise_resolve(v___x_2633_, v_prom_2494_);
lean_dec(v_prom_2494_);
v___x_2635_ = lean_box(0);
return v___x_2635_;
}
v___jp_2636_:
{
uint8_t v___x_2647_; uint8_t v___x_2648_; 
v___x_2647_ = l_IO_CancelToken_isSet(v_parseCancelTk_2496_);
v___x_2648_ = 1;
if (v___x_2647_ == 0)
{
lean_dec(v___y_2646_);
if (v_sync_2495_ == 0)
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; uint8_t v___x_2654_; 
v___x_2649_ = lean_io_promise_new();
v___x_2650_ = lean_io_promise_new();
v___x_2651_ = lean_io_promise_new();
v___x_2652_ = lean_io_promise_new();
v___x_2653_ = l_Lean_internal_cmdlineSnapshots;
v___x_2654_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v___y_2643_, v___x_2653_);
lean_dec_ref(v___y_2643_);
if (v___x_2654_ == 0)
{
lean_inc(v___y_2644_);
v___y_2572_ = v___x_2647_;
v___y_2573_ = v___x_2653_;
v___y_2574_ = v___x_2652_;
v___y_2575_ = v___y_2637_;
v___y_2576_ = v___y_2638_;
v___y_2577_ = v___y_2639_;
v___y_2578_ = v___y_2640_;
v___y_2579_ = v___y_2641_;
v___y_2580_ = v___x_2648_;
v___y_2581_ = v___x_2649_;
v___y_2582_ = v___x_2650_;
v___y_2583_ = v___x_2651_;
v___y_2584_ = v___y_2642_;
v___y_2585_ = v___y_2644_;
v_fst_2586_ = v___y_2644_;
v_snd_2587_ = v___y_2645_;
goto v___jp_2571_;
}
else
{
uint8_t v___x_2655_; 
lean_inc(v___y_2644_);
v___x_2655_ = l_Lean_Parser_isTerminalCommand(v___y_2644_);
if (v___x_2655_ == 0)
{
lean_object* v___x_2656_; lean_object* v___x_2657_; 
lean_dec_ref(v___y_2645_);
v___x_2656_ = lean_box(0);
v___x_2657_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v___y_2572_ = v___x_2647_;
v___y_2573_ = v___x_2653_;
v___y_2574_ = v___x_2652_;
v___y_2575_ = v___y_2637_;
v___y_2576_ = v___y_2638_;
v___y_2577_ = v___y_2639_;
v___y_2578_ = v___y_2640_;
v___y_2579_ = v___y_2641_;
v___y_2580_ = v___x_2648_;
v___y_2581_ = v___x_2649_;
v___y_2582_ = v___x_2650_;
v___y_2583_ = v___x_2651_;
v___y_2584_ = v___y_2642_;
v___y_2585_ = v___y_2644_;
v_fst_2586_ = v___x_2656_;
v_snd_2587_ = v___x_2657_;
goto v___jp_2571_;
}
else
{
lean_inc(v___y_2644_);
v___y_2572_ = v___x_2647_;
v___y_2573_ = v___x_2653_;
v___y_2574_ = v___x_2652_;
v___y_2575_ = v___y_2637_;
v___y_2576_ = v___y_2638_;
v___y_2577_ = v___y_2639_;
v___y_2578_ = v___y_2640_;
v___y_2579_ = v___y_2641_;
v___y_2580_ = v___x_2648_;
v___y_2581_ = v___x_2649_;
v___y_2582_ = v___x_2650_;
v___y_2583_ = v___x_2651_;
v___y_2584_ = v___y_2642_;
v___y_2585_ = v___y_2644_;
v_fst_2586_ = v___y_2644_;
v_snd_2587_ = v___y_2645_;
goto v___jp_2571_;
}
}
}
else
{
lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___f_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; 
lean_dec_ref(v___y_2645_);
lean_dec(v___y_2644_);
lean_dec_ref(v___y_2643_);
v___x_2658_ = lean_box(v___x_2647_);
v___x_2659_ = lean_box(v___x_2648_);
lean_inc_ref(v_a_2498_);
v___f_2660_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__8___boxed), 20, 19);
lean_closure_set(v___f_2660_, 0, v___y_2639_);
lean_closure_set(v___f_2660_, 1, v_revCmds_2497_);
lean_closure_set(v___f_2660_, 2, v___y_2641_);
lean_closure_set(v___f_2660_, 3, v___x_2658_);
lean_closure_set(v___f_2660_, 4, v_a_2498_);
lean_closure_set(v___f_2660_, 5, v___y_2640_);
lean_closure_set(v___f_2660_, 6, v___y_2642_);
lean_closure_set(v___f_2660_, 7, v___x_2659_);
lean_closure_set(v___f_2660_, 8, v___x_2544_);
lean_closure_set(v___f_2660_, 9, v___f_2543_);
lean_closure_set(v___f_2660_, 10, v___f_2542_);
lean_closure_set(v___f_2660_, 11, v___f_2541_);
lean_closure_set(v___f_2660_, 12, v___y_2638_);
lean_closure_set(v___f_2660_, 13, v_cmdState_2493_);
lean_closure_set(v___f_2660_, 14, v___x_2545_);
lean_closure_set(v___f_2660_, 15, v___y_2637_);
lean_closure_set(v___f_2660_, 16, v_prom_2494_);
lean_closure_set(v___f_2660_, 17, v_old_x3f_2491_);
lean_closure_set(v___f_2660_, 18, v_parseCancelTk_2496_);
v___x_2661_ = lean_unsigned_to_nat(0u);
v___x_2662_ = lean_io_as_task(v___f_2660_, v___x_2661_);
lean_dec_ref(v___x_2662_);
goto v___jp_2537_;
}
}
else
{
lean_dec(v___y_2644_);
lean_dec_ref(v___y_2643_);
lean_dec(v___y_2642_);
lean_dec_ref(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v___y_2639_);
lean_dec(v___y_2638_);
lean_dec_ref(v___y_2637_);
lean_dec(v_revCmds_2497_);
lean_dec_ref(v_parseCancelTk_2496_);
if (lean_obj_tag(v_old_x3f_2491_) == 1)
{
lean_object* v_val_2663_; lean_object* v___x_2664_; lean_object* v_children_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; uint8_t v___x_2668_; 
v_val_2663_ = lean_ctor_get(v_old_x3f_2491_, 0);
lean_inc(v_val_2663_);
lean_dec_ref_known(v_old_x3f_2491_, 1);
v___x_2664_ = l_Lean_Language_toSnapshotTree___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__5(v_val_2663_);
v_children_2665_ = lean_ctor_get(v___x_2664_, 1);
lean_inc_ref(v_children_2665_);
lean_dec_ref(v___x_2664_);
v___x_2666_ = lean_unsigned_to_nat(0u);
v___x_2667_ = lean_array_get_size(v_children_2665_);
v___x_2668_ = lean_nat_dec_lt(v___x_2666_, v___x_2667_);
if (v___x_2668_ == 0)
{
lean_dec_ref(v_children_2665_);
v___y_2600_ = v___y_2645_;
v___y_2601_ = v___x_2648_;
v___y_2602_ = v___y_2646_;
goto v___jp_2599_;
}
else
{
lean_object* v___x_2669_; size_t v___x_2670_; size_t v___x_2671_; lean_object* v___x_2672_; 
v___x_2669_ = lean_box(0);
v___x_2670_ = ((size_t)0ULL);
v___x_2671_ = lean_usize_of_nat(v___x_2667_);
v___x_2672_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_children_2665_, v___x_2670_, v___x_2671_, v___x_2669_);
lean_dec_ref(v_children_2665_);
v___y_2600_ = v___y_2645_;
v___y_2601_ = v___x_2648_;
v___y_2602_ = v___y_2646_;
goto v___jp_2599_;
}
}
else
{
lean_dec(v_old_x3f_2491_);
v___y_2600_ = v___y_2645_;
v___y_2601_ = v___x_2648_;
v___y_2602_ = v___y_2646_;
goto v___jp_2599_;
}
}
}
v___jp_2674_:
{
lean_object* v_env_2675_; lean_object* v_scopes_2676_; lean_object* v___x_2677_; lean_object* v_opts_2678_; lean_object* v_currNamespace_2679_; lean_object* v_openDecls_2680_; lean_object* v___x_2681_; lean_object* v___f_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v_snd_2686_; 
v_env_2675_ = lean_ctor_get(v_cmdState_2493_, 0);
v_scopes_2676_ = lean_ctor_get(v_cmdState_2493_, 2);
v___x_2677_ = l_List_head_x21___redArg(v___x_2544_, v_scopes_2676_);
v_opts_2678_ = lean_ctor_get(v___x_2677_, 1);
lean_inc_ref_n(v_opts_2678_, 2);
v_currNamespace_2679_ = lean_ctor_get(v___x_2677_, 2);
lean_inc(v_currNamespace_2679_);
v_openDecls_2680_ = lean_ctor_get(v___x_2677_, 3);
lean_inc(v_openDecls_2680_);
lean_dec(v___x_2677_);
lean_inc_ref(v_env_2675_);
v___x_2681_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2681_, 0, v_env_2675_);
lean_ctor_set(v___x_2681_, 1, v_opts_2678_);
lean_ctor_set(v___x_2681_, 2, v_currNamespace_2679_);
lean_ctor_set(v___x_2681_, 3, v_openDecls_2680_);
lean_inc_ref(v_parserState_2492_);
lean_inc_ref(v_a_2498_);
v___f_2682_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2682_, 0, v_a_2498_);
lean_closure_set(v___f_2682_, 1, v___x_2681_);
lean_closure_set(v___f_2682_, 2, v_parserState_2492_);
v___x_2683_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__7));
v___x_2684_ = lean_box(0);
v___x_2685_ = lean_profileit(v___x_2683_, v_opts_2678_, v___f_2682_, v___x_2684_);
v_snd_2686_ = lean_ctor_get(v___x_2685_, 1);
lean_inc(v_snd_2686_);
if (lean_obj_tag(v_old_x3f_2491_) == 1)
{
lean_object* v_val_2687_; lean_object* v_fst_2688_; lean_object* v_fst_2689_; lean_object* v_snd_2690_; lean_object* v_pos_2691_; lean_object* v_toSnapshot_2692_; lean_object* v_stx_2693_; lean_object* v_parserState_2694_; lean_object* v_elabSnap_2695_; lean_object* v_nextCmdSnap_x3f_2696_; uint8_t v___x_2697_; 
v_val_2687_ = lean_ctor_get(v_old_x3f_2491_, 0);
v_fst_2688_ = lean_ctor_get(v___x_2685_, 0);
lean_inc_n(v_fst_2688_, 2);
lean_dec(v___x_2685_);
v_fst_2689_ = lean_ctor_get(v_snd_2686_, 0);
lean_inc(v_fst_2689_);
v_snd_2690_ = lean_ctor_get(v_snd_2686_, 1);
lean_inc(v_snd_2690_);
lean_dec(v_snd_2686_);
v_pos_2691_ = lean_ctor_get(v_parserState_2492_, 0);
lean_inc(v_pos_2691_);
lean_dec_ref(v_parserState_2492_);
v_toSnapshot_2692_ = lean_ctor_get(v_val_2687_, 0);
v_stx_2693_ = lean_ctor_get(v_val_2687_, 1);
v_parserState_2694_ = lean_ctor_get(v_val_2687_, 2);
v_elabSnap_2695_ = lean_ctor_get(v_val_2687_, 3);
v_nextCmdSnap_x3f_2696_ = lean_ctor_get(v_val_2687_, 4);
lean_inc(v_stx_2693_);
v___x_2697_ = l_Lean_Syntax_eqWithInfo(v_fst_2688_, v_stx_2693_);
if (v___x_2697_ == 0)
{
if (lean_obj_tag(v_nextCmdSnap_x3f_2696_) == 0)
{
lean_inc(v_fst_2689_);
lean_inc(v_fst_2688_);
lean_inc_ref(v_opts_2678_);
v___y_2637_ = v_opts_2678_;
v___y_2638_ = v_pos_2691_;
v___y_2639_ = v_fst_2688_;
v___y_2640_ = v_snd_2690_;
v___y_2641_ = v_fst_2689_;
v___y_2642_ = v___x_2684_;
v___y_2643_ = v_opts_2678_;
v___y_2644_ = v_fst_2688_;
v___y_2645_ = v_fst_2689_;
v___y_2646_ = v___x_2684_;
goto v___jp_2636_;
}
else
{
lean_object* v_val_2698_; lean_object* v___x_2699_; 
v_val_2698_ = lean_ctor_get(v_nextCmdSnap_x3f_2696_, 0);
lean_inc(v_val_2698_);
v___x_2699_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___x_2673_, v_val_2698_);
lean_inc(v_fst_2689_);
lean_inc(v_fst_2688_);
lean_inc_ref(v_opts_2678_);
v___y_2637_ = v_opts_2678_;
v___y_2638_ = v_pos_2691_;
v___y_2639_ = v_fst_2688_;
v___y_2640_ = v_snd_2690_;
v___y_2641_ = v_fst_2689_;
v___y_2642_ = v___x_2684_;
v___y_2643_ = v_opts_2678_;
v___y_2644_ = v_fst_2688_;
v___y_2645_ = v_fst_2689_;
v___y_2646_ = v___x_2684_;
goto v___jp_2636_;
}
}
else
{
lean_inc(v_val_2687_);
lean_dec(v_pos_2691_);
lean_dec(v_snd_2690_);
lean_dec(v_fst_2688_);
lean_dec_ref_known(v_old_x3f_2491_, 1);
lean_dec_ref(v_opts_2678_);
lean_dec_ref(v_parseCancelTk_2496_);
lean_dec_ref(v_cmdState_2493_);
if (lean_obj_tag(v_nextCmdSnap_x3f_2696_) == 1)
{
lean_object* v_val_2700_; 
lean_inc_ref(v_nextCmdSnap_x3f_2696_);
lean_inc_ref(v_elabSnap_2695_);
lean_inc_ref(v_parserState_2694_);
lean_inc(v_stx_2693_);
lean_inc_ref(v_toSnapshot_2692_);
lean_dec(v_val_2687_);
v_val_2700_ = lean_ctor_get(v_nextCmdSnap_x3f_2696_, 0);
lean_inc(v_val_2700_);
lean_dec_ref_known(v_nextCmdSnap_x3f_2696_, 1);
v_toSnapshot_2501_ = v_toSnapshot_2692_;
v_stx_2502_ = v_stx_2693_;
v_parserState_2503_ = v_parserState_2694_;
v_elabSnap_2504_ = v_elabSnap_2695_;
v_val_2505_ = v_val_2700_;
v_newParserState_2506_ = v_fst_2689_;
goto v___jp_2500_;
}
else
{
lean_object* v___x_2701_; 
lean_dec(v_fst_2689_);
lean_dec(v_revCmds_2497_);
v___x_2701_ = lean_io_promise_resolve(v_val_2687_, v_prom_2494_);
lean_dec(v_prom_2494_);
return v___x_2701_;
}
}
}
else
{
lean_object* v_fst_2702_; lean_object* v_fst_2703_; lean_object* v_snd_2704_; lean_object* v_pos_2705_; 
v_fst_2702_ = lean_ctor_get(v___x_2685_, 0);
lean_inc_n(v_fst_2702_, 2);
lean_dec(v___x_2685_);
v_fst_2703_ = lean_ctor_get(v_snd_2686_, 0);
lean_inc_n(v_fst_2703_, 2);
v_snd_2704_ = lean_ctor_get(v_snd_2686_, 1);
lean_inc(v_snd_2704_);
lean_dec(v_snd_2686_);
v_pos_2705_ = lean_ctor_get(v_parserState_2492_, 0);
lean_inc(v_pos_2705_);
lean_dec_ref(v_parserState_2492_);
lean_inc_ref(v_opts_2678_);
v___y_2637_ = v_opts_2678_;
v___y_2638_ = v_pos_2705_;
v___y_2639_ = v_fst_2702_;
v___y_2640_ = v_snd_2704_;
v___y_2641_ = v_fst_2703_;
v___y_2642_ = v___x_2684_;
v___y_2643_ = v_opts_2678_;
v___y_2644_ = v_fst_2702_;
v___y_2645_ = v_fst_2703_;
v___y_2646_ = v___x_2684_;
goto v___jp_2636_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__0(lean_object* v_oldResult_2722_, lean_object* v_stx_2723_, lean_object* v_revCmds_2724_, lean_object* v_newParserState_2725_, lean_object* v_val_2726_, uint8_t v_sync_2727_, lean_object* v_val_2728_, lean_object* v_a_2729_, lean_object* v_oldNext_2730_){
_start:
{
lean_object* v_cmdState_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; 
v_cmdState_2732_ = lean_ctor_get(v_oldResult_2722_, 1);
lean_inc_ref(v_cmdState_2732_);
lean_dec_ref(v_oldResult_2722_);
v___x_2733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2733_, 0, v_oldNext_2730_);
v___x_2734_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2734_, 0, v_stx_2723_);
lean_ctor_set(v___x_2734_, 1, v_revCmds_2724_);
v___x_2735_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2733_, v_newParserState_2725_, v_cmdState_2732_, v_val_2726_, v_sync_2727_, v_val_2728_, v___x_2734_, v_a_2729_);
return v___x_2735_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___boxed(lean_object** _args){
lean_object* v___x_2736_ = _args[0];
lean_object* v_val_2737_ = _args[1];
lean_object* v_fst_2738_ = _args[2];
lean_object* v_revCmds_2739_ = _args[3];
lean_object* v_fst_2740_ = _args[4];
lean_object* v_val_2741_ = _args[5];
lean_object* v_a_2742_ = _args[6];
lean_object* v_snd_2743_ = _args[7];
lean_object* v___x_2744_ = _args[8];
lean_object* v___x_2745_ = _args[9];
lean_object* v_fst_2746_ = _args[10];
lean_object* v_val_2747_ = _args[11];
lean_object* v_val_2748_ = _args[12];
lean_object* v___x_2749_ = _args[13];
lean_object* v___f_2750_ = _args[14];
lean_object* v___f_2751_ = _args[15];
lean_object* v___f_2752_ = _args[16];
lean_object* v_pos_2753_ = _args[17];
lean_object* v_cmdState_2754_ = _args[18];
lean_object* v_val_2755_ = _args[19];
lean_object* v___x_2756_ = _args[20];
lean_object* v_opts_2757_ = _args[21];
lean_object* v___x_2758_ = _args[22];
lean_object* v_snd_2759_ = _args[23];
lean_object* v_prom_2760_ = _args[24];
lean_object* v_old_x3f_2761_ = _args[25];
lean_object* v_parseCancelTk_2762_ = _args[26];
lean_object* v_next_x3f_2763_ = _args[27];
lean_object* v___y_2764_ = _args[28];
_start:
{
uint8_t v_val_37725__boxed_2765_; uint8_t v___x_37728__boxed_2766_; lean_object* v_res_2767_; 
v_val_37725__boxed_2765_ = lean_unbox(v_val_2741_);
v___x_37728__boxed_2766_ = lean_unbox(v___x_2745_);
v_res_2767_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5(v___x_2736_, v_val_2737_, v_fst_2738_, v_revCmds_2739_, v_fst_2740_, v_val_37725__boxed_2765_, v_a_2742_, v_snd_2743_, v___x_2744_, v___x_37728__boxed_2766_, v_fst_2746_, v_val_2747_, v_val_2748_, v___x_2749_, v___f_2750_, v___f_2751_, v___f_2752_, v_pos_2753_, v_cmdState_2754_, v_val_2755_, v___x_2756_, v_opts_2757_, v___x_2758_, v_snd_2759_, v_prom_2760_, v_old_x3f_2761_, v_parseCancelTk_2762_, v_next_x3f_2763_);
lean_dec(v_prom_2760_);
lean_dec_ref(v___x_2758_);
lean_dec_ref(v_opts_2757_);
lean_dec(v_val_2748_);
lean_dec_ref(v_a_2742_);
lean_dec(v_val_2737_);
return v_res_2767_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___boxed(lean_object* v_old_x3f_2768_, lean_object* v_parserState_2769_, lean_object* v_cmdState_2770_, lean_object* v_prom_2771_, lean_object* v_sync_2772_, lean_object* v_parseCancelTk_2773_, lean_object* v_revCmds_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_){
_start:
{
uint8_t v_sync_boxed_2777_; lean_object* v_res_2778_; 
v_sync_boxed_2777_ = lean_unbox(v_sync_2772_);
v_res_2778_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v_old_x3f_2768_, v_parserState_2769_, v_cmdState_2770_, v_prom_2771_, v_sync_boxed_2777_, v_parseCancelTk_2773_, v_revCmds_2774_, v_a_2775_);
lean_dec_ref(v_a_2775_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6(lean_object* v_as_2779_, size_t v_i_2780_, size_t v_stop_2781_, lean_object* v_b_2782_, lean_object* v___y_2783_){
_start:
{
lean_object* v___x_2785_; 
v___x_2785_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___redArg(v_as_2779_, v_i_2780_, v_stop_2781_, v_b_2782_);
return v___x_2785_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6___boxed(lean_object* v_as_2786_, lean_object* v_i_2787_, lean_object* v_stop_2788_, lean_object* v_b_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
size_t v_i_boxed_2792_; size_t v_stop_boxed_2793_; lean_object* v_res_2794_; 
v_i_boxed_2792_ = lean_unbox_usize(v_i_2787_);
lean_dec(v_i_2787_);
v_stop_boxed_2793_ = lean_unbox_usize(v_stop_2788_);
lean_dec(v_stop_2788_);
v_res_2794_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd_spec__6(v_as_2786_, v_i_boxed_2792_, v_stop_boxed_2793_, v_b_2789_, v___y_2790_);
lean_dec_ref(v___y_2790_);
lean_dec_ref(v_as_2786_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(lean_object* v_opts_2795_, lean_object* v_opt_2796_){
_start:
{
lean_object* v_name_2797_; lean_object* v_map_2798_; lean_object* v___x_2799_; 
v_name_2797_ = lean_ctor_get(v_opt_2796_, 0);
v_map_2798_ = lean_ctor_get(v_opts_2795_, 0);
v___x_2799_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2798_, v_name_2797_);
if (lean_obj_tag(v___x_2799_) == 0)
{
lean_object* v___x_2800_; 
v___x_2800_ = lean_box(0);
return v___x_2800_;
}
else
{
lean_object* v_val_2801_; lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2810_; 
v_val_2801_ = lean_ctor_get(v___x_2799_, 0);
v_isSharedCheck_2810_ = !lean_is_exclusive(v___x_2799_);
if (v_isSharedCheck_2810_ == 0)
{
v___x_2803_ = v___x_2799_;
v_isShared_2804_ = v_isSharedCheck_2810_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_val_2801_);
lean_dec(v___x_2799_);
v___x_2803_ = lean_box(0);
v_isShared_2804_ = v_isSharedCheck_2810_;
goto v_resetjp_2802_;
}
v_resetjp_2802_:
{
if (lean_obj_tag(v_val_2801_) == 0)
{
lean_object* v_v_2805_; lean_object* v___x_2807_; 
v_v_2805_ = lean_ctor_get(v_val_2801_, 0);
lean_inc_ref(v_v_2805_);
lean_dec_ref_known(v_val_2801_, 1);
if (v_isShared_2804_ == 0)
{
lean_ctor_set(v___x_2803_, 0, v_v_2805_);
v___x_2807_ = v___x_2803_;
goto v_reusejp_2806_;
}
else
{
lean_object* v_reuseFailAlloc_2808_; 
v_reuseFailAlloc_2808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2808_, 0, v_v_2805_);
v___x_2807_ = v_reuseFailAlloc_2808_;
goto v_reusejp_2806_;
}
v_reusejp_2806_:
{
return v___x_2807_;
}
}
else
{
lean_object* v___x_2809_; 
lean_del_object(v___x_2803_);
lean_dec(v_val_2801_);
v___x_2809_ = lean_box(0);
return v___x_2809_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0___boxed(lean_object* v_opts_2811_, lean_object* v_opt_2812_){
_start:
{
lean_object* v_res_2813_; 
v_res_2813_ = l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(v_opts_2811_, v_opt_2812_);
lean_dec_ref(v_opt_2812_);
lean_dec_ref(v_opts_2811_);
return v_res_2813_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__0(lean_object* v___x_2814_, lean_object* v_x_2815_){
_start:
{
lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2816_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2814_);
v___x_2817_ = lean_box(0);
v___x_2818_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2818_, 0, v_x_2815_);
lean_ctor_set(v___x_2818_, 1, v___x_2816_);
lean_ctor_set(v___x_2818_, 2, v___x_2817_);
return v___x_2818_;
}
}
static double _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0(void){
_start:
{
lean_object* v___x_2819_; double v___x_2820_; 
v___x_2819_ = lean_unsigned_to_nat(1000000000u);
v___x_2820_ = lean_float_of_nat(v___x_2819_);
return v___x_2820_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__6(void){
_start:
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
v___x_2828_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__5));
v___x_2829_ = l_Lean_MessageData_ofFormat(v___x_2828_);
return v___x_2829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(lean_object* v_setupImports_2830_, lean_object* v_stx_2831_, lean_object* v_origStx_2832_, lean_object* v_toProcessingContext_2833_, lean_object* v_fileMap_2834_, lean_object* v_parserState_2835_, lean_object* v_a_2836_, lean_object* v___x_2837_, lean_object* v___x_2838_, lean_object* v___x_2839_, lean_object* v___x_2840_, lean_object* v___y_2841_){
_start:
{
lean_object* v_toProcessingContext_2843_; lean_object* v___x_2844_; 
v_toProcessingContext_2843_ = lean_ctor_get(v___y_2841_, 0);
lean_inc_ref(v_toProcessingContext_2843_);
lean_inc(v_stx_2831_);
v___x_2844_ = lean_apply_3(v_setupImports_2830_, v_stx_2831_, v_toProcessingContext_2843_, lean_box(0));
if (lean_obj_tag(v___x_2844_) == 0)
{
lean_object* v_a_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_3041_; 
v_a_2845_ = lean_ctor_get(v___x_2844_, 0);
v_isSharedCheck_3041_ = !lean_is_exclusive(v___x_2844_);
if (v_isSharedCheck_3041_ == 0)
{
v___x_2847_ = v___x_2844_;
v_isShared_2848_ = v_isSharedCheck_3041_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_a_2845_);
lean_dec(v___x_2844_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_3041_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
if (lean_obj_tag(v_a_2845_) == 0)
{
lean_object* v_a_2849_; lean_object* v___x_2851_; 
lean_dec_ref(v___x_2840_);
lean_dec(v___x_2838_);
lean_dec(v___x_2837_);
lean_dec_ref(v_parserState_2835_);
lean_dec_ref(v_fileMap_2834_);
lean_dec_ref(v_toProcessingContext_2833_);
lean_dec(v_origStx_2832_);
lean_dec(v_stx_2831_);
v_a_2849_ = lean_ctor_get(v_a_2845_, 0);
lean_inc(v_a_2849_);
lean_dec_ref_known(v_a_2845_, 1);
if (v_isShared_2848_ == 0)
{
lean_ctor_set(v___x_2847_, 0, v_a_2849_);
v___x_2851_ = v___x_2847_;
goto v_reusejp_2850_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v_a_2849_);
v___x_2851_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2850_;
}
v_reusejp_2850_:
{
return v___x_2851_;
}
}
else
{
lean_object* v_a_2853_; lean_object* v___x_2855_; uint8_t v_isShared_2856_; uint8_t v_isSharedCheck_3040_; 
v_a_2853_ = lean_ctor_get(v_a_2845_, 0);
v_isSharedCheck_3040_ = !lean_is_exclusive(v_a_2845_);
if (v_isSharedCheck_3040_ == 0)
{
v___x_2855_ = v_a_2845_;
v_isShared_2856_ = v_isSharedCheck_3040_;
goto v_resetjp_2854_;
}
else
{
lean_inc(v_a_2853_);
lean_dec(v_a_2845_);
v___x_2855_ = lean_box(0);
v_isShared_2856_ = v_isSharedCheck_3040_;
goto v_resetjp_2854_;
}
v_resetjp_2854_:
{
lean_object* v___x_2857_; lean_object* v_mainModuleName_2858_; lean_object* v_package_x3f_2859_; uint8_t v_isModule_2860_; lean_object* v_imports_2861_; lean_object* v_opts_2862_; uint32_t v_trustLevel_2863_; lean_object* v_importArts_2864_; lean_object* v_plugins_2865_; double v___x_2866_; double v___x_2867_; double v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; uint8_t v___x_2871_; lean_object* v___x_2873_; 
v___x_2857_ = lean_io_mono_nanos_now();
v_mainModuleName_2858_ = lean_ctor_get(v_a_2853_, 0);
lean_inc(v_mainModuleName_2858_);
v_package_x3f_2859_ = lean_ctor_get(v_a_2853_, 1);
lean_inc(v_package_x3f_2859_);
v_isModule_2860_ = lean_ctor_get_uint8(v_a_2853_, sizeof(void*)*6 + 4);
v_imports_2861_ = lean_ctor_get(v_a_2853_, 2);
lean_inc_ref(v_imports_2861_);
v_opts_2862_ = lean_ctor_get(v_a_2853_, 3);
lean_inc_ref(v_opts_2862_);
v_trustLevel_2863_ = lean_ctor_get_uint32(v_a_2853_, sizeof(void*)*6);
v_importArts_2864_ = lean_ctor_get(v_a_2853_, 4);
lean_inc(v_importArts_2864_);
v_plugins_2865_ = lean_ctor_get(v_a_2853_, 5);
lean_inc_ref(v_plugins_2865_);
lean_dec(v_a_2853_);
v___x_2866_ = lean_float_of_nat(v___x_2857_);
lean_dec(v___x_2857_);
v___x_2867_ = lean_float_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__0);
v___x_2868_ = lean_float_div(v___x_2866_, v___x_2867_);
v___x_2869_ = l_Lean_Elab_HeaderSyntax_startPos(v_stx_2831_);
v___x_2870_ = l_Lean_MessageLog_empty;
v___x_2871_ = 1;
lean_inc(v_stx_2831_);
if (v_isShared_2856_ == 0)
{
lean_ctor_set(v___x_2855_, 0, v_stx_2831_);
v___x_2873_ = v___x_2855_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_3039_; 
v_reuseFailAlloc_3039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3039_, 0, v_stx_2831_);
v___x_2873_ = v_reuseFailAlloc_3039_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2874_, 0, v_origStx_2832_);
lean_inc_ref(v___x_2873_);
lean_inc_ref(v_opts_2862_);
v___x_2875_ = l_Lean_Elab_processHeaderCore(v___x_2869_, v_imports_2861_, v_isModule_2860_, v_opts_2862_, v___x_2870_, v_toProcessingContext_2833_, v_trustLevel_2863_, v_plugins_2865_, v___x_2871_, v_mainModuleName_2858_, v_package_x3f_2859_, v_importArts_2864_, v___x_2873_, v___x_2874_);
if (lean_obj_tag(v___x_2875_) == 0)
{
lean_object* v_a_2876_; lean_object* v___x_2878_; uint8_t v_isShared_2879_; uint8_t v_isSharedCheck_3030_; 
v_a_2876_ = lean_ctor_get(v___x_2875_, 0);
v_isSharedCheck_3030_ = !lean_is_exclusive(v___x_2875_);
if (v_isSharedCheck_3030_ == 0)
{
v___x_2878_ = v___x_2875_;
v_isShared_2879_ = v_isSharedCheck_3030_;
goto v_resetjp_2877_;
}
else
{
lean_inc(v_a_2876_);
lean_dec(v___x_2875_);
v___x_2878_ = lean_box(0);
v_isShared_2879_ = v_isSharedCheck_3030_;
goto v_resetjp_2877_;
}
v_resetjp_2877_:
{
lean_object* v_fst_2880_; lean_object* v_snd_2881_; lean_object* v___x_2883_; uint8_t v_isShared_2884_; uint8_t v_isSharedCheck_3029_; 
v_fst_2880_ = lean_ctor_get(v_a_2876_, 0);
v_snd_2881_ = lean_ctor_get(v_a_2876_, 1);
v_isSharedCheck_3029_ = !lean_is_exclusive(v_a_2876_);
if (v_isSharedCheck_3029_ == 0)
{
v___x_2883_ = v_a_2876_;
v_isShared_2884_ = v_isSharedCheck_3029_;
goto v_resetjp_2882_;
}
else
{
lean_inc(v_snd_2881_);
lean_inc(v_fst_2880_);
lean_dec(v_a_2876_);
v___x_2883_ = lean_box(0);
v_isShared_2884_ = v_isSharedCheck_3029_;
goto v_resetjp_2882_;
}
v_resetjp_2882_:
{
lean_object* v___x_2885_; double v___x_2886_; double v___x_2887_; lean_object* v___x_2888_; uint8_t v___x_2889_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2893_; lean_object* v___y_2894_; lean_object* v___y_2895_; lean_object* v___y_2896_; lean_object* v_traceState_2905_; 
v___x_2885_ = lean_io_mono_nanos_now();
v___x_2886_ = lean_float_of_nat(v___x_2885_);
lean_dec(v___x_2885_);
v___x_2887_ = lean_float_div(v___x_2886_, v___x_2867_);
lean_inc(v_snd_2881_);
v___x_2888_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_2881_);
v___x_2889_ = l_Lean_MessageLog_hasErrors(v_snd_2881_);
if (v___x_2889_ == 0)
{
lean_object* v___x_2998_; lean_object* v___x_2999_; 
lean_del_object(v___x_2847_);
lean_dec_ref(v___x_2840_);
v___x_2998_ = l_Lean_trace_profiler_output;
v___x_2999_ = l_Lean_Option_get_x3f___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader_spec__0(v_opts_2862_, v___x_2998_);
if (lean_obj_tag(v___x_2999_) == 0)
{
lean_object* v___x_3000_; uint8_t v___x_3001_; 
v___x_3000_ = l_Lean_trace_profiler_serve;
v___x_3001_ = l_Lean_Option_get___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__1(v_opts_2862_, v___x_3000_);
if (v___x_3001_ == 0)
{
lean_object* v___x_3002_; 
v___x_3002_ = l_Lean_instInhabitedTraceState_default;
v_traceState_2905_ = v___x_3002_;
goto v___jp_2904_;
}
else
{
goto v___jp_2982_;
}
}
else
{
lean_dec_ref_known(v___x_2999_, 1);
goto v___jp_2982_;
}
}
else
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; uint64_t v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; size_t v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3027_; 
lean_del_object(v___x_2883_);
lean_dec(v_snd_2881_);
lean_dec(v_fst_2880_);
lean_del_object(v___x_2878_);
lean_dec_ref(v___x_2873_);
lean_dec_ref(v_opts_2862_);
lean_dec(v___x_2838_);
lean_dec_ref(v_parserState_2835_);
lean_dec_ref(v_fileMap_2834_);
lean_dec(v_stx_2831_);
v___x_3003_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_3004_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3005_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_2837_, 2);
v___x_3006_ = l_Lean_Name_num___override(v___x_3005_, v___x_2837_);
v___x_3007_ = l_Lean_Name_str___override(v___x_3006_, v___x_3003_);
v___x_3008_ = l_Lean_Name_str___override(v___x_3007_, v___x_3004_);
v___x_3009_ = l_Lean_Name_str___override(v___x_3008_, v___x_3003_);
v___x_3010_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3011_ = l_Lean_Name_str___override(v___x_3009_, v___x_3010_);
v___x_3012_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__1));
v___x_3013_ = l_Lean_Name_str___override(v___x_3011_, v___x_3012_);
v___x_3014_ = l_Lean_Name_toString(v___x_3013_, v___x_2871_);
v___x_3015_ = lean_box(0);
v___x_3016_ = 0ULL;
v___x_3017_ = lean_unsigned_to_nat(32u);
v___x_3018_ = lean_mk_empty_array_with_capacity(v___x_3017_);
v___x_3019_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3020_ = ((size_t)5ULL);
v___x_3021_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3021_, 0, v___x_3019_);
lean_ctor_set(v___x_3021_, 1, v___x_3018_);
lean_ctor_set(v___x_3021_, 2, v___x_2837_);
lean_ctor_set(v___x_3021_, 3, v___x_2837_);
lean_ctor_set_usize(v___x_3021_, 4, v___x_3020_);
v___x_3022_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3022_, 0, v___x_3021_);
lean_ctor_set_uint64(v___x_3022_, sizeof(void*)*1, v___x_3016_);
v___x_3023_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3023_, 0, v___x_3014_);
lean_ctor_set(v___x_3023_, 1, v___x_2888_);
lean_ctor_set(v___x_3023_, 2, v___x_3015_);
lean_ctor_set(v___x_3023_, 3, v___x_3022_);
lean_ctor_set_uint8(v___x_3023_, sizeof(void*)*4, v___x_2889_);
v___x_3024_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_2840_);
v___x_3025_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3025_, 0, v___x_3023_);
lean_ctor_set(v___x_3025_, 1, v___x_3024_);
lean_ctor_set(v___x_3025_, 2, v___x_3015_);
if (v_isShared_2848_ == 0)
{
lean_ctor_set(v___x_2847_, 0, v___x_3025_);
v___x_3027_ = v___x_2847_;
goto v_reusejp_3026_;
}
else
{
lean_object* v_reuseFailAlloc_3028_; 
v_reuseFailAlloc_3028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3028_, 0, v___x_3025_);
v___x_3027_ = v_reuseFailAlloc_3028_;
goto v_reusejp_3026_;
}
v_reusejp_3026_:
{
return v___x_3027_;
}
}
v___jp_2890_:
{
lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2902_; 
v___x_2897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2897_, 0, v___y_2896_);
v___x_2898_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2898_, 0, v___y_2895_);
lean_ctor_set(v___x_2898_, 1, v___x_2888_);
lean_ctor_set(v___x_2898_, 2, v___x_2897_);
lean_ctor_set(v___x_2898_, 3, v___y_2891_);
lean_ctor_set_uint8(v___x_2898_, sizeof(void*)*4, v___x_2889_);
v___x_2899_ = l_Lean_Language_SnapshotTask_finished___redArg(v___y_2894_, v___x_2898_);
v___x_2900_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2900_, 0, v___y_2892_);
lean_ctor_set(v___x_2900_, 1, v___x_2899_);
lean_ctor_set(v___x_2900_, 2, v___y_2893_);
if (v_isShared_2879_ == 0)
{
lean_ctor_set(v___x_2878_, 0, v___x_2900_);
v___x_2902_ = v___x_2878_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v___x_2900_);
v___x_2902_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
return v___x_2902_;
}
}
v___jp_2904_:
{
lean_object* v___x_2906_; 
v___x_2906_ = l_Lean_Language_Lean_reparseOptions(v_opts_2862_);
if (lean_obj_tag(v___x_2906_) == 0)
{
lean_object* v_a_2907_; lean_object* v___x_2908_; lean_object* v_env_2909_; lean_object* v_messages_2910_; lean_object* v_scopes_2911_; lean_object* v_usedQuotCtxts_2912_; lean_object* v_nextMacroScope_2913_; lean_object* v_maxRecDepth_2914_; lean_object* v_ngen_2915_; lean_object* v_auxDeclNGen_2916_; lean_object* v_snapshotTasks_2917_; lean_object* v_prevLinterStates_2918_; lean_object* v_codeQualityEntryTasks_2919_; lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_2971_; 
v_a_2907_ = lean_ctor_get(v___x_2906_, 0);
lean_inc(v_a_2907_);
lean_dec_ref_known(v___x_2906_, 1);
lean_inc(v_fst_2880_);
v___x_2908_ = l_Lean_Elab_Command_mkState(v_fst_2880_, v_snd_2881_, v_a_2907_);
v_env_2909_ = lean_ctor_get(v___x_2908_, 0);
v_messages_2910_ = lean_ctor_get(v___x_2908_, 1);
v_scopes_2911_ = lean_ctor_get(v___x_2908_, 2);
v_usedQuotCtxts_2912_ = lean_ctor_get(v___x_2908_, 3);
v_nextMacroScope_2913_ = lean_ctor_get(v___x_2908_, 4);
v_maxRecDepth_2914_ = lean_ctor_get(v___x_2908_, 5);
v_ngen_2915_ = lean_ctor_get(v___x_2908_, 6);
v_auxDeclNGen_2916_ = lean_ctor_get(v___x_2908_, 7);
v_snapshotTasks_2917_ = lean_ctor_get(v___x_2908_, 10);
v_prevLinterStates_2918_ = lean_ctor_get(v___x_2908_, 11);
v_codeQualityEntryTasks_2919_ = lean_ctor_get(v___x_2908_, 12);
v_isSharedCheck_2971_ = !lean_is_exclusive(v___x_2908_);
if (v_isSharedCheck_2971_ == 0)
{
lean_object* v_unused_2972_; lean_object* v_unused_2973_; 
v_unused_2972_ = lean_ctor_get(v___x_2908_, 9);
lean_dec(v_unused_2972_);
v_unused_2973_ = lean_ctor_get(v___x_2908_, 8);
lean_dec(v_unused_2973_);
v___x_2921_ = v___x_2908_;
v_isShared_2922_ = v_isSharedCheck_2971_;
goto v_resetjp_2920_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2919_);
lean_inc(v_prevLinterStates_2918_);
lean_inc(v_snapshotTasks_2917_);
lean_inc(v_auxDeclNGen_2916_);
lean_inc(v_ngen_2915_);
lean_inc(v_maxRecDepth_2914_);
lean_inc(v_nextMacroScope_2913_);
lean_inc(v_usedQuotCtxts_2912_);
lean_inc(v_scopes_2911_);
lean_inc(v_messages_2910_);
lean_inc(v_env_2909_);
lean_dec(v___x_2908_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_2971_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2931_; 
v___x_2923_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___lam__5___closed__3);
v___x_2924_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(v_fst_2880_, v_fileMap_2834_, v_stx_2831_);
v___x_2925_ = lean_unsigned_to_nat(1u);
v___x_2926_ = lean_mk_empty_array_with_capacity(v___x_2925_);
v___x_2927_ = lean_array_push(v___x_2926_, v___x_2924_);
v___x_2928_ = l_Lean_Array_toPArray_x27___redArg(v___x_2927_);
lean_dec_ref(v___x_2927_);
lean_inc_ref(v___x_2928_);
v___x_2929_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2929_, 0, v___x_2923_);
lean_ctor_set(v___x_2929_, 1, v___x_2923_);
lean_ctor_set(v___x_2929_, 2, v___x_2928_);
lean_ctor_set_uint8(v___x_2929_, sizeof(void*)*3, v___x_2871_);
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 9, v_traceState_2905_);
lean_ctor_set(v___x_2921_, 8, v___x_2929_);
v___x_2931_ = v___x_2921_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2970_; 
v_reuseFailAlloc_2970_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2970_, 0, v_env_2909_);
lean_ctor_set(v_reuseFailAlloc_2970_, 1, v_messages_2910_);
lean_ctor_set(v_reuseFailAlloc_2970_, 2, v_scopes_2911_);
lean_ctor_set(v_reuseFailAlloc_2970_, 3, v_usedQuotCtxts_2912_);
lean_ctor_set(v_reuseFailAlloc_2970_, 4, v_nextMacroScope_2913_);
lean_ctor_set(v_reuseFailAlloc_2970_, 5, v_maxRecDepth_2914_);
lean_ctor_set(v_reuseFailAlloc_2970_, 6, v_ngen_2915_);
lean_ctor_set(v_reuseFailAlloc_2970_, 7, v_auxDeclNGen_2916_);
lean_ctor_set(v_reuseFailAlloc_2970_, 8, v___x_2929_);
lean_ctor_set(v_reuseFailAlloc_2970_, 9, v_traceState_2905_);
lean_ctor_set(v_reuseFailAlloc_2970_, 10, v_snapshotTasks_2917_);
lean_ctor_set(v_reuseFailAlloc_2970_, 11, v_prevLinterStates_2918_);
lean_ctor_set(v_reuseFailAlloc_2970_, 12, v_codeQualityEntryTasks_2919_);
v___x_2931_ = v_reuseFailAlloc_2970_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; size_t v___x_2944_; lean_object* v___x_2945_; lean_object* v_size_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; uint64_t v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2963_; 
v___x_2932_ = lean_io_promise_new();
v___x_2933_ = l_IO_CancelToken_new();
v___x_2934_ = lean_box(0);
v___x_2935_ = lean_box(0);
lean_inc_ref(v___x_2933_);
lean_inc(v___x_2932_);
lean_inc_ref(v___x_2931_);
v___x_2936_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_2934_, v_parserState_2835_, v___x_2931_, v___x_2932_, v___x_2871_, v___x_2933_, v___x_2935_, v_a_2836_);
v___x_2937_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_2938_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_2939_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_2837_, 3);
v___x_2940_ = l_Lean_Name_num___override(v___x_2939_, v___x_2837_);
v___x_2941_ = lean_unsigned_to_nat(32u);
v___x_2942_ = lean_mk_empty_array_with_capacity(v___x_2941_);
v___x_2943_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_2944_ = ((size_t)5ULL);
v___x_2945_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2945_, 0, v___x_2943_);
lean_ctor_set(v___x_2945_, 1, v___x_2942_);
lean_ctor_set(v___x_2945_, 2, v___x_2837_);
lean_ctor_set(v___x_2945_, 3, v___x_2837_);
lean_ctor_set_usize(v___x_2945_, 4, v___x_2944_);
v_size_2946_ = lean_ctor_get(v___x_2928_, 2);
v___x_2947_ = l_Lean_Name_str___override(v___x_2940_, v___x_2937_);
v___x_2948_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_2838_);
v___x_2949_ = l_Lean_Name_str___override(v___x_2947_, v___x_2938_);
v___x_2950_ = l_Lean_Name_str___override(v___x_2949_, v___x_2937_);
v___x_2951_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_2952_ = l_Lean_Name_str___override(v___x_2950_, v___x_2951_);
v___x_2953_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__1));
v___x_2954_ = l_Lean_Name_str___override(v___x_2952_, v___x_2953_);
v___x_2955_ = l_Lean_Name_toString(v___x_2954_, v___x_2871_);
v___x_2956_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_2957_ = 0ULL;
v___x_2958_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2958_, 0, v___x_2945_);
lean_ctor_set_uint64(v___x_2958_, sizeof(void*)*1, v___x_2957_);
v___x_2959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2933_);
v___x_2960_ = l_IO_Promise_result_x21___redArg(v___x_2932_);
lean_dec(v___x_2932_);
v___x_2961_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2961_, 0, v___x_2838_);
lean_ctor_set(v___x_2961_, 1, v___x_2948_);
lean_ctor_set(v___x_2961_, 2, v___x_2959_);
lean_ctor_set(v___x_2961_, 3, v___x_2960_);
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 1, v___x_2961_);
lean_ctor_set(v___x_2883_, 0, v___x_2931_);
v___x_2963_ = v___x_2883_;
goto v_reusejp_2962_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v___x_2931_);
lean_ctor_set(v_reuseFailAlloc_2969_, 1, v___x_2961_);
v___x_2963_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2962_;
}
v_reusejp_2962_:
{
lean_object* v___x_2964_; lean_object* v___x_2965_; uint8_t v___x_2966_; 
v___x_2964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2964_, 0, v___x_2963_);
lean_inc_ref(v___x_2958_);
lean_inc_ref(v___x_2955_);
v___x_2965_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2965_, 0, v___x_2955_);
lean_ctor_set(v___x_2965_, 1, v___x_2956_);
lean_ctor_set(v___x_2965_, 2, v___x_2934_);
lean_ctor_set(v___x_2965_, 3, v___x_2958_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*4, v___x_2889_);
v___x_2966_ = lean_nat_dec_lt(v___x_2837_, v_size_2946_);
if (v___x_2966_ == 0)
{
lean_object* v___x_2967_; 
lean_dec_ref(v___x_2928_);
lean_dec(v___x_2837_);
v___x_2967_ = l_outOfBounds___redArg(v___x_2839_);
v___y_2891_ = v___x_2958_;
v___y_2892_ = v___x_2965_;
v___y_2893_ = v___x_2964_;
v___y_2894_ = v___x_2873_;
v___y_2895_ = v___x_2955_;
v___y_2896_ = v___x_2967_;
goto v___jp_2890_;
}
else
{
lean_object* v___x_2968_; 
v___x_2968_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2839_, v___x_2928_, v___x_2837_);
lean_dec(v___x_2837_);
lean_dec_ref(v___x_2928_);
v___y_2891_ = v___x_2958_;
v___y_2892_ = v___x_2965_;
v___y_2893_ = v___x_2964_;
v___y_2894_ = v___x_2873_;
v___y_2895_ = v___x_2955_;
v___y_2896_ = v___x_2968_;
goto v___jp_2890_;
}
}
}
}
}
else
{
lean_object* v_a_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_2981_; 
lean_dec_ref(v_traceState_2905_);
lean_dec_ref(v___x_2888_);
lean_del_object(v___x_2883_);
lean_dec(v_snd_2881_);
lean_dec(v_fst_2880_);
lean_del_object(v___x_2878_);
lean_dec_ref(v___x_2873_);
lean_dec(v___x_2838_);
lean_dec(v___x_2837_);
lean_dec_ref(v_parserState_2835_);
lean_dec_ref(v_fileMap_2834_);
lean_dec(v_stx_2831_);
v_a_2974_ = lean_ctor_get(v___x_2906_, 0);
v_isSharedCheck_2981_ = !lean_is_exclusive(v___x_2906_);
if (v_isSharedCheck_2981_ == 0)
{
v___x_2976_ = v___x_2906_;
v_isShared_2977_ = v_isSharedCheck_2981_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_a_2974_);
lean_dec(v___x_2906_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_2981_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v___x_2979_; 
if (v_isShared_2977_ == 0)
{
v___x_2979_ = v___x_2976_;
goto v_reusejp_2978_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v_a_2974_);
v___x_2979_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2978_;
}
v_reusejp_2978_:
{
return v___x_2979_;
}
}
}
}
v___jp_2982_:
{
uint64_t v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___x_2983_ = 0ULL;
v___x_2984_ = lean_box(0);
v___x_2985_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__3));
v___x_2986_ = lean_box(0);
v___x_2987_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_logException___at___00Lean_Elab_withLogging___at___00__private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab_spec__2_spec__2_spec__4_spec__10___closed__0));
v___x_2988_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2988_, 0, v___x_2985_);
lean_ctor_set(v___x_2988_, 1, v___x_2986_);
lean_ctor_set(v___x_2988_, 2, v___x_2987_);
lean_ctor_set_float(v___x_2988_, sizeof(void*)*3, v___x_2868_);
lean_ctor_set_float(v___x_2988_, sizeof(void*)*3 + 8, v___x_2887_);
lean_ctor_set_uint8(v___x_2988_, sizeof(void*)*3 + 16, v___x_2871_);
v___x_2989_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__6, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__6_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___closed__6);
v___x_2990_ = lean_mk_empty_array_with_capacity(v___x_2837_);
v___x_2991_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_2991_, 0, v___x_2988_);
lean_ctor_set(v___x_2991_, 1, v___x_2989_);
lean_ctor_set(v___x_2991_, 2, v___x_2990_);
v___x_2992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2992_, 0, v___x_2984_);
lean_ctor_set(v___x_2992_, 1, v___x_2991_);
v___x_2993_ = lean_unsigned_to_nat(1u);
v___x_2994_ = lean_mk_empty_array_with_capacity(v___x_2993_);
v___x_2995_ = lean_array_push(v___x_2994_, v___x_2992_);
v___x_2996_ = l_Lean_Array_toPArray_x27___redArg(v___x_2995_);
lean_dec_ref(v___x_2995_);
v___x_2997_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2997_, 0, v___x_2996_);
lean_ctor_set_uint64(v___x_2997_, sizeof(void*)*1, v___x_2983_);
v_traceState_2905_ = v___x_2997_;
goto v___jp_2904_;
}
}
}
}
else
{
lean_object* v_a_3031_; lean_object* v___x_3033_; uint8_t v_isShared_3034_; uint8_t v_isSharedCheck_3038_; 
lean_dec_ref(v___x_2873_);
lean_dec_ref(v_opts_2862_);
lean_del_object(v___x_2847_);
lean_dec_ref(v___x_2840_);
lean_dec(v___x_2838_);
lean_dec(v___x_2837_);
lean_dec_ref(v_parserState_2835_);
lean_dec_ref(v_fileMap_2834_);
lean_dec(v_stx_2831_);
v_a_3031_ = lean_ctor_get(v___x_2875_, 0);
v_isSharedCheck_3038_ = !lean_is_exclusive(v___x_2875_);
if (v_isSharedCheck_3038_ == 0)
{
v___x_3033_ = v___x_2875_;
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
else
{
lean_inc(v_a_3031_);
lean_dec(v___x_2875_);
v___x_3033_ = lean_box(0);
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
v_resetjp_3032_:
{
lean_object* v___x_3036_; 
if (v_isShared_3034_ == 0)
{
v___x_3036_ = v___x_3033_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v_a_3031_);
v___x_3036_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
return v___x_3036_;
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
lean_object* v_a_3042_; lean_object* v___x_3044_; uint8_t v_isShared_3045_; uint8_t v_isSharedCheck_3049_; 
lean_dec_ref(v___x_2840_);
lean_dec(v___x_2838_);
lean_dec(v___x_2837_);
lean_dec_ref(v_parserState_2835_);
lean_dec_ref(v_fileMap_2834_);
lean_dec_ref(v_toProcessingContext_2833_);
lean_dec(v_origStx_2832_);
lean_dec(v_stx_2831_);
v_a_3042_ = lean_ctor_get(v___x_2844_, 0);
v_isSharedCheck_3049_ = !lean_is_exclusive(v___x_2844_);
if (v_isSharedCheck_3049_ == 0)
{
v___x_3044_ = v___x_2844_;
v_isShared_3045_ = v_isSharedCheck_3049_;
goto v_resetjp_3043_;
}
else
{
lean_inc(v_a_3042_);
lean_dec(v___x_2844_);
v___x_3044_ = lean_box(0);
v_isShared_3045_ = v_isSharedCheck_3049_;
goto v_resetjp_3043_;
}
v_resetjp_3043_:
{
lean_object* v___x_3047_; 
if (v_isShared_3045_ == 0)
{
v___x_3047_ = v___x_3044_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3048_; 
v_reuseFailAlloc_3048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3048_, 0, v_a_3042_);
v___x_3047_ = v_reuseFailAlloc_3048_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
return v___x_3047_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___boxed(lean_object* v_setupImports_3050_, lean_object* v_stx_3051_, lean_object* v_origStx_3052_, lean_object* v_toProcessingContext_3053_, lean_object* v_fileMap_3054_, lean_object* v_parserState_3055_, lean_object* v_a_3056_, lean_object* v___x_3057_, lean_object* v___x_3058_, lean_object* v___x_3059_, lean_object* v___x_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_){
_start:
{
lean_object* v_res_3063_; 
v_res_3063_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1(v_setupImports_3050_, v_stx_3051_, v_origStx_3052_, v_toProcessingContext_3053_, v_fileMap_3054_, v_parserState_3055_, v_a_3056_, v___x_3057_, v___x_3058_, v___x_3059_, v___x_3060_, v___y_3061_);
lean_dec_ref(v___y_3061_);
lean_dec_ref(v___x_3059_);
lean_dec_ref(v_a_3056_);
return v_res_3063_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0(void){
_start:
{
lean_object* v___x_3064_; lean_object* v___f_3065_; 
v___x_3064_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___f_3065_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__0), 2, 1);
lean_closure_set(v___f_3065_, 0, v___x_3064_);
return v___f_3065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(lean_object* v_setupImports_3066_, lean_object* v_stx_3067_, lean_object* v_origStx_3068_, lean_object* v_parserState_3069_, lean_object* v_a_3070_){
_start:
{
lean_object* v_toProcessingContext_3072_; lean_object* v_fileMap_3073_; lean_object* v_endPos_3074_; lean_object* v___x_3075_; lean_object* v___f_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___f_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; 
v_toProcessingContext_3072_ = lean_ctor_get(v_a_3070_, 0);
v_fileMap_3073_ = lean_ctor_get(v_toProcessingContext_3072_, 2);
v_endPos_3074_ = lean_ctor_get(v_toProcessingContext_3072_, 3);
v___x_3075_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___f_3076_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___closed__0);
v___x_3077_ = l_Lean_Elab_instInhabitedInfoTree_default;
v___x_3078_ = lean_box(0);
v___x_3079_ = lean_unsigned_to_nat(0u);
lean_inc_ref_n(v_a_3070_, 2);
lean_inc_ref(v_fileMap_3073_);
lean_inc_ref(v_toProcessingContext_3072_);
v___f_3080_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___lam__1___boxed), 13, 11);
lean_closure_set(v___f_3080_, 0, v_setupImports_3066_);
lean_closure_set(v___f_3080_, 1, v_stx_3067_);
lean_closure_set(v___f_3080_, 2, v_origStx_3068_);
lean_closure_set(v___f_3080_, 3, v_toProcessingContext_3072_);
lean_closure_set(v___f_3080_, 4, v_fileMap_3073_);
lean_closure_set(v___f_3080_, 5, v_parserState_3069_);
lean_closure_set(v___f_3080_, 6, v_a_3070_);
lean_closure_set(v___f_3080_, 7, v___x_3079_);
lean_closure_set(v___f_3080_, 8, v___x_3078_);
lean_closure_set(v___f_3080_, 9, v___x_3077_);
lean_closure_set(v___f_3080_, 10, v___x_3075_);
lean_inc(v_endPos_3074_);
v___x_3081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3079_);
lean_ctor_set(v___x_3081_, 1, v_endPos_3074_);
v___x_3082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3082_, 0, v___x_3081_);
v___x_3083_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___boxed), 5, 4);
lean_closure_set(v___x_3083_, 0, lean_box(0));
lean_closure_set(v___x_3083_, 1, v___f_3076_);
lean_closure_set(v___x_3083_, 2, v___f_3080_);
lean_closure_set(v___x_3083_, 3, v_a_3070_);
v___x_3084_ = l_Lean_Language_SnapshotTask_ofIO___redArg(v___x_3078_, v___x_3078_, v___x_3082_, v___x_3083_);
return v___x_3084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader___boxed(lean_object* v_setupImports_3085_, lean_object* v_stx_3086_, lean_object* v_origStx_3087_, lean_object* v_parserState_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_){
_start:
{
lean_object* v_res_3091_; 
v_res_3091_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(v_setupImports_3085_, v_stx_3086_, v_origStx_3087_, v_parserState_3088_, v_a_3089_);
lean_dec_ref(v_a_3089_);
return v_res_3091_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; 
v___x_3092_ = lean_box(0);
v___x_3093_ = l_Lean_Language_SnapshotTask_defaultReportingRange(v___x_3092_);
return v___x_3093_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3(void){
_start:
{
uint8_t v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; 
v___x_3098_ = 1;
v___x_3099_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__2));
v___x_3100_ = l_Lean_Name_toString(v___x_3099_, v___x_3098_);
return v___x_3100_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4(void){
_start:
{
uint8_t v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; 
v___x_3101_ = 0;
v___x_3102_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3103_ = lean_box(0);
v___x_3104_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3105_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3106_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3106_, 0, v___x_3105_);
lean_ctor_set(v___x_3106_, 1, v___x_3104_);
lean_ctor_set(v___x_3106_, 2, v___x_3103_);
lean_ctor_set(v___x_3106_, 3, v___x_3102_);
lean_ctor_set_uint8(v___x_3106_, sizeof(void*)*4, v___x_3101_);
return v___x_3106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0(lean_object* v_cmdState_3107_, lean_object* v_newStx_3108_, lean_object* v_fileMap_3109_, lean_object* v_newParserState_3110_, lean_object* v_a_3111_, lean_object* v_toSnapshot_3112_, lean_object* v_oldCmd_3113_){
_start:
{
lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v_infoState_3117_; lean_object* v_env_3118_; lean_object* v_messages_3119_; lean_object* v_scopes_3120_; lean_object* v_usedQuotCtxts_3121_; lean_object* v_nextMacroScope_3122_; lean_object* v_maxRecDepth_3123_; lean_object* v_ngen_3124_; lean_object* v_auxDeclNGen_3125_; lean_object* v_traceState_3126_; lean_object* v_snapshotTasks_3127_; lean_object* v_prevLinterStates_3128_; lean_object* v_codeQualityEntryTasks_3129_; lean_object* v___x_3131_; uint8_t v_isShared_3132_; uint8_t v_isSharedCheck_3184_; 
v___x_3115_ = lean_io_promise_new();
v___x_3116_ = l_IO_CancelToken_new();
v_infoState_3117_ = lean_ctor_get(v_cmdState_3107_, 8);
v_env_3118_ = lean_ctor_get(v_cmdState_3107_, 0);
v_messages_3119_ = lean_ctor_get(v_cmdState_3107_, 1);
v_scopes_3120_ = lean_ctor_get(v_cmdState_3107_, 2);
v_usedQuotCtxts_3121_ = lean_ctor_get(v_cmdState_3107_, 3);
v_nextMacroScope_3122_ = lean_ctor_get(v_cmdState_3107_, 4);
v_maxRecDepth_3123_ = lean_ctor_get(v_cmdState_3107_, 5);
v_ngen_3124_ = lean_ctor_get(v_cmdState_3107_, 6);
v_auxDeclNGen_3125_ = lean_ctor_get(v_cmdState_3107_, 7);
v_traceState_3126_ = lean_ctor_get(v_cmdState_3107_, 9);
v_snapshotTasks_3127_ = lean_ctor_get(v_cmdState_3107_, 10);
v_prevLinterStates_3128_ = lean_ctor_get(v_cmdState_3107_, 11);
v_codeQualityEntryTasks_3129_ = lean_ctor_get(v_cmdState_3107_, 12);
v_isSharedCheck_3184_ = !lean_is_exclusive(v_cmdState_3107_);
if (v_isSharedCheck_3184_ == 0)
{
v___x_3131_ = v_cmdState_3107_;
v_isShared_3132_ = v_isSharedCheck_3184_;
goto v_resetjp_3130_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3129_);
lean_inc(v_prevLinterStates_3128_);
lean_inc(v_snapshotTasks_3127_);
lean_inc(v_traceState_3126_);
lean_inc(v_infoState_3117_);
lean_inc(v_auxDeclNGen_3125_);
lean_inc(v_ngen_3124_);
lean_inc(v_maxRecDepth_3123_);
lean_inc(v_nextMacroScope_3122_);
lean_inc(v_usedQuotCtxts_3121_);
lean_inc(v_scopes_3120_);
lean_inc(v_messages_3119_);
lean_inc(v_env_3118_);
lean_dec(v_cmdState_3107_);
v___x_3131_ = lean_box(0);
v_isShared_3132_ = v_isSharedCheck_3184_;
goto v_resetjp_3130_;
}
v_resetjp_3130_:
{
uint8_t v_enabled_3133_; lean_object* v_assignment_3134_; lean_object* v_lazyAssignment_3135_; lean_object* v___x_3137_; uint8_t v_isShared_3138_; uint8_t v_isSharedCheck_3182_; 
v_enabled_3133_ = lean_ctor_get_uint8(v_infoState_3117_, sizeof(void*)*3);
v_assignment_3134_ = lean_ctor_get(v_infoState_3117_, 0);
v_lazyAssignment_3135_ = lean_ctor_get(v_infoState_3117_, 1);
v_isSharedCheck_3182_ = !lean_is_exclusive(v_infoState_3117_);
if (v_isSharedCheck_3182_ == 0)
{
lean_object* v_unused_3183_; 
v_unused_3183_ = lean_ctor_get(v_infoState_3117_, 2);
lean_dec(v_unused_3183_);
v___x_3137_ = v_infoState_3117_;
v_isShared_3138_ = v_isSharedCheck_3182_;
goto v_resetjp_3136_;
}
else
{
lean_inc(v_lazyAssignment_3135_);
lean_inc(v_assignment_3134_);
lean_dec(v_infoState_3117_);
v___x_3137_ = lean_box(0);
v_isShared_3138_ = v_isSharedCheck_3182_;
goto v_resetjp_3136_;
}
v_resetjp_3136_:
{
lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3146_; 
lean_inc(v_newStx_3108_);
v___x_3139_ = l_Lean_Syntax_unsetTrailing(v_newStx_3108_);
lean_inc_ref(v_env_3118_);
v___x_3140_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_mkHeaderInfoTree(v_env_3118_, v_fileMap_3109_, v___x_3139_);
v___x_3141_ = lean_unsigned_to_nat(1u);
v___x_3142_ = lean_mk_empty_array_with_capacity(v___x_3141_);
lean_inc_ref(v___x_3140_);
v___x_3143_ = lean_array_push(v___x_3142_, v___x_3140_);
v___x_3144_ = l_Lean_Array_toPArray_x27___redArg(v___x_3143_);
lean_dec_ref(v___x_3143_);
if (v_isShared_3138_ == 0)
{
lean_ctor_set(v___x_3137_, 2, v___x_3144_);
v___x_3146_ = v___x_3137_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v_assignment_3134_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v_lazyAssignment_3135_);
lean_ctor_set(v_reuseFailAlloc_3181_, 2, v___x_3144_);
lean_ctor_set_uint8(v_reuseFailAlloc_3181_, sizeof(void*)*3, v_enabled_3133_);
v___x_3146_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
lean_object* v___x_3148_; 
if (v_isShared_3132_ == 0)
{
lean_ctor_set(v___x_3131_, 8, v___x_3146_);
v___x_3148_ = v___x_3131_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3180_; 
v_reuseFailAlloc_3180_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3180_, 0, v_env_3118_);
lean_ctor_set(v_reuseFailAlloc_3180_, 1, v_messages_3119_);
lean_ctor_set(v_reuseFailAlloc_3180_, 2, v_scopes_3120_);
lean_ctor_set(v_reuseFailAlloc_3180_, 3, v_usedQuotCtxts_3121_);
lean_ctor_set(v_reuseFailAlloc_3180_, 4, v_nextMacroScope_3122_);
lean_ctor_set(v_reuseFailAlloc_3180_, 5, v_maxRecDepth_3123_);
lean_ctor_set(v_reuseFailAlloc_3180_, 6, v_ngen_3124_);
lean_ctor_set(v_reuseFailAlloc_3180_, 7, v_auxDeclNGen_3125_);
lean_ctor_set(v_reuseFailAlloc_3180_, 8, v___x_3146_);
lean_ctor_set(v_reuseFailAlloc_3180_, 9, v_traceState_3126_);
lean_ctor_set(v_reuseFailAlloc_3180_, 10, v_snapshotTasks_3127_);
lean_ctor_set(v_reuseFailAlloc_3180_, 11, v_prevLinterStates_3128_);
lean_ctor_set(v_reuseFailAlloc_3180_, 12, v_codeQualityEntryTasks_3129_);
v___x_3148_ = v_reuseFailAlloc_3180_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
lean_object* v___x_3149_; uint8_t v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v_diagnostics_3153_; lean_object* v___x_3155_; uint8_t v_isShared_3156_; uint8_t v_isSharedCheck_3176_; 
v___x_3149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3149_, 0, v_oldCmd_3113_);
v___x_3150_ = 1;
v___x_3151_ = lean_box(0);
lean_inc_ref(v___x_3116_);
lean_inc(v___x_3115_);
lean_inc_ref(v___x_3148_);
v___x_3152_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd(v___x_3149_, v_newParserState_3110_, v___x_3148_, v___x_3115_, v___x_3150_, v___x_3116_, v___x_3151_, v_a_3111_);
v_diagnostics_3153_ = lean_ctor_get(v_toSnapshot_3112_, 1);
v_isSharedCheck_3176_ = !lean_is_exclusive(v_toSnapshot_3112_);
if (v_isSharedCheck_3176_ == 0)
{
lean_object* v_unused_3177_; lean_object* v_unused_3178_; lean_object* v_unused_3179_; 
v_unused_3177_ = lean_ctor_get(v_toSnapshot_3112_, 3);
lean_dec(v_unused_3177_);
v_unused_3178_ = lean_ctor_get(v_toSnapshot_3112_, 2);
lean_dec(v_unused_3178_);
v_unused_3179_ = lean_ctor_get(v_toSnapshot_3112_, 0);
lean_dec(v_unused_3179_);
v___x_3155_ = v_toSnapshot_3112_;
v_isShared_3156_ = v_isSharedCheck_3176_;
goto v_resetjp_3154_;
}
else
{
lean_inc(v_diagnostics_3153_);
lean_dec(v_toSnapshot_3112_);
v___x_3155_ = lean_box(0);
v_isShared_3156_ = v_isSharedCheck_3176_;
goto v_resetjp_3154_;
}
v_resetjp_3154_:
{
lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; uint8_t v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3171_; 
v___x_3157_ = lean_box(0);
v___x_3158_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__0);
v___x_3159_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3160_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3161_, 0, v___x_3116_);
v___x_3162_ = l_IO_Promise_result_x21___redArg(v___x_3115_);
lean_dec(v___x_3115_);
v___x_3163_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3163_, 0, v___x_3157_);
lean_ctor_set(v___x_3163_, 1, v___x_3158_);
lean_ctor_set(v___x_3163_, 2, v___x_3161_);
lean_ctor_set(v___x_3163_, 3, v___x_3162_);
v___x_3164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3164_, 0, v___x_3148_);
lean_ctor_set(v___x_3164_, 1, v___x_3163_);
v___x_3165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3165_, 0, v___x_3164_);
v___x_3166_ = 0;
v___x_3167_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__4);
v___x_3168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3168_, 0, v_newStx_3108_);
v___x_3169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3169_, 0, v___x_3140_);
if (v_isShared_3156_ == 0)
{
lean_ctor_set(v___x_3155_, 3, v___x_3160_);
lean_ctor_set(v___x_3155_, 2, v___x_3169_);
lean_ctor_set(v___x_3155_, 0, v___x_3159_);
v___x_3171_ = v___x_3155_;
goto v_reusejp_3170_;
}
else
{
lean_object* v_reuseFailAlloc_3175_; 
v_reuseFailAlloc_3175_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3175_, 0, v___x_3159_);
lean_ctor_set(v_reuseFailAlloc_3175_, 1, v_diagnostics_3153_);
lean_ctor_set(v_reuseFailAlloc_3175_, 2, v___x_3169_);
lean_ctor_set(v_reuseFailAlloc_3175_, 3, v___x_3160_);
v___x_3171_ = v_reuseFailAlloc_3175_;
goto v_reusejp_3170_;
}
v_reusejp_3170_:
{
lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; 
lean_ctor_set_uint8(v___x_3171_, sizeof(void*)*4, v___x_3166_);
v___x_3172_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3168_, v___x_3171_);
v___x_3173_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3173_, 0, v___x_3167_);
lean_ctor_set(v___x_3173_, 1, v___x_3172_);
lean_ctor_set(v___x_3173_, 2, v___x_3165_);
v___x_3174_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3157_, v___x_3173_);
return v___x_3174_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___boxed(lean_object* v_cmdState_3185_, lean_object* v_newStx_3186_, lean_object* v_fileMap_3187_, lean_object* v_newParserState_3188_, lean_object* v_a_3189_, lean_object* v_toSnapshot_3190_, lean_object* v_oldCmd_3191_, lean_object* v___y_3192_){
_start:
{
lean_object* v_res_3193_; 
v_res_3193_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0(v_cmdState_3185_, v_newStx_3186_, v_fileMap_3187_, v_newParserState_3188_, v_a_3189_, v_toSnapshot_3190_, v_oldCmd_3191_);
lean_dec_ref(v_a_3189_);
return v_res_3193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1(lean_object* v_newStx_3194_, lean_object* v_fileMap_3195_, lean_object* v_newParserState_3196_, lean_object* v_a_3197_, lean_object* v___x_3198_, lean_object* v_oldProcessed_3199_){
_start:
{
lean_object* v_result_x3f_3201_; 
v_result_x3f_3201_ = lean_ctor_get(v_oldProcessed_3199_, 2);
if (lean_obj_tag(v_result_x3f_3201_) == 1)
{
lean_object* v_val_3202_; lean_object* v_firstCmdSnap_3203_; lean_object* v_toSnapshot_3204_; lean_object* v_cmdState_3205_; lean_object* v_stx_x3f_3206_; lean_object* v___f_3207_; lean_object* v___x_3208_; uint8_t v___x_3209_; lean_object* v___x_3210_; 
v_val_3202_ = lean_ctor_get(v_result_x3f_3201_, 0);
lean_inc(v_val_3202_);
v_firstCmdSnap_3203_ = lean_ctor_get(v_val_3202_, 1);
lean_inc_ref(v_firstCmdSnap_3203_);
v_toSnapshot_3204_ = lean_ctor_get(v_oldProcessed_3199_, 0);
lean_inc_ref(v_toSnapshot_3204_);
lean_dec_ref(v_oldProcessed_3199_);
v_cmdState_3205_ = lean_ctor_get(v_val_3202_, 0);
lean_inc_ref(v_cmdState_3205_);
lean_dec(v_val_3202_);
v_stx_x3f_3206_ = lean_ctor_get(v_firstCmdSnap_3203_, 0);
lean_inc(v_stx_x3f_3206_);
lean_inc_ref(v_a_3197_);
v___f_3207_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___boxed), 8, 6);
lean_closure_set(v___f_3207_, 0, v_cmdState_3205_);
lean_closure_set(v___f_3207_, 1, v_newStx_3194_);
lean_closure_set(v___f_3207_, 2, v_fileMap_3195_);
lean_closure_set(v___f_3207_, 3, v_newParserState_3196_);
lean_closure_set(v___f_3207_, 4, v_a_3197_);
lean_closure_set(v___f_3207_, 5, v_toSnapshot_3204_);
v___x_3208_ = lean_box(0);
v___x_3209_ = 1;
v___x_3210_ = l_Lean_Language_SnapshotTask_bindIO___redArg(v_firstCmdSnap_3203_, v___f_3207_, v_stx_x3f_3206_, v___x_3198_, v___x_3208_, v___x_3209_);
return v___x_3210_;
}
else
{
lean_object* v___x_3211_; lean_object* v___x_3212_; 
lean_dec(v___x_3198_);
lean_dec_ref(v_newParserState_3196_);
lean_dec_ref(v_fileMap_3195_);
v___x_3211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3211_, 0, v_newStx_3194_);
v___x_3212_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3211_, v_oldProcessed_3199_);
return v___x_3212_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1___boxed(lean_object* v_newStx_3213_, lean_object* v_fileMap_3214_, lean_object* v_newParserState_3215_, lean_object* v_a_3216_, lean_object* v___x_3217_, lean_object* v_oldProcessed_3218_, lean_object* v___y_3219_){
_start:
{
lean_object* v_res_3220_; 
v_res_3220_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1(v_newStx_3213_, v_fileMap_3214_, v_newParserState_3215_, v_a_3216_, v___x_3217_, v_oldProcessed_3218_);
lean_dec_ref(v_a_3216_);
return v_res_3220_;
}
}
static lean_object* _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0(void){
_start:
{
uint8_t v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; 
v___x_3221_ = 0;
v___x_3222_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3223_ = lean_box(0);
v___x_3224_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3225_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3226_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3226_, 0, v___x_3225_);
lean_ctor_set(v___x_3226_, 1, v___x_3224_);
lean_ctor_set(v___x_3226_, 2, v___x_3223_);
lean_ctor_set(v___x_3226_, 3, v___x_3222_);
lean_ctor_set_uint8(v___x_3226_, sizeof(void*)*4, v___x_3221_);
return v___x_3226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(lean_object* v_toProcessingContext_3227_, lean_object* v_a_3228_, lean_object* v_old_3229_, lean_object* v_newStx_3230_, lean_object* v_newParserState_3231_, lean_object* v___y_3232_){
_start:
{
lean_object* v_result_x3f_3234_; 
v_result_x3f_3234_ = lean_ctor_get(v_old_3229_, 4);
lean_inc(v_result_x3f_3234_);
if (lean_obj_tag(v_result_x3f_3234_) == 1)
{
lean_object* v_val_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3290_; 
v_val_3235_ = lean_ctor_get(v_result_x3f_3234_, 0);
v_isSharedCheck_3290_ = !lean_is_exclusive(v_result_x3f_3234_);
if (v_isSharedCheck_3290_ == 0)
{
v___x_3237_ = v_result_x3f_3234_;
v_isShared_3238_ = v_isSharedCheck_3290_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_val_3235_);
lean_dec(v_result_x3f_3234_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3290_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
lean_object* v_processedSnap_3239_; lean_object* v___x_3241_; uint8_t v_isShared_3242_; uint8_t v_isSharedCheck_3288_; 
v_processedSnap_3239_ = lean_ctor_get(v_val_3235_, 1);
v_isSharedCheck_3288_ = !lean_is_exclusive(v_val_3235_);
if (v_isSharedCheck_3288_ == 0)
{
lean_object* v_unused_3289_; 
v_unused_3289_ = lean_ctor_get(v_val_3235_, 0);
lean_dec(v_unused_3289_);
v___x_3241_ = v_val_3235_;
v_isShared_3242_ = v_isSharedCheck_3288_;
goto v_resetjp_3240_;
}
else
{
lean_inc(v_processedSnap_3239_);
lean_dec(v_val_3235_);
v___x_3241_ = lean_box(0);
v_isShared_3242_ = v_isSharedCheck_3288_;
goto v_resetjp_3240_;
}
v_resetjp_3240_:
{
lean_object* v_toSnapshot_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3283_; 
v_toSnapshot_3243_ = lean_ctor_get(v_old_3229_, 0);
v_isSharedCheck_3283_ = !lean_is_exclusive(v_old_3229_);
if (v_isSharedCheck_3283_ == 0)
{
lean_object* v_unused_3284_; lean_object* v_unused_3285_; lean_object* v_unused_3286_; lean_object* v_unused_3287_; 
v_unused_3284_ = lean_ctor_get(v_old_3229_, 4);
lean_dec(v_unused_3284_);
v_unused_3285_ = lean_ctor_get(v_old_3229_, 3);
lean_dec(v_unused_3285_);
v_unused_3286_ = lean_ctor_get(v_old_3229_, 2);
lean_dec(v_unused_3286_);
v_unused_3287_ = lean_ctor_get(v_old_3229_, 1);
lean_dec(v_unused_3287_);
v___x_3245_ = v_old_3229_;
v_isShared_3246_ = v_isSharedCheck_3283_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_toSnapshot_3243_);
lean_dec(v_old_3229_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3283_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
lean_object* v_pos_3247_; lean_object* v_fileMap_3248_; lean_object* v_endPos_3249_; lean_object* v_stx_x3f_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___f_3253_; lean_object* v___x_3254_; uint8_t v___x_3255_; lean_object* v___x_3256_; lean_object* v_diagnostics_3257_; lean_object* v___x_3259_; uint8_t v_isShared_3260_; uint8_t v_isSharedCheck_3279_; 
v_pos_3247_ = lean_ctor_get(v_newParserState_3231_, 0);
v_fileMap_3248_ = lean_ctor_get(v_toProcessingContext_3227_, 2);
v_endPos_3249_ = lean_ctor_get(v_toProcessingContext_3227_, 3);
v_stx_x3f_3250_ = lean_ctor_get(v_processedSnap_3239_, 0);
lean_inc(v_stx_x3f_3250_);
lean_inc(v_endPos_3249_);
lean_inc(v_pos_3247_);
v___x_3251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3251_, 0, v_pos_3247_);
lean_ctor_set(v___x_3251_, 1, v_endPos_3249_);
v___x_3252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3252_, 0, v___x_3251_);
lean_inc_ref(v___x_3252_);
lean_inc_ref(v_a_3228_);
lean_inc_ref(v_newParserState_3231_);
lean_inc_ref(v_fileMap_3248_);
lean_inc(v_newStx_3230_);
v___f_3253_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__1___boxed), 7, 5);
lean_closure_set(v___f_3253_, 0, v_newStx_3230_);
lean_closure_set(v___f_3253_, 1, v_fileMap_3248_);
lean_closure_set(v___f_3253_, 2, v_newParserState_3231_);
lean_closure_set(v___f_3253_, 3, v_a_3228_);
lean_closure_set(v___f_3253_, 4, v___x_3252_);
v___x_3254_ = lean_box(0);
v___x_3255_ = 1;
v___x_3256_ = l_Lean_Language_SnapshotTask_bindIO___redArg(v_processedSnap_3239_, v___f_3253_, v_stx_x3f_3250_, v___x_3252_, v___x_3254_, v___x_3255_);
v_diagnostics_3257_ = lean_ctor_get(v_toSnapshot_3243_, 1);
v_isSharedCheck_3279_ = !lean_is_exclusive(v_toSnapshot_3243_);
if (v_isSharedCheck_3279_ == 0)
{
lean_object* v_unused_3280_; lean_object* v_unused_3281_; lean_object* v_unused_3282_; 
v_unused_3280_ = lean_ctor_get(v_toSnapshot_3243_, 3);
lean_dec(v_unused_3280_);
v_unused_3281_ = lean_ctor_get(v_toSnapshot_3243_, 2);
lean_dec(v_unused_3281_);
v_unused_3282_ = lean_ctor_get(v_toSnapshot_3243_, 0);
lean_dec(v_unused_3282_);
v___x_3259_ = v_toSnapshot_3243_;
v_isShared_3260_ = v_isSharedCheck_3279_;
goto v_resetjp_3258_;
}
else
{
lean_inc(v_diagnostics_3257_);
lean_dec(v_toSnapshot_3243_);
v___x_3259_ = lean_box(0);
v_isShared_3260_ = v_isSharedCheck_3279_;
goto v_resetjp_3258_;
}
v_resetjp_3258_:
{
lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3264_; 
v___x_3261_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__3);
v___x_3262_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
if (v_isShared_3242_ == 0)
{
lean_ctor_set(v___x_3241_, 1, v___x_3256_);
lean_ctor_set(v___x_3241_, 0, v_newParserState_3231_);
v___x_3264_ = v___x_3241_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v_newParserState_3231_);
lean_ctor_set(v_reuseFailAlloc_3278_, 1, v___x_3256_);
v___x_3264_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
lean_object* v___x_3266_; 
if (v_isShared_3238_ == 0)
{
lean_ctor_set(v___x_3237_, 0, v___x_3264_);
v___x_3266_ = v___x_3237_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3277_; 
v_reuseFailAlloc_3277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3277_, 0, v___x_3264_);
v___x_3266_ = v_reuseFailAlloc_3277_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
uint8_t v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3271_; 
v___x_3267_ = 0;
v___x_3268_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___closed__0);
lean_inc(v_newStx_3230_);
v___x_3269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3269_, 0, v_newStx_3230_);
if (v_isShared_3260_ == 0)
{
lean_ctor_set(v___x_3259_, 3, v___x_3262_);
lean_ctor_set(v___x_3259_, 2, v___x_3254_);
lean_ctor_set(v___x_3259_, 0, v___x_3261_);
v___x_3271_ = v___x_3259_;
goto v_reusejp_3270_;
}
else
{
lean_object* v_reuseFailAlloc_3276_; 
v_reuseFailAlloc_3276_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3276_, 0, v___x_3261_);
lean_ctor_set(v_reuseFailAlloc_3276_, 1, v_diagnostics_3257_);
lean_ctor_set(v_reuseFailAlloc_3276_, 2, v___x_3254_);
lean_ctor_set(v_reuseFailAlloc_3276_, 3, v___x_3262_);
v___x_3271_ = v_reuseFailAlloc_3276_;
goto v_reusejp_3270_;
}
v_reusejp_3270_:
{
lean_object* v___x_3272_; lean_object* v___x_3274_; 
lean_ctor_set_uint8(v___x_3271_, sizeof(void*)*4, v___x_3267_);
v___x_3272_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3269_, v___x_3271_);
if (v_isShared_3246_ == 0)
{
lean_ctor_set(v___x_3245_, 4, v___x_3266_);
lean_ctor_set(v___x_3245_, 3, v_newStx_3230_);
lean_ctor_set(v___x_3245_, 2, v_toProcessingContext_3227_);
lean_ctor_set(v___x_3245_, 1, v___x_3272_);
lean_ctor_set(v___x_3245_, 0, v___x_3268_);
v___x_3274_ = v___x_3245_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v___x_3268_);
lean_ctor_set(v_reuseFailAlloc_3275_, 1, v___x_3272_);
lean_ctor_set(v_reuseFailAlloc_3275_, 2, v_toProcessingContext_3227_);
lean_ctor_set(v_reuseFailAlloc_3275_, 3, v_newStx_3230_);
lean_ctor_set(v_reuseFailAlloc_3275_, 4, v___x_3266_);
v___x_3274_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
return v___x_3274_;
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
lean_dec(v_result_x3f_3234_);
lean_dec_ref(v_newParserState_3231_);
lean_dec(v_newStx_3230_);
lean_dec_ref(v_toProcessingContext_3227_);
return v_old_3229_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___boxed(lean_object* v_toProcessingContext_3291_, lean_object* v_a_3292_, lean_object* v_old_3293_, lean_object* v_newStx_3294_, lean_object* v_newParserState_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_){
_start:
{
lean_object* v_res_3298_; 
v_res_3298_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(v_toProcessingContext_3291_, v_a_3292_, v_old_3293_, v_newStx_3294_, v_newParserState_3295_, v___y_3296_);
lean_dec_ref(v___y_3296_);
lean_dec_ref(v_a_3292_);
return v_res_3298_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__3(lean_object* v___x_3299_, lean_object* v_toProcessingContext_3300_, lean_object* v_x_3301_){
_start:
{
lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3302_ = l_Lean_Language_instInhabitedSnapshotTask_default___redArg(v___x_3299_);
v___x_3303_ = lean_box(0);
v___x_3304_ = lean_box(0);
v___x_3305_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3305_, 0, v_x_3301_);
lean_ctor_set(v___x_3305_, 1, v___x_3302_);
lean_ctor_set(v___x_3305_, 2, v_toProcessingContext_3300_);
lean_ctor_set(v___x_3305_, 3, v___x_3303_);
lean_ctor_set(v___x_3305_, 4, v___x_3304_);
return v___x_3305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(lean_object* v_toProcessingContext_3306_, lean_object* v___x_3307_, lean_object* v_setupImports_3308_, lean_object* v_old_x3f_3309_, lean_object* v___x_3310_, lean_object* v___f_3311_, lean_object* v___y_3312_){
_start:
{
lean_object* v___x_3314_; 
lean_inc(v___x_3307_);
lean_inc_ref(v_toProcessingContext_3306_);
v___x_3314_ = l_Lean_Parser_parseHeader(v_toProcessingContext_3306_, v___x_3307_);
if (lean_obj_tag(v___x_3314_) == 0)
{
lean_object* v_a_3315_; lean_object* v___x_3317_; uint8_t v_isShared_3318_; uint8_t v_isSharedCheck_3414_; 
v_a_3315_ = lean_ctor_get(v___x_3314_, 0);
v_isSharedCheck_3414_ = !lean_is_exclusive(v___x_3314_);
if (v_isSharedCheck_3414_ == 0)
{
v___x_3317_ = v___x_3314_;
v_isShared_3318_ = v_isSharedCheck_3414_;
goto v_resetjp_3316_;
}
else
{
lean_inc(v_a_3315_);
lean_dec(v___x_3314_);
v___x_3317_ = lean_box(0);
v_isShared_3318_ = v_isSharedCheck_3414_;
goto v_resetjp_3316_;
}
v_resetjp_3316_:
{
lean_object* v_snd_3319_; lean_object* v_fst_3320_; lean_object* v_fst_3321_; lean_object* v_snd_3322_; lean_object* v___x_3324_; uint8_t v_isShared_3325_; uint8_t v_isSharedCheck_3413_; 
v_snd_3319_ = lean_ctor_get(v_a_3315_, 1);
lean_inc(v_snd_3319_);
v_fst_3320_ = lean_ctor_get(v_a_3315_, 0);
lean_inc(v_fst_3320_);
lean_dec(v_a_3315_);
v_fst_3321_ = lean_ctor_get(v_snd_3319_, 0);
v_snd_3322_ = lean_ctor_get(v_snd_3319_, 1);
v_isSharedCheck_3413_ = !lean_is_exclusive(v_snd_3319_);
if (v_isSharedCheck_3413_ == 0)
{
v___x_3324_ = v_snd_3319_;
v_isShared_3325_ = v_isSharedCheck_3413_;
goto v_resetjp_3323_;
}
else
{
lean_inc(v_snd_3322_);
lean_inc(v_fst_3321_);
lean_dec(v_snd_3319_);
v___x_3324_ = lean_box(0);
v_isShared_3325_ = v_isSharedCheck_3413_;
goto v_resetjp_3323_;
}
v_resetjp_3323_:
{
uint8_t v___x_3326_; uint8_t v___x_3327_; 
v___x_3326_ = l_Lean_MessageLog_hasErrors(v_snd_3322_);
v___x_3327_ = 1;
if (v___x_3326_ == 0)
{
lean_object* v___x_3328_; lean_object* v___y_3330_; 
lean_inc(v_fst_3320_);
v___x_3328_ = l_Lean_Syntax_unsetTrailing(v_fst_3320_);
if (lean_obj_tag(v_old_x3f_3309_) == 1)
{
lean_object* v_val_3366_; lean_object* v___x_3368_; uint8_t v_isShared_3369_; uint8_t v_isSharedCheck_3381_; 
v_val_3366_ = lean_ctor_get(v_old_x3f_3309_, 0);
v_isSharedCheck_3381_ = !lean_is_exclusive(v_old_x3f_3309_);
if (v_isSharedCheck_3381_ == 0)
{
v___x_3368_ = v_old_x3f_3309_;
v_isShared_3369_ = v_isSharedCheck_3381_;
goto v_resetjp_3367_;
}
else
{
lean_inc(v_val_3366_);
lean_dec(v_old_x3f_3309_);
v___x_3368_ = lean_box(0);
v_isShared_3369_ = v_isSharedCheck_3381_;
goto v_resetjp_3367_;
}
v_resetjp_3367_:
{
lean_object* v_stx_3370_; lean_object* v_result_x3f_3371_; lean_object* v___x_3372_; uint8_t v___x_3373_; 
v_stx_3370_ = lean_ctor_get(v_val_3366_, 3);
v_result_x3f_3371_ = lean_ctor_get(v_val_3366_, 4);
lean_inc(v_stx_3370_);
v___x_3372_ = l_Lean_Syntax_unsetTrailing(v_stx_3370_);
lean_inc(v___x_3328_);
v___x_3373_ = l_Lean_Syntax_eqWithInfo(v___x_3328_, v___x_3372_);
if (v___x_3373_ == 0)
{
lean_inc(v_result_x3f_3371_);
lean_del_object(v___x_3368_);
lean_dec(v_val_3366_);
lean_dec_ref(v___f_3311_);
if (lean_obj_tag(v_result_x3f_3371_) == 0)
{
lean_dec_ref(v___x_3310_);
v___y_3330_ = v___y_3312_;
goto v___jp_3329_;
}
else
{
lean_object* v_val_3374_; lean_object* v_processedSnap_3375_; lean_object* v___x_3376_; 
v_val_3374_ = lean_ctor_get(v_result_x3f_3371_, 0);
lean_inc(v_val_3374_);
lean_dec_ref_known(v_result_x3f_3371_, 1);
v_processedSnap_3375_ = lean_ctor_get(v_val_3374_, 1);
lean_inc_ref(v_processedSnap_3375_);
lean_dec(v_val_3374_);
v___x_3376_ = l_Lean_Language_SnapshotTask_cancelRec___redArg(v___x_3310_, v_processedSnap_3375_);
v___y_3330_ = v___y_3312_;
goto v___jp_3329_;
}
}
else
{
lean_object* v___x_3377_; lean_object* v___x_3379_; 
lean_dec(v___x_3328_);
lean_del_object(v___x_3324_);
lean_dec(v_snd_3322_);
lean_del_object(v___x_3317_);
lean_dec_ref(v___x_3310_);
lean_dec_ref(v_setupImports_3308_);
lean_dec(v___x_3307_);
lean_dec_ref(v_toProcessingContext_3306_);
lean_inc_ref(v___y_3312_);
v___x_3377_ = lean_apply_5(v___f_3311_, v_val_3366_, v_fst_3320_, v_fst_3321_, v___y_3312_, lean_box(0));
if (v_isShared_3369_ == 0)
{
lean_ctor_set_tag(v___x_3368_, 0);
lean_ctor_set(v___x_3368_, 0, v___x_3377_);
v___x_3379_ = v___x_3368_;
goto v_reusejp_3378_;
}
else
{
lean_object* v_reuseFailAlloc_3380_; 
v_reuseFailAlloc_3380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3380_, 0, v___x_3377_);
v___x_3379_ = v_reuseFailAlloc_3380_;
goto v_reusejp_3378_;
}
v_reusejp_3378_:
{
return v___x_3379_;
}
}
}
}
else
{
lean_dec_ref(v___f_3311_);
lean_dec_ref(v___x_3310_);
lean_dec(v_old_x3f_3309_);
v___y_3330_ = v___y_3312_;
goto v___jp_3329_;
}
v___jp_3329_:
{
lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; uint64_t v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; size_t v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3355_; 
v___x_3331_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_3322_);
v___x_3332_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
lean_inc(v_fst_3321_);
lean_inc(v_fst_3320_);
v___x_3333_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_processHeader(v_setupImports_3308_, v___x_3328_, v_fst_3320_, v_fst_3321_, v___y_3330_);
v___x_3334_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3335_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_3307_, 2);
v___x_3336_ = l_Lean_Name_num___override(v___x_3335_, v___x_3307_);
v___x_3337_ = l_Lean_Name_str___override(v___x_3336_, v___x_3332_);
v___x_3338_ = l_Lean_Name_str___override(v___x_3337_, v___x_3334_);
v___x_3339_ = l_Lean_Name_str___override(v___x_3338_, v___x_3332_);
v___x_3340_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3341_ = l_Lean_Name_str___override(v___x_3339_, v___x_3340_);
v___x_3342_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1));
v___x_3343_ = l_Lean_Name_str___override(v___x_3341_, v___x_3342_);
v___x_3344_ = l_Lean_Name_toString(v___x_3343_, v___x_3327_);
v___x_3345_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3346_ = lean_box(0);
v___x_3347_ = 0ULL;
v___x_3348_ = lean_unsigned_to_nat(32u);
v___x_3349_ = lean_mk_empty_array_with_capacity(v___x_3348_);
v___x_3350_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3351_ = ((size_t)5ULL);
v___x_3352_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3352_, 0, v___x_3350_);
lean_ctor_set(v___x_3352_, 1, v___x_3349_);
lean_ctor_set(v___x_3352_, 2, v___x_3307_);
lean_ctor_set(v___x_3352_, 3, v___x_3307_);
lean_ctor_set_usize(v___x_3352_, 4, v___x_3351_);
v___x_3353_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3353_, 0, v___x_3352_);
lean_ctor_set_uint64(v___x_3353_, sizeof(void*)*1, v___x_3347_);
if (v_isShared_3325_ == 0)
{
lean_ctor_set(v___x_3324_, 1, v___x_3333_);
v___x_3355_ = v___x_3324_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3365_; 
v_reuseFailAlloc_3365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3365_, 0, v_fst_3321_);
lean_ctor_set(v_reuseFailAlloc_3365_, 1, v___x_3333_);
v___x_3355_ = v_reuseFailAlloc_3365_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3363_; 
v___x_3356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3356_, 0, v___x_3355_);
lean_inc_ref(v___x_3353_);
lean_inc_ref(v___x_3344_);
v___x_3357_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3357_, 0, v___x_3344_);
lean_ctor_set(v___x_3357_, 1, v___x_3345_);
lean_ctor_set(v___x_3357_, 2, v___x_3346_);
lean_ctor_set(v___x_3357_, 3, v___x_3353_);
lean_ctor_set_uint8(v___x_3357_, sizeof(void*)*4, v___x_3326_);
lean_inc(v_fst_3320_);
v___x_3358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3358_, 0, v_fst_3320_);
v___x_3359_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3359_, 0, v___x_3344_);
lean_ctor_set(v___x_3359_, 1, v___x_3331_);
lean_ctor_set(v___x_3359_, 2, v___x_3346_);
lean_ctor_set(v___x_3359_, 3, v___x_3353_);
lean_ctor_set_uint8(v___x_3359_, sizeof(void*)*4, v___x_3326_);
v___x_3360_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3358_, v___x_3359_);
v___x_3361_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3361_, 0, v___x_3357_);
lean_ctor_set(v___x_3361_, 1, v___x_3360_);
lean_ctor_set(v___x_3361_, 2, v_toProcessingContext_3306_);
lean_ctor_set(v___x_3361_, 3, v_fst_3320_);
lean_ctor_set(v___x_3361_, 4, v___x_3356_);
if (v_isShared_3318_ == 0)
{
lean_ctor_set(v___x_3317_, 0, v___x_3361_);
v___x_3363_ = v___x_3317_;
goto v_reusejp_3362_;
}
else
{
lean_object* v_reuseFailAlloc_3364_; 
v_reuseFailAlloc_3364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3364_, 0, v___x_3361_);
v___x_3363_ = v_reuseFailAlloc_3364_;
goto v_reusejp_3362_;
}
v_reusejp_3362_:
{
return v___x_3363_;
}
}
}
}
else
{
lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; uint64_t v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; size_t v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; uint8_t v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3411_; 
lean_del_object(v___x_3324_);
lean_dec(v_fst_3321_);
lean_dec_ref(v___f_3311_);
lean_dec_ref(v___x_3310_);
lean_dec(v_old_x3f_3309_);
lean_dec_ref(v_setupImports_3308_);
v___x_3382_ = l_Lean_Language_Snapshot_Diagnostics_ofMessageLog(v_snd_3322_);
v___x_3383_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__2));
v___x_3384_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__4));
v___x_3385_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__6));
lean_inc_n(v___x_3307_, 2);
v___x_3386_ = l_Lean_Name_num___override(v___x_3385_, v___x_3307_);
v___x_3387_ = l_Lean_Name_str___override(v___x_3386_, v___x_3383_);
v___x_3388_ = l_Lean_Name_str___override(v___x_3387_, v___x_3384_);
v___x_3389_ = l_Lean_Name_str___override(v___x_3388_, v___x_3383_);
v___x_3390_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_doElab___closed__0));
v___x_3391_ = l_Lean_Name_str___override(v___x_3389_, v___x_3390_);
v___x_3392_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__0___closed__1));
v___x_3393_ = l_Lean_Name_str___override(v___x_3391_, v___x_3392_);
v___x_3394_ = l_Lean_Name_toString(v___x_3393_, v___x_3327_);
v___x_3395_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3396_ = lean_box(0);
v___x_3397_ = 0ULL;
v___x_3398_ = lean_unsigned_to_nat(32u);
v___x_3399_ = lean_mk_empty_array_with_capacity(v___x_3398_);
v___x_3400_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__14);
v___x_3401_ = ((size_t)5ULL);
v___x_3402_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3402_, 0, v___x_3400_);
lean_ctor_set(v___x_3402_, 1, v___x_3399_);
lean_ctor_set(v___x_3402_, 2, v___x_3307_);
lean_ctor_set(v___x_3402_, 3, v___x_3307_);
lean_ctor_set_usize(v___x_3402_, 4, v___x_3401_);
v___x_3403_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3403_, 0, v___x_3402_);
lean_ctor_set_uint64(v___x_3403_, sizeof(void*)*1, v___x_3397_);
lean_inc_ref(v___x_3403_);
lean_inc_ref(v___x_3394_);
v___x_3404_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3404_, 0, v___x_3394_);
lean_ctor_set(v___x_3404_, 1, v___x_3395_);
lean_ctor_set(v___x_3404_, 2, v___x_3396_);
lean_ctor_set(v___x_3404_, 3, v___x_3403_);
lean_ctor_set_uint8(v___x_3404_, sizeof(void*)*4, v___x_3326_);
lean_inc(v_fst_3320_);
v___x_3405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3405_, 0, v_fst_3320_);
v___x_3406_ = 0;
v___x_3407_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3407_, 0, v___x_3394_);
lean_ctor_set(v___x_3407_, 1, v___x_3382_);
lean_ctor_set(v___x_3407_, 2, v___x_3396_);
lean_ctor_set(v___x_3407_, 3, v___x_3403_);
lean_ctor_set_uint8(v___x_3407_, sizeof(void*)*4, v___x_3406_);
v___x_3408_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3405_, v___x_3407_);
v___x_3409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3409_, 0, v___x_3404_);
lean_ctor_set(v___x_3409_, 1, v___x_3408_);
lean_ctor_set(v___x_3409_, 2, v_toProcessingContext_3306_);
lean_ctor_set(v___x_3409_, 3, v_fst_3320_);
lean_ctor_set(v___x_3409_, 4, v___x_3396_);
if (v_isShared_3318_ == 0)
{
lean_ctor_set(v___x_3317_, 0, v___x_3409_);
v___x_3411_ = v___x_3317_;
goto v_reusejp_3410_;
}
else
{
lean_object* v_reuseFailAlloc_3412_; 
v_reuseFailAlloc_3412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3412_, 0, v___x_3409_);
v___x_3411_ = v_reuseFailAlloc_3412_;
goto v_reusejp_3410_;
}
v_reusejp_3410_:
{
return v___x_3411_;
}
}
}
}
}
else
{
lean_object* v_a_3415_; lean_object* v___x_3417_; uint8_t v_isShared_3418_; uint8_t v_isSharedCheck_3422_; 
lean_dec_ref(v___f_3311_);
lean_dec_ref(v___x_3310_);
lean_dec(v_old_x3f_3309_);
lean_dec_ref(v_setupImports_3308_);
lean_dec(v___x_3307_);
lean_dec_ref(v_toProcessingContext_3306_);
v_a_3415_ = lean_ctor_get(v___x_3314_, 0);
v_isSharedCheck_3422_ = !lean_is_exclusive(v___x_3314_);
if (v_isSharedCheck_3422_ == 0)
{
v___x_3417_ = v___x_3314_;
v_isShared_3418_ = v_isSharedCheck_3422_;
goto v_resetjp_3416_;
}
else
{
lean_inc(v_a_3415_);
lean_dec(v___x_3314_);
v___x_3417_ = lean_box(0);
v_isShared_3418_ = v_isSharedCheck_3422_;
goto v_resetjp_3416_;
}
v_resetjp_3416_:
{
lean_object* v___x_3420_; 
if (v_isShared_3418_ == 0)
{
v___x_3420_ = v___x_3417_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3421_; 
v_reuseFailAlloc_3421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3421_, 0, v_a_3415_);
v___x_3420_ = v_reuseFailAlloc_3421_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
return v___x_3420_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4___boxed(lean_object* v_toProcessingContext_3423_, lean_object* v___x_3424_, lean_object* v_setupImports_3425_, lean_object* v_old_x3f_3426_, lean_object* v___x_3427_, lean_object* v___f_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_){
_start:
{
lean_object* v_res_3431_; 
v_res_3431_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4(v_toProcessingContext_3423_, v___x_3424_, v_setupImports_3425_, v_old_x3f_3426_, v___x_3427_, v___f_3428_, v___y_3429_);
lean_dec_ref(v___y_3429_);
return v_res_3431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader(lean_object* v_setupImports_3432_, lean_object* v_old_x3f_3433_, lean_object* v_a_3434_){
_start:
{
lean_object* v_toProcessingContext_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___f_3439_; lean_object* v___f_3440_; lean_object* v___y_3442_; 
v_toProcessingContext_3436_ = lean_ctor_get(v_a_3434_, 0);
v___x_3437_ = l_Lean_Language_instInhabitedSnapshotLeaf;
v___x_3438_ = l_Lean_Language_Lean_instToSnapshotTreeHeaderProcessedSnapshot;
lean_inc_ref(v_a_3434_);
lean_inc_ref_n(v_toProcessingContext_3436_, 2);
v___f_3439_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2___boxed), 7, 2);
lean_closure_set(v___f_3439_, 0, v_toProcessingContext_3436_);
lean_closure_set(v___f_3439_, 1, v_a_3434_);
v___f_3440_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__3), 3, 2);
lean_closure_set(v___f_3440_, 0, v___x_3437_);
lean_closure_set(v___f_3440_, 1, v_toProcessingContext_3436_);
if (lean_obj_tag(v_old_x3f_3433_) == 1)
{
lean_object* v_val_3446_; lean_object* v_result_x3f_3447_; 
v_val_3446_ = lean_ctor_get(v_old_x3f_3433_, 0);
v_result_x3f_3447_ = lean_ctor_get(v_val_3446_, 4);
if (lean_obj_tag(v_result_x3f_3447_) == 1)
{
lean_object* v_stx_3448_; lean_object* v_val_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; 
v_stx_3448_ = lean_ctor_get(v_val_3446_, 3);
v_val_3449_ = lean_ctor_get(v_result_x3f_3447_, 0);
lean_inc(v_val_3446_);
v___x_3450_ = l_Lean_Language_Lean_HeaderParsedSnapshot_processedResult(v_val_3446_);
v___x_3451_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v___x_3450_);
if (lean_obj_tag(v___x_3451_) == 1)
{
lean_object* v_val_3452_; 
v_val_3452_ = lean_ctor_get(v___x_3451_, 0);
lean_inc(v_val_3452_);
lean_dec_ref_known(v___x_3451_, 1);
if (lean_obj_tag(v_val_3452_) == 1)
{
lean_object* v_val_3453_; lean_object* v_firstCmdSnap_3454_; lean_object* v___x_3455_; 
v_val_3453_ = lean_ctor_get(v_val_3452_, 0);
lean_inc(v_val_3453_);
lean_dec_ref_known(v_val_3452_, 1);
v_firstCmdSnap_3454_ = lean_ctor_get(v_val_3453_, 1);
lean_inc_ref(v_firstCmdSnap_3454_);
lean_dec(v_val_3453_);
v___x_3455_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_firstCmdSnap_3454_);
if (lean_obj_tag(v___x_3455_) == 1)
{
lean_object* v_val_3456_; lean_object* v_nextCmdSnap_x3f_3457_; 
v_val_3456_ = lean_ctor_get(v___x_3455_, 0);
lean_inc(v_val_3456_);
lean_dec_ref_known(v___x_3455_, 1);
v_nextCmdSnap_x3f_3457_ = lean_ctor_get(v_val_3456_, 4);
lean_inc(v_nextCmdSnap_x3f_3457_);
lean_dec(v_val_3456_);
if (lean_obj_tag(v_nextCmdSnap_x3f_3457_) == 0)
{
v___y_3442_ = v_a_3434_;
goto v___jp_3441_;
}
else
{
lean_object* v_val_3458_; lean_object* v___x_3459_; 
v_val_3458_ = lean_ctor_get(v_nextCmdSnap_x3f_3457_, 0);
lean_inc(v_val_3458_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3457_, 1);
v___x_3459_ = l_Lean_Language_SnapshotTask_get_x3f___redArg(v_val_3458_);
if (lean_obj_tag(v___x_3459_) == 1)
{
lean_object* v_val_3460_; lean_object* v_parserState_3461_; lean_object* v_pos_3462_; uint8_t v___x_3463_; 
v_val_3460_ = lean_ctor_get(v___x_3459_, 0);
lean_inc(v_val_3460_);
lean_dec_ref_known(v___x_3459_, 1);
v_parserState_3461_ = lean_ctor_get(v_val_3460_, 2);
lean_inc_ref(v_parserState_3461_);
lean_dec(v_val_3460_);
v_pos_3462_ = lean_ctor_get(v_parserState_3461_, 0);
lean_inc(v_pos_3462_);
lean_dec_ref(v_parserState_3461_);
v___x_3463_ = l_Lean_Language_Lean_isBeforeEditPos(v_pos_3462_, v_a_3434_);
lean_dec(v_pos_3462_);
if (v___x_3463_ == 0)
{
v___y_3442_ = v_a_3434_;
goto v___jp_3441_;
}
else
{
lean_object* v_parserState_3464_; lean_object* v___x_3465_; 
lean_inc(v_stx_3448_);
lean_inc(v_val_3446_);
lean_dec_ref_known(v_old_x3f_3433_, 1);
lean_dec_ref(v___f_3440_);
lean_dec_ref(v___f_3439_);
lean_dec_ref(v_setupImports_3432_);
v_parserState_3464_ = lean_ctor_get(v_val_3449_, 0);
lean_inc_ref(v_parserState_3464_);
lean_inc_ref(v_toProcessingContext_3436_);
v___x_3465_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__2(v_toProcessingContext_3436_, v_a_3434_, v_val_3446_, v_stx_3448_, v_parserState_3464_, v_a_3434_);
return v___x_3465_;
}
}
else
{
lean_dec(v___x_3459_);
v___y_3442_ = v_a_3434_;
goto v___jp_3441_;
}
}
}
else
{
lean_dec(v___x_3455_);
v___y_3442_ = v_a_3434_;
goto v___jp_3441_;
}
}
else
{
lean_dec(v_val_3452_);
v___y_3442_ = v_a_3434_;
goto v___jp_3441_;
}
}
else
{
lean_dec(v___x_3451_);
v___y_3442_ = v_a_3434_;
goto v___jp_3441_;
}
}
else
{
v___y_3442_ = v_a_3434_;
goto v___jp_3441_;
}
}
else
{
v___y_3442_ = v_a_3434_;
goto v___jp_3441_;
}
v___jp_3441_:
{
lean_object* v___x_3443_; lean_object* v___f_3444_; lean_object* v___x_3445_; 
v___x_3443_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_toProcessingContext_3436_);
v___f_3444_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___lam__4___boxed), 8, 6);
lean_closure_set(v___f_3444_, 0, v_toProcessingContext_3436_);
lean_closure_set(v___f_3444_, 1, v___x_3443_);
lean_closure_set(v___f_3444_, 2, v_setupImports_3432_);
lean_closure_set(v___f_3444_, 3, v_old_x3f_3433_);
lean_closure_set(v___f_3444_, 4, v___x_3438_);
lean_closure_set(v___f_3444_, 5, v___f_3439_);
v___x_3445_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg(v___f_3440_, v___f_3444_, v___y_3442_);
return v___x_3445_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___boxed(lean_object* v_setupImports_3466_, lean_object* v_old_x3f_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_){
_start:
{
lean_object* v_res_3470_; 
v_res_3470_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader(v_setupImports_3466_, v_old_x3f_3467_, v_a_3468_);
lean_dec_ref(v_a_3468_);
return v_res_3470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process(lean_object* v_setupImports_3471_, lean_object* v_old_x3f_3472_, lean_object* v_a_3473_){
_start:
{
lean_object* v___x_3475_; 
lean_inc(v_old_x3f_3472_);
v___x_3475_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseHeader___boxed), 4, 2);
lean_closure_set(v___x_3475_, 0, v_setupImports_3471_);
lean_closure_set(v___x_3475_, 1, v_old_x3f_3472_);
if (lean_obj_tag(v_old_x3f_3472_) == 0)
{
lean_object* v___x_3476_; lean_object* v___x_3477_; 
v___x_3476_ = lean_box(0);
v___x_3477_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___x_3475_, v___x_3476_, v_a_3473_);
return v___x_3477_;
}
else
{
lean_object* v_val_3478_; lean_object* v___x_3480_; uint8_t v_isShared_3481_; uint8_t v_isSharedCheck_3487_; 
v_val_3478_ = lean_ctor_get(v_old_x3f_3472_, 0);
v_isSharedCheck_3487_ = !lean_is_exclusive(v_old_x3f_3472_);
if (v_isSharedCheck_3487_ == 0)
{
v___x_3480_ = v_old_x3f_3472_;
v_isShared_3481_ = v_isSharedCheck_3487_;
goto v_resetjp_3479_;
}
else
{
lean_inc(v_val_3478_);
lean_dec(v_old_x3f_3472_);
v___x_3480_ = lean_box(0);
v_isShared_3481_ = v_isSharedCheck_3487_;
goto v_resetjp_3479_;
}
v_resetjp_3479_:
{
lean_object* v_ictx_3482_; lean_object* v___x_3484_; 
v_ictx_3482_ = lean_ctor_get(v_val_3478_, 2);
lean_inc_ref(v_ictx_3482_);
lean_dec(v_val_3478_);
if (v_isShared_3481_ == 0)
{
lean_ctor_set(v___x_3480_, 0, v_ictx_3482_);
v___x_3484_ = v___x_3480_;
goto v_reusejp_3483_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v_ictx_3482_);
v___x_3484_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3483_;
}
v_reusejp_3483_:
{
lean_object* v___x_3485_; 
v___x_3485_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___x_3475_, v___x_3484_, v_a_3473_);
return v___x_3485_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_process___boxed(lean_object* v_setupImports_3488_, lean_object* v_old_x3f_3489_, lean_object* v_a_3490_, lean_object* v_a_3491_){
_start:
{
lean_object* v_res_3492_; 
v_res_3492_ = l_Lean_Language_Lean_process(v_setupImports_3488_, v_old_x3f_3489_, v_a_3490_);
lean_dec_ref(v_a_3490_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands(lean_object* v_inputCtx_3493_, lean_object* v_parserState_3494_, lean_object* v_commandState_3495_, lean_object* v_old_x3f_3496_){
_start:
{
lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3506_; 
v___x_3498_ = lean_io_promise_new();
v___x_3499_ = l_IO_CancelToken_new();
if (lean_obj_tag(v_old_x3f_3496_) == 0)
{
lean_object* v___x_3521_; 
v___x_3521_ = lean_box(0);
v___y_3506_ = v___x_3521_;
goto v___jp_3505_;
}
else
{
lean_object* v_val_3522_; lean_object* v_snd_3523_; lean_object* v___x_3524_; 
v_val_3522_ = lean_ctor_get(v_old_x3f_3496_, 0);
v_snd_3523_ = lean_ctor_get(v_val_3522_, 1);
lean_inc(v_snd_3523_);
v___x_3524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3524_, 0, v_snd_3523_);
v___y_3506_ = v___x_3524_;
goto v___jp_3505_;
}
v___jp_3500_:
{
lean_object* v___x_3503_; lean_object* v___x_3504_; 
v___x_3503_ = l_Lean_Language_Lean_LeanProcessingM_run___redArg(v___y_3501_, v___y_3502_, v_inputCtx_3493_);
lean_dec(v___x_3503_);
v___x_3504_ = l_IO_Promise_result_x21___redArg(v___x_3498_);
lean_dec(v___x_3498_);
return v___x_3504_;
}
v___jp_3505_:
{
uint8_t v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; 
v___x_3507_ = 1;
v___x_3508_ = lean_box(0);
v___x_3509_ = lean_box(v___x_3507_);
lean_inc(v___x_3498_);
v___x_3510_ = lean_alloc_closure((void*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___boxed), 9, 7);
lean_closure_set(v___x_3510_, 0, v___y_3506_);
lean_closure_set(v___x_3510_, 1, v_parserState_3494_);
lean_closure_set(v___x_3510_, 2, v_commandState_3495_);
lean_closure_set(v___x_3510_, 3, v___x_3498_);
lean_closure_set(v___x_3510_, 4, v___x_3509_);
lean_closure_set(v___x_3510_, 5, v___x_3499_);
lean_closure_set(v___x_3510_, 6, v___x_3508_);
if (lean_obj_tag(v_old_x3f_3496_) == 0)
{
lean_object* v___x_3511_; 
v___x_3511_ = lean_box(0);
v___y_3501_ = v___x_3510_;
v___y_3502_ = v___x_3511_;
goto v___jp_3500_;
}
else
{
lean_object* v_val_3512_; lean_object* v___x_3514_; uint8_t v_isShared_3515_; uint8_t v_isSharedCheck_3520_; 
v_val_3512_ = lean_ctor_get(v_old_x3f_3496_, 0);
v_isSharedCheck_3520_ = !lean_is_exclusive(v_old_x3f_3496_);
if (v_isSharedCheck_3520_ == 0)
{
v___x_3514_ = v_old_x3f_3496_;
v_isShared_3515_ = v_isSharedCheck_3520_;
goto v_resetjp_3513_;
}
else
{
lean_inc(v_val_3512_);
lean_dec(v_old_x3f_3496_);
v___x_3514_ = lean_box(0);
v_isShared_3515_ = v_isSharedCheck_3520_;
goto v_resetjp_3513_;
}
v_resetjp_3513_:
{
lean_object* v_fst_3516_; lean_object* v___x_3518_; 
v_fst_3516_ = lean_ctor_get(v_val_3512_, 0);
lean_inc(v_fst_3516_);
lean_dec(v_val_3512_);
if (v_isShared_3515_ == 0)
{
lean_ctor_set(v___x_3514_, 0, v_fst_3516_);
v___x_3518_ = v___x_3514_;
goto v_reusejp_3517_;
}
else
{
lean_object* v_reuseFailAlloc_3519_; 
v_reuseFailAlloc_3519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3519_, 0, v_fst_3516_);
v___x_3518_ = v_reuseFailAlloc_3519_;
goto v_reusejp_3517_;
}
v_reusejp_3517_:
{
v___y_3501_ = v___x_3510_;
v___y_3502_ = v___x_3518_;
goto v___jp_3500_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_processCommands___boxed(lean_object* v_inputCtx_3525_, lean_object* v_parserState_3526_, lean_object* v_commandState_3527_, lean_object* v_old_x3f_3528_, lean_object* v_a_3529_){
_start:
{
lean_object* v_res_3530_; 
v_res_3530_ = l_Lean_Language_Lean_processCommands(v_inputCtx_3525_, v_parserState_3526_, v_commandState_3527_, v_old_x3f_3528_);
lean_dec_ref(v_inputCtx_3525_);
return v_res_3530_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_waitForFinalCmdState_x3f_goCmd(lean_object* v_snap_3531_){
_start:
{
lean_object* v_nextCmdSnap_x3f_3532_; 
v_nextCmdSnap_x3f_3532_ = lean_ctor_get(v_snap_3531_, 4);
if (lean_obj_tag(v_nextCmdSnap_x3f_3532_) == 1)
{
lean_object* v_val_3533_; lean_object* v___x_3534_; 
lean_inc_ref(v_nextCmdSnap_x3f_3532_);
lean_dec_ref(v_snap_3531_);
v_val_3533_ = lean_ctor_get(v_nextCmdSnap_x3f_3532_, 0);
lean_inc(v_val_3533_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3532_, 1);
v___x_3534_ = l_Lean_Language_SnapshotTask_get___redArg(v_val_3533_);
v_snap_3531_ = v___x_3534_;
goto _start;
}
else
{
lean_object* v_elabSnap_3536_; lean_object* v_resultSnap_3537_; lean_object* v___x_3538_; lean_object* v_cmdState_3539_; lean_object* v___x_3540_; 
v_elabSnap_3536_ = lean_ctor_get(v_snap_3531_, 3);
lean_inc_ref(v_elabSnap_3536_);
lean_dec_ref(v_snap_3531_);
v_resultSnap_3537_ = lean_ctor_get(v_elabSnap_3536_, 2);
lean_inc_ref(v_resultSnap_3537_);
lean_dec_ref(v_elabSnap_3536_);
v___x_3538_ = l_Lean_Language_SnapshotTask_get___redArg(v_resultSnap_3537_);
v_cmdState_3539_ = lean_ctor_get(v___x_3538_, 1);
lean_inc_ref(v_cmdState_3539_);
lean_dec(v___x_3538_);
v___x_3540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3540_, 0, v_cmdState_3539_);
return v___x_3540_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_waitForFinalCmdState_x3f(lean_object* v_snap_3541_){
_start:
{
lean_object* v_result_x3f_3542_; 
v_result_x3f_3542_ = lean_ctor_get(v_snap_3541_, 4);
lean_inc(v_result_x3f_3542_);
lean_dec_ref(v_snap_3541_);
if (lean_obj_tag(v_result_x3f_3542_) == 0)
{
lean_object* v___x_3543_; 
v___x_3543_ = lean_box(0);
return v___x_3543_;
}
else
{
lean_object* v_val_3544_; lean_object* v_processedSnap_3545_; lean_object* v___x_3546_; lean_object* v_result_x3f_3547_; 
v_val_3544_ = lean_ctor_get(v_result_x3f_3542_, 0);
lean_inc(v_val_3544_);
lean_dec_ref_known(v_result_x3f_3542_, 1);
v_processedSnap_3545_ = lean_ctor_get(v_val_3544_, 1);
lean_inc_ref(v_processedSnap_3545_);
lean_dec(v_val_3544_);
v___x_3546_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3545_);
v_result_x3f_3547_ = lean_ctor_get(v___x_3546_, 2);
lean_inc(v_result_x3f_3547_);
lean_dec(v___x_3546_);
if (lean_obj_tag(v_result_x3f_3547_) == 0)
{
lean_object* v___x_3548_; 
v___x_3548_ = lean_box(0);
return v___x_3548_;
}
else
{
lean_object* v_val_3549_; lean_object* v_firstCmdSnap_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; 
v_val_3549_ = lean_ctor_get(v_result_x3f_3547_, 0);
lean_inc(v_val_3549_);
lean_dec_ref_known(v_result_x3f_3547_, 1);
v_firstCmdSnap_3550_ = lean_ctor_get(v_val_3549_, 1);
lean_inc_ref(v_firstCmdSnap_3550_);
lean_dec(v_val_3549_);
v___x_3551_ = l_Lean_Language_SnapshotTask_get___redArg(v_firstCmdSnap_3550_);
v___x_3552_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_waitForFinalCmdState_x3f_goCmd(v___x_3551_);
return v___x_3552_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(lean_object* v_f_3553_, lean_object* v_snap_3554_, lean_object* v_acc_3555_){
_start:
{
lean_object* v_nextCmdSnap_x3f_3556_; lean_object* v_acc_3557_; 
v_nextCmdSnap_x3f_3556_ = lean_ctor_get(v_snap_3554_, 4);
lean_inc(v_nextCmdSnap_x3f_3556_);
lean_inc(v_f_3553_);
v_acc_3557_ = lean_apply_2(v_f_3553_, v_acc_3555_, v_snap_3554_);
if (lean_obj_tag(v_nextCmdSnap_x3f_3556_) == 1)
{
lean_object* v_val_3558_; lean_object* v___x_3559_; 
v_val_3558_ = lean_ctor_get(v_nextCmdSnap_x3f_3556_, 0);
lean_inc(v_val_3558_);
lean_dec_ref_known(v_nextCmdSnap_x3f_3556_, 1);
v___x_3559_ = l_Lean_Language_SnapshotTask_get___redArg(v_val_3558_);
v_snap_3554_ = v___x_3559_;
v_acc_3555_ = v_acc_3557_;
goto _start;
}
else
{
lean_dec(v_nextCmdSnap_x3f_3556_);
lean_dec(v_f_3553_);
return v_acc_3557_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go(lean_object* v_00_u03b1_3561_, lean_object* v_f_3562_, lean_object* v_snap_3563_, lean_object* v_acc_3564_){
_start:
{
lean_object* v___x_3565_; 
v___x_3565_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(v_f_3562_, v_snap_3563_, v_acc_3564_);
return v___x_3565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(lean_object* v_snap_3566_, lean_object* v_init_3567_, lean_object* v_f_3568_){
_start:
{
lean_object* v_result_x3f_3569_; 
v_result_x3f_3569_ = lean_ctor_get(v_snap_3566_, 4);
lean_inc(v_result_x3f_3569_);
lean_dec_ref(v_snap_3566_);
if (lean_obj_tag(v_result_x3f_3569_) == 0)
{
lean_object* v___x_3570_; 
lean_dec(v_f_3568_);
lean_dec(v_init_3567_);
v___x_3570_ = lean_box(0);
return v___x_3570_;
}
else
{
lean_object* v_val_3571_; lean_object* v_processedSnap_3572_; lean_object* v___x_3573_; lean_object* v_result_x3f_3574_; 
v_val_3571_ = lean_ctor_get(v_result_x3f_3569_, 0);
lean_inc(v_val_3571_);
lean_dec_ref_known(v_result_x3f_3569_, 1);
v_processedSnap_3572_ = lean_ctor_get(v_val_3571_, 1);
lean_inc_ref(v_processedSnap_3572_);
lean_dec(v_val_3571_);
v___x_3573_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3572_);
v_result_x3f_3574_ = lean_ctor_get(v___x_3573_, 2);
lean_inc(v_result_x3f_3574_);
lean_dec(v___x_3573_);
if (lean_obj_tag(v_result_x3f_3574_) == 0)
{
lean_object* v___x_3575_; 
lean_dec(v_f_3568_);
lean_dec(v_init_3567_);
v___x_3575_ = lean_box(0);
return v___x_3575_;
}
else
{
lean_object* v_val_3576_; lean_object* v___x_3578_; uint8_t v_isShared_3579_; uint8_t v_isSharedCheck_3586_; 
v_val_3576_ = lean_ctor_get(v_result_x3f_3574_, 0);
v_isSharedCheck_3586_ = !lean_is_exclusive(v_result_x3f_3574_);
if (v_isSharedCheck_3586_ == 0)
{
v___x_3578_ = v_result_x3f_3574_;
v_isShared_3579_ = v_isSharedCheck_3586_;
goto v_resetjp_3577_;
}
else
{
lean_inc(v_val_3576_);
lean_dec(v_result_x3f_3574_);
v___x_3578_ = lean_box(0);
v_isShared_3579_ = v_isSharedCheck_3586_;
goto v_resetjp_3577_;
}
v_resetjp_3577_:
{
lean_object* v_firstCmdSnap_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3584_; 
v_firstCmdSnap_3580_ = lean_ctor_get(v_val_3576_, 1);
lean_inc_ref(v_firstCmdSnap_3580_);
lean_dec(v_val_3576_);
v___x_3581_ = l_Lean_Language_SnapshotTask_get___redArg(v_firstCmdSnap_3580_);
v___x_3582_ = l___private_Lean_Language_Lean_0__Lean_Language_Lean_foldCmdSnaps_x3f_go___redArg(v_f_3568_, v___x_3581_, v_init_3567_);
if (v_isShared_3579_ == 0)
{
lean_ctor_set(v___x_3578_, 0, v___x_3582_);
v___x_3584_ = v___x_3578_;
goto v_reusejp_3583_;
}
else
{
lean_object* v_reuseFailAlloc_3585_; 
v_reuseFailAlloc_3585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3585_, 0, v___x_3582_);
v___x_3584_ = v_reuseFailAlloc_3585_;
goto v_reusejp_3583_;
}
v_reusejp_3583_:
{
return v___x_3584_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_foldCmdSnaps_x3f(lean_object* v_00_u03b1_3587_, lean_object* v_snap_3588_, lean_object* v_init_3589_, lean_object* v_f_3590_){
_start:
{
lean_object* v___x_3591_; 
v___x_3591_ = l_Lean_Language_Lean_foldCmdSnaps_x3f___redArg(v_snap_3588_, v_init_3589_, v_f_3590_);
return v___x_3591_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__2(void){
_start:
{
uint8_t v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; 
v___x_3597_ = 1;
v___x_3598_ = ((lean_object*)(l_Lean_Language_Lean_truncateToHeader___closed__1));
v___x_3599_ = l_Lean_Name_toString(v___x_3598_, v___x_3597_);
return v___x_3599_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__3(void){
_start:
{
uint8_t v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; 
v___x_3600_ = 0;
v___x_3601_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_withHeaderExceptions___redArg___closed__16);
v___x_3602_ = lean_box(0);
v___x_3603_ = l_Lean_Language_Snapshot_Diagnostics_empty;
v___x_3604_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__2, &l_Lean_Language_Lean_truncateToHeader___closed__2_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__2);
v___x_3605_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3605_, 0, v___x_3604_);
lean_ctor_set(v___x_3605_, 1, v___x_3603_);
lean_ctor_set(v___x_3605_, 2, v___x_3602_);
lean_ctor_set(v___x_3605_, 3, v___x_3601_);
lean_ctor_set_uint8(v___x_3605_, sizeof(void*)*4, v___x_3600_);
return v___x_3605_;
}
}
static lean_object* _init_l_Lean_Language_Lean_truncateToHeader___closed__4(void){
_start:
{
lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; 
v___x_3606_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__3, &l_Lean_Language_Lean_truncateToHeader___closed__3_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__3);
v___x_3607_ = lean_box(0);
v___x_3608_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3607_, v___x_3606_);
return v___x_3608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_Lean_truncateToHeader(lean_object* v_snap_3609_){
_start:
{
lean_object* v_result_x3f_3610_; 
v_result_x3f_3610_ = lean_ctor_get(v_snap_3609_, 4);
lean_inc(v_result_x3f_3610_);
if (lean_obj_tag(v_result_x3f_3610_) == 1)
{
lean_object* v_val_3611_; lean_object* v___x_3613_; uint8_t v_isShared_3614_; uint8_t v_isSharedCheck_3686_; 
v_val_3611_ = lean_ctor_get(v_result_x3f_3610_, 0);
v_isSharedCheck_3686_ = !lean_is_exclusive(v_result_x3f_3610_);
if (v_isSharedCheck_3686_ == 0)
{
v___x_3613_ = v_result_x3f_3610_;
v_isShared_3614_ = v_isSharedCheck_3686_;
goto v_resetjp_3612_;
}
else
{
lean_inc(v_val_3611_);
lean_dec(v_result_x3f_3610_);
v___x_3613_ = lean_box(0);
v_isShared_3614_ = v_isSharedCheck_3686_;
goto v_resetjp_3612_;
}
v_resetjp_3612_:
{
lean_object* v_toSnapshot_3615_; lean_object* v_metaSnap_3616_; lean_object* v_ictx_3617_; lean_object* v_stx_3618_; lean_object* v_parserState_3619_; lean_object* v_processedSnap_3620_; lean_object* v___x_3622_; uint8_t v_isShared_3623_; uint8_t v_isSharedCheck_3685_; 
v_toSnapshot_3615_ = lean_ctor_get(v_snap_3609_, 0);
v_metaSnap_3616_ = lean_ctor_get(v_snap_3609_, 1);
v_ictx_3617_ = lean_ctor_get(v_snap_3609_, 2);
v_stx_3618_ = lean_ctor_get(v_snap_3609_, 3);
v_parserState_3619_ = lean_ctor_get(v_val_3611_, 0);
v_processedSnap_3620_ = lean_ctor_get(v_val_3611_, 1);
v_isSharedCheck_3685_ = !lean_is_exclusive(v_val_3611_);
if (v_isSharedCheck_3685_ == 0)
{
v___x_3622_ = v_val_3611_;
v_isShared_3623_ = v_isSharedCheck_3685_;
goto v_resetjp_3621_;
}
else
{
lean_inc(v_processedSnap_3620_);
lean_inc(v_parserState_3619_);
lean_dec(v_val_3611_);
v___x_3622_ = lean_box(0);
v_isShared_3623_ = v_isSharedCheck_3685_;
goto v_resetjp_3621_;
}
v_resetjp_3621_:
{
lean_object* v_processed_3624_; lean_object* v_result_x3f_3625_; 
v_processed_3624_ = l_Lean_Language_SnapshotTask_get___redArg(v_processedSnap_3620_);
v_result_x3f_3625_ = lean_ctor_get(v_processed_3624_, 2);
lean_inc(v_result_x3f_3625_);
if (lean_obj_tag(v_result_x3f_3625_) == 1)
{
lean_object* v___x_3627_; uint8_t v_isShared_3628_; uint8_t v_isSharedCheck_3679_; 
lean_inc(v_stx_3618_);
lean_inc_ref(v_ictx_3617_);
lean_inc_ref(v_metaSnap_3616_);
lean_inc_ref(v_toSnapshot_3615_);
v_isSharedCheck_3679_ = !lean_is_exclusive(v_snap_3609_);
if (v_isSharedCheck_3679_ == 0)
{
lean_object* v_unused_3680_; lean_object* v_unused_3681_; lean_object* v_unused_3682_; lean_object* v_unused_3683_; lean_object* v_unused_3684_; 
v_unused_3680_ = lean_ctor_get(v_snap_3609_, 4);
lean_dec(v_unused_3680_);
v_unused_3681_ = lean_ctor_get(v_snap_3609_, 3);
lean_dec(v_unused_3681_);
v_unused_3682_ = lean_ctor_get(v_snap_3609_, 2);
lean_dec(v_unused_3682_);
v_unused_3683_ = lean_ctor_get(v_snap_3609_, 1);
lean_dec(v_unused_3683_);
v_unused_3684_ = lean_ctor_get(v_snap_3609_, 0);
lean_dec(v_unused_3684_);
v___x_3627_ = v_snap_3609_;
v_isShared_3628_ = v_isSharedCheck_3679_;
goto v_resetjp_3626_;
}
else
{
lean_dec(v_snap_3609_);
v___x_3627_ = lean_box(0);
v_isShared_3628_ = v_isSharedCheck_3679_;
goto v_resetjp_3626_;
}
v_resetjp_3626_:
{
lean_object* v_val_3629_; lean_object* v___x_3631_; uint8_t v_isShared_3632_; uint8_t v_isSharedCheck_3678_; 
v_val_3629_ = lean_ctor_get(v_result_x3f_3625_, 0);
v_isSharedCheck_3678_ = !lean_is_exclusive(v_result_x3f_3625_);
if (v_isSharedCheck_3678_ == 0)
{
v___x_3631_ = v_result_x3f_3625_;
v_isShared_3632_ = v_isSharedCheck_3678_;
goto v_resetjp_3630_;
}
else
{
lean_inc(v_val_3629_);
lean_dec(v_result_x3f_3625_);
v___x_3631_ = lean_box(0);
v_isShared_3632_ = v_isSharedCheck_3678_;
goto v_resetjp_3630_;
}
v_resetjp_3630_:
{
lean_object* v_toSnapshot_3633_; lean_object* v_metaSnap_3634_; lean_object* v___x_3636_; uint8_t v_isShared_3637_; uint8_t v_isSharedCheck_3676_; 
v_toSnapshot_3633_ = lean_ctor_get(v_processed_3624_, 0);
v_metaSnap_3634_ = lean_ctor_get(v_processed_3624_, 1);
v_isSharedCheck_3676_ = !lean_is_exclusive(v_processed_3624_);
if (v_isSharedCheck_3676_ == 0)
{
lean_object* v_unused_3677_; 
v_unused_3677_ = lean_ctor_get(v_processed_3624_, 2);
lean_dec(v_unused_3677_);
v___x_3636_ = v_processed_3624_;
v_isShared_3637_ = v_isSharedCheck_3676_;
goto v_resetjp_3635_;
}
else
{
lean_inc(v_metaSnap_3634_);
lean_inc(v_toSnapshot_3633_);
lean_dec(v_processed_3624_);
v___x_3636_ = lean_box(0);
v_isShared_3637_ = v_isSharedCheck_3676_;
goto v_resetjp_3635_;
}
v_resetjp_3635_:
{
lean_object* v_cmdState_3638_; lean_object* v___x_3640_; uint8_t v_isShared_3641_; uint8_t v_isSharedCheck_3674_; 
v_cmdState_3638_ = lean_ctor_get(v_val_3629_, 0);
v_isSharedCheck_3674_ = !lean_is_exclusive(v_val_3629_);
if (v_isSharedCheck_3674_ == 0)
{
lean_object* v_unused_3675_; 
v_unused_3675_ = lean_ctor_get(v_val_3629_, 1);
lean_dec(v_unused_3675_);
v___x_3640_ = v_val_3629_;
v_isShared_3641_ = v_isSharedCheck_3674_;
goto v_resetjp_3639_;
}
else
{
lean_inc(v_cmdState_3638_);
lean_dec(v_val_3629_);
v___x_3640_ = lean_box(0);
v_isShared_3641_ = v_isSharedCheck_3674_;
goto v_resetjp_3639_;
}
v_resetjp_3639_:
{
lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v_resultSnap_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v_elabSnap_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v_termCmd_3653_; lean_object* v___x_3654_; lean_object* v___x_3656_; 
v___x_3642_ = lean_box(0);
v___x_3643_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__3, &l_Lean_Language_Lean_truncateToHeader___closed__3_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__3);
v___x_3644_ = ((lean_object*)(l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__4));
lean_inc_ref(v_cmdState_3638_);
v_resultSnap_3645_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_resultSnap_3645_, 0, v___x_3643_);
lean_ctor_set(v_resultSnap_3645_, 1, v_cmdState_3638_);
lean_ctor_set(v_resultSnap_3645_, 2, v___x_3644_);
v___x_3646_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__3);
v___x_3647_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3642_, v_resultSnap_3645_);
v___x_3648_ = lean_obj_once(&l_Lean_Language_Lean_truncateToHeader___closed__4, &l_Lean_Language_Lean_truncateToHeader___closed__4_once, _init_l_Lean_Language_Lean_truncateToHeader___closed__4);
v___x_3649_ = lean_obj_once(&l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5, &l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5_once, _init_l___private_Lean_Language_Lean_0__Lean_Language_Lean_process_parseCmd___closed__5);
v_elabSnap_3650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_elabSnap_3650_, 0, v___x_3643_);
lean_ctor_set(v_elabSnap_3650_, 1, v___x_3646_);
lean_ctor_set(v_elabSnap_3650_, 2, v___x_3647_);
lean_ctor_set(v_elabSnap_3650_, 3, v___x_3648_);
lean_ctor_set(v_elabSnap_3650_, 4, v___x_3649_);
v___x_3651_ = lean_box(0);
v___x_3652_ = l_Lean_Parser_instInhabitedModuleParserState_default;
v_termCmd_3653_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_termCmd_3653_, 0, v___x_3643_);
lean_ctor_set(v_termCmd_3653_, 1, v___x_3651_);
lean_ctor_set(v_termCmd_3653_, 2, v___x_3652_);
lean_ctor_set(v_termCmd_3653_, 3, v_elabSnap_3650_);
lean_ctor_set(v_termCmd_3653_, 4, v___x_3642_);
v___x_3654_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3642_, v_termCmd_3653_);
if (v_isShared_3641_ == 0)
{
lean_ctor_set(v___x_3640_, 1, v___x_3654_);
v___x_3656_ = v___x_3640_;
goto v_reusejp_3655_;
}
else
{
lean_object* v_reuseFailAlloc_3673_; 
v_reuseFailAlloc_3673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3673_, 0, v_cmdState_3638_);
lean_ctor_set(v_reuseFailAlloc_3673_, 1, v___x_3654_);
v___x_3656_ = v_reuseFailAlloc_3673_;
goto v_reusejp_3655_;
}
v_reusejp_3655_:
{
lean_object* v___x_3658_; 
if (v_isShared_3632_ == 0)
{
lean_ctor_set(v___x_3631_, 0, v___x_3656_);
v___x_3658_ = v___x_3631_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3672_; 
v_reuseFailAlloc_3672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3672_, 0, v___x_3656_);
v___x_3658_ = v_reuseFailAlloc_3672_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
lean_object* v_newProcessed_3660_; 
if (v_isShared_3637_ == 0)
{
lean_ctor_set(v___x_3636_, 2, v___x_3658_);
v_newProcessed_3660_ = v___x_3636_;
goto v_reusejp_3659_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v_toSnapshot_3633_);
lean_ctor_set(v_reuseFailAlloc_3671_, 1, v_metaSnap_3634_);
lean_ctor_set(v_reuseFailAlloc_3671_, 2, v___x_3658_);
v_newProcessed_3660_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3659_;
}
v_reusejp_3659_:
{
lean_object* v___x_3661_; lean_object* v___x_3663_; 
v___x_3661_ = l_Lean_Language_SnapshotTask_finished___redArg(v___x_3642_, v_newProcessed_3660_);
if (v_isShared_3623_ == 0)
{
lean_ctor_set(v___x_3622_, 1, v___x_3661_);
v___x_3663_ = v___x_3622_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3670_; 
v_reuseFailAlloc_3670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3670_, 0, v_parserState_3619_);
lean_ctor_set(v_reuseFailAlloc_3670_, 1, v___x_3661_);
v___x_3663_ = v_reuseFailAlloc_3670_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
lean_object* v___x_3665_; 
if (v_isShared_3614_ == 0)
{
lean_ctor_set(v___x_3613_, 0, v___x_3663_);
v___x_3665_ = v___x_3613_;
goto v_reusejp_3664_;
}
else
{
lean_object* v_reuseFailAlloc_3669_; 
v_reuseFailAlloc_3669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3669_, 0, v___x_3663_);
v___x_3665_ = v_reuseFailAlloc_3669_;
goto v_reusejp_3664_;
}
v_reusejp_3664_:
{
lean_object* v___x_3667_; 
if (v_isShared_3628_ == 0)
{
lean_ctor_set(v___x_3627_, 4, v___x_3665_);
v___x_3667_ = v___x_3627_;
goto v_reusejp_3666_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v_toSnapshot_3615_);
lean_ctor_set(v_reuseFailAlloc_3668_, 1, v_metaSnap_3616_);
lean_ctor_set(v_reuseFailAlloc_3668_, 2, v_ictx_3617_);
lean_ctor_set(v_reuseFailAlloc_3668_, 3, v_stx_3618_);
lean_ctor_set(v_reuseFailAlloc_3668_, 4, v___x_3665_);
v___x_3667_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3666_;
}
v_reusejp_3666_:
{
return v___x_3667_;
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
lean_dec(v_result_x3f_3625_);
lean_dec(v_processed_3624_);
lean_del_object(v___x_3622_);
lean_dec_ref(v_parserState_3619_);
lean_del_object(v___x_3613_);
return v_snap_3609_;
}
}
}
}
else
{
lean_dec(v_result_x3f_3610_);
return v_snap_3609_;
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
