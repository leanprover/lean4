// Lean compiler output
// Module: Lean.Data.Lsp.Ipc
// Imports: public import Lean.Data.Lsp.Communication public import Lean.Data.Lsp.Diagnostics public import Lean.Data.Lsp.Extra import Init.Data.List.Sort.Impl public import Lean.Data.Lsp.LanguageFeatures import Init.While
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
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* lean_stream_of_handle(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_IO_FS_Stream_writeLspMessage(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_instToJsonCallHierarchyOutgoingCallsParams_toJson(lean_object*);
struct lean_results_1 l_Lean_Json_Structured_fromJson_x3f(lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_readLspMessage(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
uint8_t l_Lean_JsonRpc_instBEqRequestID_beq(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_toString(lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonCallHierarchyOutgoingCall_fromJson(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonLeanImport_fromJson(lean_object*);
lean_object* l_Lean_Lsp_instToJsonCallHierarchyIncomingCallsParams_toJson(lean_object*);
lean_object* l_Lean_Lsp_instToJsonLeanPrepareModuleHierarchyParams_toJson(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonRange_fromJson(lean_object*);
lean_object* l_Lean_Lsp_instToJsonLeanModuleHierarchyImportedByParams_toJson(lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonCallHierarchyItem_fromJson(lean_object*);
lean_object* l_Lean_Lsp_instToJsonCallHierarchyPrepareParams_toJson(lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonLeanModule_fromJson(lean_object*);
lean_object* l_Lean_Lsp_instToJsonLeanModuleHierarchyImportsParams_toJson(lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonCallHierarchyIncomingCall_fromJson(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Lsp_instToJsonLeanImport_toJson(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Json_isNull(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_readLspRequestAs___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Lsp_instToJsonWaitForILeansParams_toJson(lean_object*);
lean_object* l_Lean_Lsp_instToJsonWaitForDiagnosticsParams_toJson(lean_object*);
lean_object* l_Lean_Lsp_instToJsonCallHierarchyItem_toJson(lean_object*);
lean_object* l_Lean_Lsp_instToJsonRange_toJson(lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Json_opt___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Lsp_DiagnosticWith_fullRange___redArg(lean_object*);
uint8_t l_Lean_Lsp_instOrdRange_ord(lean_object*, lean_object*);
struct lean_results_1 l_Lean_IO_FS_Stream_writeLspNotification___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_MergeSort_Internal_mergeSortTR_u2082___redArg(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Json_Structured_toJson(lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonPublishDiagnosticsParams_fromJson(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Lsp_Ipc_ipcStdioConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Lsp_Ipc_ipcStdioConfig___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_ipcStdioConfig___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_Ipc_ipcStdioConfig = (const lean_object*)&l_Lean_Lsp_Ipc_ipcStdioConfig___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_stdin(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_stdin___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_stdout(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_stdout___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeNotification___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeNotification___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeNotification(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeNotification___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspNotification___at___00Lean_Lsp_Ipc_shutdown_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspNotification___at___00Lean_Lsp_Ipc_shutdown_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Data.Lsp.Ipc"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Lsp.Ipc.shutdown"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "assertion violation: result.isNull\n      "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__3;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Expected id "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", got id "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\""};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "exit"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__8 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__8_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__9 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_Ipc_shutdown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "shutdown"};
static const lean_object* l_Lean_Lsp_Ipc_shutdown___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_shutdown___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_shutdown(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_shutdown___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readMessage(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readMessage___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readRequestAs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readRequestAs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readRequestAs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readRequestAs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Unexpected result '"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__0_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "'\n"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__1 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__1_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Expected JSON-RPC response, got: '"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__2 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__2_value;
static const lean_closure_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__3 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__3_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "jsonrpc"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__4 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__4_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "2.0"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__5 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__5_value)}};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__6 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__4_value),((lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__6_value)}};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__7 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__7_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "message"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__8 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__8_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__9 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__9_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__11 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__11_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__12 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__12_value;
static const lean_string_object l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "code"};
static const lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__13 = (const lean_object*)&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__13_value;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__14;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__15;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__16;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__18;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__19;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__20;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__22;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__23;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__24;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__26;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__27;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__28;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__30;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__31;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__32;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__34;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__35;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__36;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__38;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__39;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__40;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__42;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__43;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__44;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__46;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__47;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__48;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__50;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__51;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__52;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__54_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__54;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__55_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__55;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__56_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__56;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__58_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__58;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__59_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__59;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__60_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__60;
static lean_once_cell_t l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_waitForExit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_waitForExit___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams(lean_object*);
static const lean_ctor_object l_Lean_Lsp_Ipc_mergePublishDiagnosticsParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Lsp_Ipc_mergePublishDiagnosticsParams___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_mergePublishDiagnosticsParams___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_mergePublishDiagnosticsParams(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "textDocument/publishDiagnostics"};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__0 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__0_value;
static const lean_string_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Waiting for diagnostics failed: "};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__1 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__1_value;
static const lean_string_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Cannot decode publishDiagnostics parameters\n"};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__2 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_Ipc_collectDiagnostics___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "textDocument/waitForDiagnostics"};
static const lean_object* l_Lean_Lsp_Ipc_collectDiagnostics___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_collectDiagnostics___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_collectDiagnostics(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_collectDiagnostics___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Waiting for ILeans failed: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_Ipc_waitForILeans___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "$/lean/waitForILeans"};
static const lean_object* l_Lean_Lsp_Ipc_waitForILeans___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_waitForILeans___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_waitForILeans(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_waitForILeans___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Lsp_Ipc_waitForWatchdogILeans___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Lsp_Ipc_waitForWatchdogILeans___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_waitForWatchdogILeans___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_waitForWatchdogILeans(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_waitForWatchdogILeans___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "item"};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__0_value;
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__12 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__12_value;
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 25, 3, 135, 237, 12, 111, 54)}};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__9 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__9_value;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__10;
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__7 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__7_value;
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "CallHierarchy"};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__4 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__4_value;
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Ipc"};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__3 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__3_value;
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Lsp"};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__2 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__2_value;
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__1_value;
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5_value_aux_0),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5_value_aux_1),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(35, 217, 114, 230, 122, 150, 157, 83)}};
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5_value_aux_2),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__4_value),LEAN_SCALAR_PTR_LITERAL(200, 239, 250, 28, 105, 0, 0, 121)}};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5_value;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__6;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__11;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__13;
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fromRanges"};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__14 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__14_value;
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__14_value),LEAN_SCALAR_PTR_LITERAL(22, 83, 65, 87, 105, 214, 49, 248)}};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__15 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__15_value;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__16;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__17;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__18;
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "children"};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__19 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__19_value;
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__19_value),LEAN_SCALAR_PTR_LITERAL(207, 29, 161, 81, 49, 98, 4, 106)}};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__20 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__20_value;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__21;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__22;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__23;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_Ipc_instFromJsonCallHierarchy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__0(lean_object*);
static const lean_array_object l_Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_Ipc_instToJsonCallHierarchy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_Ipc_instToJsonCallHierarchy___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_instToJsonCallHierarchy___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_Ipc_instToJsonCallHierarchy = (const lean_object*)&l_Lean_Lsp_Ipc_instToJsonCallHierarchy___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "callHierarchy/incomingCalls"};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__0 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__0_value;
static const lean_array_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__1 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__1_value;
static const lean_array_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__2 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__2_value;
static const lean_array_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__3 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "textDocument/prepareCallHierarchy"};
static const lean_object* l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__0_value;
static const lean_array_object l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__1 = (const lean_object*)&l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_expandIncomingCallHierarchy(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "callHierarchy/outgoingCalls"};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___closed__0 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___closed__0_value;
static const lean_array_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___closed__1 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandOutgoingCallHierarchy_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandOutgoingCallHierarchy_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_expandOutgoingCallHierarchy(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_expandOutgoingCallHierarchy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "ModuleHierarchy"};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1_value_aux_0),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(210, 104, 224, 237, 184, 44, 1, 94)}};
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1_value_aux_1),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(35, 217, 114, 230, 122, 150, 157, 83)}};
static const lean_ctor_object l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1_value_aux_2),((lean_object*)&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(16, 116, 164, 77, 111, 32, 93, 177)}};
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__2;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__3;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__4;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__5;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__6;
static lean_once_cell_t l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy = (const lean_object*)&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_Ipc_instToJsonModuleHierarchy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_Ipc_instToJsonModuleHierarchy___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_instToJsonModuleHierarchy___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Lsp_Ipc_instToJsonModuleHierarchy = (const lean_object*)&l_Lean_Lsp_Ipc_instToJsonModuleHierarchy___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "$/lean/moduleHierarchy/imports"};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__0 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__0_value;
static const lean_array_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__1 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "$/lean/prepareModuleHierarchy"};
static const lean_object* l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__0_value;
static const lean_ctor_object l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 2, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__1 = (const lean_object*)&l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_expandModuleHierarchyImports(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_expandModuleHierarchyImports___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "$/lean/moduleHierarchy/importedBy"};
static const lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go___closed__0 = (const lean_object*)&l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_expandModuleHierarchyImportedBy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_expandModuleHierarchyImportedBy___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Lsp_Ipc_runWith___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_Ipc_runWith___redArg___closed__0 = (const lean_object*)&l_Lean_Lsp_Ipc_runWith___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_runWith___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_runWith___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_runWith(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_runWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_stdin(lean_object* v_a_5_){
_start:
{
lean_object* v_stdin_7_; lean_object* v___x_8_; uint8_t v_tag_9_; 
v_stdin_7_ = lean_ctor_get(v_a_5_, 0);
lean_inc(v_stdin_7_);
v___x_8_ = lean_stream_of_handle(v_stdin_7_);
v_tag_9_ = 0;
struct lean_results_1 _res = {v___x_8_, v_tag_9_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_stdin___boxed(lean_object* v_a_10_, lean_object* v_a_11_){
_start:
{
lean_object* v_res_12_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_10_);
v_res_12_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_12_, 0, _res.v0);
}
lean_dec_ref(v_a_10_);
return v_res_12_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_stdout(lean_object* v_a_13_){
_start:
{
lean_object* v_stdout_15_; lean_object* v___x_16_; uint8_t v_tag_17_; 
v_stdout_15_ = lean_ctor_get(v_a_13_, 1);
lean_inc(v_stdout_15_);
v___x_16_ = lean_stream_of_handle(v_stdout_15_);
v_tag_17_ = 0;
struct lean_results_1 _res = {v___x_16_, v_tag_17_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_stdout___boxed(lean_object* v_a_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_a_18_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___redArg(lean_object* v_inst_21_, lean_object* v_r_22_, lean_object* v_a_23_){
_start:
{
lean_object* v___y_25_; uint8_t v___y_26_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_23_);
v___y_25_ = _res.v0;
v___y_26_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspRequest___redArg(v_inst_21_, v___y_25_, v_r_22_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___redArg___boxed(lean_object* v_inst_29_, lean_object* v_r_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___redArg(v_inst_29_, v_r_30_, v_a_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec_ref(v_a_31_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest(lean_object* v_00_u03b1_34_, lean_object* v_inst_35_, lean_object* v_r_36_, lean_object* v_a_37_){
_start:
{
return l_Lean_Lsp_Ipc_writeRequest___redArg(v_inst_35_, v_r_36_, v_a_37_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___boxed(lean_object* v_00_u03b1_41_, lean_object* v_inst_42_, lean_object* v_r_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest(v_00_u03b1_41_, v_inst_42_, v_r_43_, v_a_44_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec_ref(v_a_44_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeNotification___redArg(lean_object* v_inst_47_, lean_object* v_n_48_, lean_object* v_a_49_){
_start:
{
lean_object* v___y_51_; uint8_t v___y_52_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_49_);
v___y_51_ = _res.v0;
v___y_52_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspNotification___redArg(v_inst_47_, v___y_51_, v_n_48_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeNotification___redArg___boxed(lean_object* v_inst_55_, lean_object* v_n_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeNotification___redArg(v_inst_55_, v_n_56_, v_a_57_);
v_res_59_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_59_, 0, _res.v0);
}
lean_dec_ref(v_a_57_);
return v_res_59_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeNotification(lean_object* v_00_u03b1_60_, lean_object* v_inst_61_, lean_object* v_n_62_, lean_object* v_a_63_){
_start:
{
return l_Lean_Lsp_Ipc_writeNotification___redArg(v_inst_61_, v_n_62_, v_a_63_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeNotification___boxed(lean_object* v_00_u03b1_67_, lean_object* v_inst_68_, lean_object* v_n_69_, lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeNotification(v_00_u03b1_67_, v_inst_68_, v_n_69_, v_a_70_);
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
lean_dec_ref(v_a_70_);
return v_res_72_;
}
}
static lean_object* _init_l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1___closed__0(void){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_73_ = l_instInhabitedError;
v___x_74_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_74_, 0, lean_box(0));
lean_closure_set(v___x_74_, 1, lean_box(0));
lean_closure_set(v___x_74_, 2, v___x_73_);
return v___x_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1(lean_object* v_msg_75_, lean_object* v___y_76_){
_start:
{
lean_object* v___x_78_; lean_object* v___f_79_; lean_object* v___x_2711__overap_80_; lean_object* v___x_81_; 
v___x_78_ = lean_obj_once(&l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1___closed__0, &l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1___closed__0_once, _init_l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1___closed__0);
v___f_79_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_79_, 0, v___x_78_);
v___x_2711__overap_80_ = lean_panic_fn_borrowed(v___f_79_, v_msg_75_);
lean_dec_ref(v___f_79_);
lean_inc_ref(v___y_76_);
v___x_81_ = lean_apply_2(v___x_2711__overap_80_, v___y_76_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_81_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_81_);
lean_dec_ref(v___x_81_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1___boxed(lean_object* v_msg_82_, lean_object* v___y_83_, lean_object* v___y_84_){
_start:
{
lean_object* v_res_85_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1(v_msg_82_, v___y_83_);
v_res_85_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_85_, 0, _res.v0);
}
lean_dec_ref(v___y_83_);
return v_res_85_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspNotification___at___00Lean_Lsp_Ipc_shutdown_spec__2(lean_object* v_h_86_, lean_object* v_n_87_){
_start:
{
lean_object* v_method_89_; lean_object* v_param_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_105_; 
v_method_89_ = lean_ctor_get(v_n_87_, 0);
v_param_90_ = lean_ctor_get(v_n_87_, 1);
v_isSharedCheck_105_ = !lean_is_exclusive(v_n_87_);
if (v_isSharedCheck_105_ == 0)
{
v___x_92_ = v_n_87_;
v_isShared_93_ = v_isSharedCheck_105_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_param_90_);
lean_inc(v_method_89_);
lean_dec(v_n_87_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_105_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
lean_object* v___y_95_; lean_object* v___y_101_; uint8_t v___y_102_; 
{
struct lean_results_1 _res = l_Lean_Json_Structured_fromJson_x3f(v_param_90_);
v___y_101_ = _res.v0;
v___y_102_ = _res.v1;
}
if (v___y_102_ == 0)
{
lean_object* v___x_103_; 
lean_dec(v___y_101_);
v___x_103_ = lean_box(0);
v___y_95_ = v___x_103_;
goto v___jp_94_;
}
else
{
lean_object* v___x_104_; 
v___x_104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_104_, 0, v___y_101_);
v___y_95_ = v___x_104_;
goto v___jp_94_;
}
v___jp_94_:
{
lean_object* v___x_97_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set_tag(v___x_92_, 1);
lean_ctor_set(v___x_92_, 1, v___y_95_);
v___x_97_ = v___x_92_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_method_89_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v___y_95_);
v___x_97_ = v_reuseFailAlloc_100_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_86_, v___x_97_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspNotification___at___00Lean_Lsp_Ipc_shutdown_spec__2___boxed(lean_object* v_h_106_, lean_object* v_n_107_, lean_object* v_a_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspNotification___at___00Lean_Lsp_Ipc_shutdown_spec__2(v_h_106_, v_n_107_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
return v_res_109_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_113_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__2));
v___x_114_ = lean_unsigned_to_nat(6u);
v___x_115_ = lean_unsigned_to_nat(57u);
v___x_116_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__1));
v___x_117_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__0));
v___x_118_ = l_mkPanicMessageWithDecl(v___x_117_, v___x_116_, v___x_115_, v___x_114_, v___x_113_);
return v___x_118_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg(lean_object* v_a_127_, lean_object* v___x_128_, lean_object* v_requestNo_129_, lean_object* v_a_130_, lean_object* v___y_131_){
_start:
{
lean_object* v___x_133_; lean_object* v___y_134_; uint8_t v___y_135_; 
v___x_133_ = lean_box(0);
lean_inc_ref(v_a_127_);
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspMessage(v_a_127_);
v___y_134_ = _res.v0;
v___y_135_ = _res.v1;
}
if (v___y_135_ == 0)
{
if (lean_obj_tag(v___y_134_) == 2)
{
lean_object* v_id_136_; lean_object* v_result_137_; uint8_t v___x_138_; 
v_id_136_ = lean_ctor_get(v___y_134_, 0);
lean_inc(v_id_136_);
v_result_137_ = lean_ctor_get(v___y_134_, 1);
lean_inc(v_result_137_);
lean_dec_ref_known(v___y_134_, 2);
v___x_138_ = l_Lean_Json_isNull(v_result_137_);
lean_dec(v_result_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; lean_object* v___y_140_; uint8_t v___y_141_; 
lean_dec(v_id_136_);
v___x_139_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Lsp_Ipc_shutdown_spec__1(v___x_139_, v___y_131_);
v___y_140_ = _res.v0;
v___y_141_ = _res.v1;
}
if (v___y_141_ == 0)
{
if (lean_obj_tag(v___y_140_) == 0)
{
lean_object* v_a_142_; uint8_t v_tag_143_; 
lean_dec_ref(v_a_130_);
lean_dec_ref(v_a_127_);
v_a_142_ = lean_ctor_get(v___y_140_, 0);
lean_inc(v_a_142_);
lean_dec_ref_known(v___y_140_, 1);
v_tag_143_ = 0;
struct lean_results_1 _res = {v_a_142_, v_tag_143_};
return _res;
}
else
{
lean_dec_ref_known(v___y_140_, 1);
goto _start;
}
}
else
{
uint8_t v_tag_146_; 
lean_dec_ref(v_a_130_);
lean_dec_ref(v_a_127_);
v_tag_146_ = 1;
struct lean_results_1 _res = {v___y_140_, v_tag_146_};
return _res;
}
}
else
{
uint8_t v___x_147_; 
lean_dec_ref(v_a_127_);
v___x_147_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_136_, v___x_128_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___y_154_; 
lean_dec_ref(v_a_130_);
v___x_148_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4));
v___x_149_ = l_Nat_reprFast(v_requestNo_129_);
v___x_150_ = lean_string_append(v___x_148_, v___x_149_);
lean_dec_ref(v___x_149_);
v___x_151_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5));
v___x_152_ = lean_string_append(v___x_150_, v___x_151_);
switch(lean_obj_tag(v_id_136_))
{
case 0:
{
lean_object* v_s_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v_s_158_ = lean_ctor_get(v_id_136_, 0);
lean_inc_ref(v_s_158_);
lean_dec_ref_known(v_id_136_, 1);
v___x_159_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_160_ = lean_string_append(v___x_159_, v_s_158_);
lean_dec_ref(v_s_158_);
v___x_161_ = lean_string_append(v___x_160_, v___x_159_);
v___y_154_ = v___x_161_;
goto v___jp_153_;
}
case 1:
{
lean_object* v_n_162_; lean_object* v___x_163_; 
v_n_162_ = lean_ctor_get(v_id_136_, 0);
lean_inc_ref(v_n_162_);
lean_dec_ref_known(v_id_136_, 1);
v___x_163_ = l_Lean_JsonNumber_toString(v_n_162_);
v___y_154_ = v___x_163_;
goto v___jp_153_;
}
case 2:
{
lean_object* v___x_164_; 
v___x_164_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_154_ = v___x_164_;
goto v___jp_153_;
}
default: LEAN_UNREACHABLE();
}
v___jp_153_:
{
lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v_tag_157_; 
v___x_155_ = lean_string_append(v___x_152_, v___y_154_);
lean_dec_ref(v___y_154_);
v___x_156_ = lean_mk_io_user_error(v___x_155_);
v_tag_157_ = 1;
struct lean_results_1 _res = {v___x_156_, v_tag_157_};
return _res;
}
}
else
{
lean_object* v___x_165_; lean_object* v___y_166_; uint8_t v___y_167_; 
lean_dec(v_id_136_);
v___x_165_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__9));
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspNotification___at___00Lean_Lsp_Ipc_shutdown_spec__2(v_a_130_, v___x_165_);
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
if (v___y_167_ == 0)
{
uint8_t v_tag_168_; 
lean_dec(v___y_166_);
v_tag_168_ = 0;
struct lean_results_1 _res = {v___x_133_, v_tag_168_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_166_, v___y_167_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_134_);
goto _start;
}
}
else
{
uint8_t v_tag_171_; 
lean_dec_ref(v_a_130_);
lean_dec_ref(v_a_127_);
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_134_, v_tag_171_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___boxed(lean_object* v_a_172_, lean_object* v___x_173_, lean_object* v_requestNo_174_, lean_object* v_a_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg(v_a_172_, v___x_173_, v_requestNo_174_, v_a_175_, v___y_176_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec_ref(v___y_176_);
lean_dec(v_requestNo_174_);
lean_dec(v___x_173_);
return v_res_178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0(lean_object* v_h_179_, lean_object* v_r_180_){
_start:
{
lean_object* v_id_182_; lean_object* v_method_183_; lean_object* v_param_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_199_; 
v_id_182_ = lean_ctor_get(v_r_180_, 0);
v_method_183_ = lean_ctor_get(v_r_180_, 1);
v_param_184_ = lean_ctor_get(v_r_180_, 2);
v_isSharedCheck_199_ = !lean_is_exclusive(v_r_180_);
if (v_isSharedCheck_199_ == 0)
{
v___x_186_ = v_r_180_;
v_isShared_187_ = v_isSharedCheck_199_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_param_184_);
lean_inc(v_method_183_);
lean_inc(v_id_182_);
lean_dec(v_r_180_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_199_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___y_189_; lean_object* v___y_195_; uint8_t v___y_196_; 
{
struct lean_results_1 _res = l_Lean_Json_Structured_fromJson_x3f(v_param_184_);
v___y_195_ = _res.v0;
v___y_196_ = _res.v1;
}
if (v___y_196_ == 0)
{
lean_object* v___x_197_; 
lean_dec(v___y_195_);
v___x_197_ = lean_box(0);
v___y_189_ = v___x_197_;
goto v___jp_188_;
}
else
{
lean_object* v___x_198_; 
v___x_198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_198_, 0, v___y_195_);
v___y_189_ = v___x_198_;
goto v___jp_188_;
}
v___jp_188_:
{
lean_object* v___x_191_; 
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 2, v___y_189_);
v___x_191_ = v___x_186_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v_id_182_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v_method_183_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v___y_189_);
v___x_191_ = v_reuseFailAlloc_194_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_179_, v___x_191_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0___boxed(lean_object* v_h_200_, lean_object* v_r_201_, lean_object* v_a_202_){
_start:
{
lean_object* v_res_203_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0(v_h_200_, v_r_201_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
return v_res_203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_shutdown(lean_object* v_requestNo_205_, lean_object* v_a_206_){
_start:
{
lean_object* v___y_208_; uint8_t v___y_209_; lean_object* v___y_210_; uint8_t v___y_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___y_217_; uint8_t v___y_218_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_206_);
v___y_208_ = _res.v0;
v___y_209_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_206_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
lean_inc(v_requestNo_205_);
v___x_212_ = l_Lean_JsonNumber_fromNat(v_requestNo_205_);
v___x_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
v___x_214_ = ((lean_object*)(l_Lean_Lsp_Ipc_shutdown___closed__0));
v___x_215_ = lean_box(0);
lean_inc_ref(v___x_213_);
v___x_216_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_216_, 0, v___x_213_);
lean_ctor_set(v___x_216_, 1, v___x_214_);
lean_ctor_set(v___x_216_, 2, v___x_215_);
lean_inc(v___y_210_);
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0(v___y_210_, v___x_216_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
lean_object* v___x_219_; lean_object* v___y_220_; uint8_t v___y_221_; 
lean_dec(v___y_217_);
v___x_219_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg(v___y_208_, v___x_213_, v_requestNo_205_, v___y_210_, v_a_206_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
lean_dec(v_requestNo_205_);
lean_dec_ref_known(v___x_213_, 1);
if (v___y_221_ == 0)
{
uint8_t v_tag_222_; 
lean_dec(v___y_220_);
v_tag_222_ = 0;
struct lean_results_1 _res = {v___x_219_, v_tag_222_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_220_, v___y_221_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_213_, 1);
lean_dec(v___y_210_);
lean_dec(v___y_208_);
lean_dec(v_requestNo_205_);
struct lean_results_1 _res = {v___y_217_, v___y_218_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_shutdown___boxed(lean_object* v_requestNo_223_, lean_object* v_a_224_, lean_object* v_a_225_){
_start:
{
lean_object* v_res_226_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_shutdown(v_requestNo_223_, v_a_224_);
v_res_226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_226_, 0, _res.v0);
}
lean_dec_ref(v_a_224_);
return v_res_226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0_spec__0(lean_object* v_v_227_){
_start:
{
return l_Lean_Json_Structured_fromJson_x3f(v_v_227_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0_spec__0___boxed(lean_object* v_v_230_){
_start:
{
lean_object* v_res_231_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_shutdown_spec__0_spec__0(v_v_230_);
v_res_231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_231_, 0, _res.v0);
}
return v_res_231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3(lean_object* v_a_232_, lean_object* v___x_233_, lean_object* v_requestNo_234_, lean_object* v_a_235_, lean_object* v_inst_236_, lean_object* v_a_237_, lean_object* v___y_238_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg(v_a_232_, v___x_233_, v_requestNo_234_, v_a_235_, v___y_238_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___boxed(lean_object* v_a_242_, lean_object* v___x_243_, lean_object* v_requestNo_244_, lean_object* v_a_245_, lean_object* v_inst_246_, lean_object* v_a_247_, lean_object* v___y_248_, lean_object* v___y_249_){
_start:
{
lean_object* v_res_250_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3(v_a_242_, v___x_243_, v_requestNo_244_, v_a_245_, v_inst_246_, v_a_247_, v___y_248_);
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
lean_dec_ref(v___y_248_);
lean_dec(v_requestNo_244_);
lean_dec(v___x_243_);
return v_res_250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readMessage(lean_object* v_a_251_){
_start:
{
lean_object* v___y_253_; uint8_t v___y_254_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_251_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
return l_Lean_IO_FS_Stream_readLspMessage(v___y_253_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readMessage___boxed(lean_object* v_a_257_, lean_object* v_a_258_){
_start:
{
lean_object* v_res_259_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readMessage(v_a_257_);
v_res_259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_259_, 0, _res.v0);
}
lean_dec_ref(v_a_257_);
return v_res_259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readRequestAs___redArg(lean_object* v_expectedMethod_260_, lean_object* v_inst_261_, lean_object* v_a_262_){
_start:
{
lean_object* v___y_264_; uint8_t v___y_265_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_262_);
v___y_264_ = _res.v0;
v___y_265_ = _res.v1;
}
return l_Lean_IO_FS_Stream_readLspRequestAs___redArg(v___y_264_, v_expectedMethod_260_, v_inst_261_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readRequestAs___redArg___boxed(lean_object* v_expectedMethod_268_, lean_object* v_inst_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_res_272_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readRequestAs___redArg(v_expectedMethod_268_, v_inst_269_, v_a_270_);
v_res_272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_272_, 0, _res.v0);
}
lean_dec_ref(v_a_270_);
return v_res_272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readRequestAs(lean_object* v_expectedMethod_273_, lean_object* v_00_u03b1_274_, lean_object* v_inst_275_, lean_object* v_a_276_){
_start:
{
return l_Lean_Lsp_Ipc_readRequestAs___redArg(v_expectedMethod_273_, v_inst_275_, v_a_276_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readRequestAs___boxed(lean_object* v_expectedMethod_280_, lean_object* v_00_u03b1_281_, lean_object* v_inst_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
lean_object* v_res_285_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readRequestAs(v_expectedMethod_280_, v_00_u03b1_281_, v_inst_282_, v_a_283_);
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
lean_dec_ref(v_a_283_);
return v_res_285_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__14(void){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_303_ = lean_unsigned_to_nat(32700u);
v___x_304_ = lean_nat_to_int(v___x_303_);
return v___x_304_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__15(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_305_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__14, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__14_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__14);
v___x_306_ = lean_int_neg(v___x_305_);
return v___x_306_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__16(void){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_307_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__15, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__15_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__15);
v___x_308_ = l_Lean_JsonNumber_fromInt(v___x_307_);
return v___x_308_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17(void){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_309_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__16, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__16_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__16);
v___x_310_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_310_, 0, v___x_309_);
return v___x_310_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__18(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = lean_unsigned_to_nat(32600u);
v___x_312_ = lean_nat_to_int(v___x_311_);
return v___x_312_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__19(void){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__18, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__18_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__18);
v___x_314_ = lean_int_neg(v___x_313_);
return v___x_314_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__20(void){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_315_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__19, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__19_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__19);
v___x_316_ = l_Lean_JsonNumber_fromInt(v___x_315_);
return v___x_316_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__20, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__20_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__20);
v___x_318_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
return v___x_318_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__22(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = lean_unsigned_to_nat(32601u);
v___x_320_ = lean_nat_to_int(v___x_319_);
return v___x_320_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__23(void){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__22, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__22_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__22);
v___x_322_ = lean_int_neg(v___x_321_);
return v___x_322_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__24(void){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_323_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__23, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__23_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__23);
v___x_324_ = l_Lean_JsonNumber_fromInt(v___x_323_);
return v___x_324_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25(void){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_325_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__24, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__24_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__24);
v___x_326_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
return v___x_326_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__26(void){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_327_ = lean_unsigned_to_nat(32602u);
v___x_328_ = lean_nat_to_int(v___x_327_);
return v___x_328_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__27(void){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__26, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__26_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__26);
v___x_330_ = lean_int_neg(v___x_329_);
return v___x_330_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__28(void){
_start:
{
lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_331_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__27, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__27_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__27);
v___x_332_ = l_Lean_JsonNumber_fromInt(v___x_331_);
return v___x_332_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29(void){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__28, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__28_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__28);
v___x_334_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
return v___x_334_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__30(void){
_start:
{
lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_335_ = lean_unsigned_to_nat(32603u);
v___x_336_ = lean_nat_to_int(v___x_335_);
return v___x_336_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__31(void){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_337_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__30, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__30_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__30);
v___x_338_ = lean_int_neg(v___x_337_);
return v___x_338_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__32(void){
_start:
{
lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_339_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__31, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__31_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__31);
v___x_340_ = l_Lean_JsonNumber_fromInt(v___x_339_);
return v___x_340_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33(void){
_start:
{
lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_341_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__32, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__32_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__32);
v___x_342_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_342_, 0, v___x_341_);
return v___x_342_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__34(void){
_start:
{
lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_343_ = lean_unsigned_to_nat(32002u);
v___x_344_ = lean_nat_to_int(v___x_343_);
return v___x_344_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__35(void){
_start:
{
lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_345_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__34, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__34_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__34);
v___x_346_ = lean_int_neg(v___x_345_);
return v___x_346_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__36(void){
_start:
{
lean_object* v___x_347_; lean_object* v___x_348_; 
v___x_347_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__35, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__35_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__35);
v___x_348_ = l_Lean_JsonNumber_fromInt(v___x_347_);
return v___x_348_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37(void){
_start:
{
lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_349_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__36, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__36_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__36);
v___x_350_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
return v___x_350_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__38(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_351_ = lean_unsigned_to_nat(32001u);
v___x_352_ = lean_nat_to_int(v___x_351_);
return v___x_352_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__39(void){
_start:
{
lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_353_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__38, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__38_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__38);
v___x_354_ = lean_int_neg(v___x_353_);
return v___x_354_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__40(void){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_355_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__39, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__39_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__39);
v___x_356_ = l_Lean_JsonNumber_fromInt(v___x_355_);
return v___x_356_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41(void){
_start:
{
lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_357_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__40, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__40_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__40);
v___x_358_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
return v___x_358_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__42(void){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = lean_unsigned_to_nat(32801u);
v___x_360_ = lean_nat_to_int(v___x_359_);
return v___x_360_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__43(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__42, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__42_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__42);
v___x_362_ = lean_int_neg(v___x_361_);
return v___x_362_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__44(void){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__43, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__43_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__43);
v___x_364_ = l_Lean_JsonNumber_fromInt(v___x_363_);
return v___x_364_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45(void){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_365_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__44, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__44_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__44);
v___x_366_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_366_, 0, v___x_365_);
return v___x_366_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__46(void){
_start:
{
lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_367_ = lean_unsigned_to_nat(32800u);
v___x_368_ = lean_nat_to_int(v___x_367_);
return v___x_368_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__47(void){
_start:
{
lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_369_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__46, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__46_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__46);
v___x_370_ = lean_int_neg(v___x_369_);
return v___x_370_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__48(void){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_371_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__47, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__47_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__47);
v___x_372_ = l_Lean_JsonNumber_fromInt(v___x_371_);
return v___x_372_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__48, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__48_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__48);
v___x_374_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_374_, 0, v___x_373_);
return v___x_374_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__50(void){
_start:
{
lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_375_ = lean_unsigned_to_nat(32900u);
v___x_376_ = lean_nat_to_int(v___x_375_);
return v___x_376_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__51(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__50, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__50_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__50);
v___x_378_ = lean_int_neg(v___x_377_);
return v___x_378_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__52(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__51, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__51_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__51);
v___x_380_ = l_Lean_JsonNumber_fromInt(v___x_379_);
return v___x_380_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53(void){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_381_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__52, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__52_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__52);
v___x_382_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_382_, 0, v___x_381_);
return v___x_382_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__54(void){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = lean_unsigned_to_nat(32901u);
v___x_384_ = lean_nat_to_int(v___x_383_);
return v___x_384_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__55(void){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_385_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__54, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__54_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__54);
v___x_386_ = lean_int_neg(v___x_385_);
return v___x_386_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__56(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__55, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__55_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__55);
v___x_388_ = l_Lean_JsonNumber_fromInt(v___x_387_);
return v___x_388_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57(void){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_389_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__56, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__56_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__56);
v___x_390_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
return v___x_390_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__58(void){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_391_ = lean_unsigned_to_nat(32902u);
v___x_392_ = lean_nat_to_int(v___x_391_);
return v___x_392_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__59(void){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_393_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__58, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__58_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__58);
v___x_394_ = lean_int_neg(v___x_393_);
return v___x_394_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__60(void){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__59, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__59_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__59);
v___x_396_ = l_Lean_JsonNumber_fromInt(v___x_395_);
return v___x_396_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61(void){
_start:
{
lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_397_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__60, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__60_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__60);
v___x_398_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
return v___x_398_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___redArg(lean_object* v_expectedID_399_, lean_object* v_inst_400_, lean_object* v_a_401_){
_start:
{
lean_object* v___y_403_; uint8_t v___y_404_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_401_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
if (v___y_404_ == 0)
{
lean_object* v___y_405_; uint8_t v___y_406_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspMessage(v___y_403_);
v___y_405_ = _res.v0;
v___y_406_ = _res.v1;
}
if (v___y_406_ == 0)
{
lean_object* v___y_408_; lean_object* v___y_409_; 
switch(lean_obj_tag(v___y_405_))
{
case 2:
{
lean_object* v_id_413_; lean_object* v_result_414_; lean_object* v___x_416_; uint8_t v_isShared_417_; uint8_t v_isSharedCheck_454_; 
v_id_413_ = lean_ctor_get(v___y_405_, 0);
v_result_414_ = lean_ctor_get(v___y_405_, 1);
v_isSharedCheck_454_ = !lean_is_exclusive(v___y_405_);
if (v_isSharedCheck_454_ == 0)
{
v___x_416_ = v___y_405_;
v_isShared_417_ = v_isSharedCheck_454_;
goto v_resetjp_415_;
}
else
{
lean_inc(v_result_414_);
lean_inc(v_id_413_);
lean_dec(v___y_405_);
v___x_416_ = lean_box(0);
v_isShared_417_ = v_isSharedCheck_454_;
goto v_resetjp_415_;
}
v_resetjp_415_:
{
uint8_t v___x_418_; 
v___x_418_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_413_, v_expectedID_399_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___y_421_; 
lean_del_object(v___x_416_);
lean_dec(v_result_414_);
lean_dec_ref(v_inst_400_);
v___x_419_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4));
switch(lean_obj_tag(v_expectedID_399_))
{
case 0:
{
lean_object* v_s_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v_s_432_ = lean_ctor_get(v_expectedID_399_, 0);
lean_inc_ref(v_s_432_);
lean_dec_ref_known(v_expectedID_399_, 1);
v___x_433_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_434_ = lean_string_append(v___x_433_, v_s_432_);
lean_dec_ref(v_s_432_);
v___x_435_ = lean_string_append(v___x_434_, v___x_433_);
v___y_421_ = v___x_435_;
goto v___jp_420_;
}
case 1:
{
lean_object* v_n_436_; lean_object* v___x_437_; 
v_n_436_ = lean_ctor_get(v_expectedID_399_, 0);
lean_inc_ref(v_n_436_);
lean_dec_ref_known(v_expectedID_399_, 1);
v___x_437_ = l_Lean_JsonNumber_toString(v_n_436_);
v___y_421_ = v___x_437_;
goto v___jp_420_;
}
case 2:
{
lean_object* v___x_438_; 
v___x_438_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_421_ = v___x_438_;
goto v___jp_420_;
}
default: LEAN_UNREACHABLE();
}
v___jp_420_:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_422_ = lean_string_append(v___x_419_, v___y_421_);
lean_dec_ref(v___y_421_);
v___x_423_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5));
v___x_424_ = lean_string_append(v___x_422_, v___x_423_);
switch(lean_obj_tag(v_id_413_))
{
case 0:
{
lean_object* v_s_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v_s_425_ = lean_ctor_get(v_id_413_, 0);
lean_inc_ref(v_s_425_);
lean_dec_ref_known(v_id_413_, 1);
v___x_426_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_427_ = lean_string_append(v___x_426_, v_s_425_);
lean_dec_ref(v_s_425_);
v___x_428_ = lean_string_append(v___x_427_, v___x_426_);
v___y_408_ = v___x_424_;
v___y_409_ = v___x_428_;
goto v___jp_407_;
}
case 1:
{
lean_object* v_n_429_; lean_object* v___x_430_; 
v_n_429_ = lean_ctor_get(v_id_413_, 0);
lean_inc_ref(v_n_429_);
lean_dec_ref_known(v_id_413_, 1);
v___x_430_ = l_Lean_JsonNumber_toString(v_n_429_);
v___y_408_ = v___x_424_;
v___y_409_ = v___x_430_;
goto v___jp_407_;
}
case 2:
{
lean_object* v___x_431_; 
v___x_431_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_408_ = v___x_424_;
v___y_409_ = v___x_431_;
goto v___jp_407_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_439_; 
lean_dec(v_id_413_);
lean_inc(v_result_414_);
v___x_439_ = lean_apply_1(v_inst_400_, v_result_414_);
if (lean_ptr_tag(v___x_439_) == 0)
{
lean_object* v_a_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; uint8_t v_tag_448_; 
lean_del_object(v___x_416_);
lean_dec(v_expectedID_399_);
v_a_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_a_440_);
lean_dec_ref_known(v___x_439_, 1);
v___x_441_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__0));
v___x_442_ = l_Lean_Json_compress(v_result_414_);
v___x_443_ = lean_string_append(v___x_441_, v___x_442_);
lean_dec_ref(v___x_442_);
v___x_444_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__1));
v___x_445_ = lean_string_append(v___x_443_, v___x_444_);
v___x_446_ = lean_string_append(v___x_445_, v_a_440_);
lean_dec(v_a_440_);
v___x_447_ = lean_mk_io_user_error(v___x_446_);
v_tag_448_ = 1;
struct lean_results_1 _res = {v___x_447_, v_tag_448_};
return _res;
}
else
{
lean_object* v_a_449_; lean_object* v___x_451_; 
lean_dec(v_result_414_);
v_a_449_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_a_449_);
lean_dec_ref_known(v___x_439_, 1);
if (v_isShared_417_ == 0)
{
lean_ctor_set_tag(v___x_416_, 0);
lean_ctor_set(v___x_416_, 1, v_a_449_);
lean_ctor_set(v___x_416_, 0, v_expectedID_399_);
v___x_451_ = v___x_416_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_expectedID_399_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v_a_449_);
v___x_451_ = v_reuseFailAlloc_453_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
uint8_t v_tag_452_; 
v_tag_452_ = 0;
struct lean_results_1 _res = {v___x_451_, v_tag_452_};
return _res;
}
}
}
}
}
case 3:
{
lean_object* v_id_455_; uint8_t v_code_456_; lean_object* v_message_457_; lean_object* v_data_x3f_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___y_463_; lean_object* v___y_464_; lean_object* v___y_465_; lean_object* v___y_466_; lean_object* v___x_489_; lean_object* v___y_491_; 
lean_dec_ref(v_inst_400_);
lean_dec(v_expectedID_399_);
v_id_455_ = lean_ctor_get(v___y_405_, 0);
lean_inc(v_id_455_);
v_code_456_ = lean_ctor_get_uint8(v___y_405_, sizeof(void*)*3);
v_message_457_ = lean_ctor_get(v___y_405_, 1);
lean_inc_ref(v_message_457_);
v_data_x3f_458_ = lean_ctor_get(v___y_405_, 2);
lean_inc(v_data_x3f_458_);
lean_dec_ref_known(v___y_405_, 3);
v___x_459_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__2));
v___x_460_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__3));
v___x_461_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__7));
v___x_489_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__11));
switch(lean_obj_tag(v_id_455_))
{
case 0:
{
lean_object* v_s_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_514_; 
v_s_507_ = lean_ctor_get(v_id_455_, 0);
v_isSharedCheck_514_ = !lean_is_exclusive(v_id_455_);
if (v_isSharedCheck_514_ == 0)
{
v___x_509_ = v_id_455_;
v_isShared_510_ = v_isSharedCheck_514_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_s_507_);
lean_dec(v_id_455_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_514_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_512_; 
if (v_isShared_510_ == 0)
{
lean_ctor_set_tag(v___x_509_, 3);
v___x_512_ = v___x_509_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_s_507_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
v___y_491_ = v___x_512_;
goto v___jp_490_;
}
}
}
case 1:
{
lean_object* v_n_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_522_; 
v_n_515_ = lean_ctor_get(v_id_455_, 0);
v_isSharedCheck_522_ = !lean_is_exclusive(v_id_455_);
if (v_isSharedCheck_522_ == 0)
{
v___x_517_ = v_id_455_;
v_isShared_518_ = v_isSharedCheck_522_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_n_515_);
lean_dec(v_id_455_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_522_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
lean_object* v___x_520_; 
if (v_isShared_518_ == 0)
{
lean_ctor_set_tag(v___x_517_, 2);
v___x_520_ = v___x_517_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v_n_515_);
v___x_520_ = v_reuseFailAlloc_521_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
v___y_491_ = v___x_520_;
goto v___jp_490_;
}
}
}
case 2:
{
lean_object* v___x_523_; 
v___x_523_ = lean_box(0);
v___y_491_ = v___x_523_;
goto v___jp_490_;
}
default: LEAN_UNREACHABLE();
}
v___jp_462_:
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; uint8_t v_tag_488_; 
lean_inc(v___y_466_);
lean_inc_ref(v___y_464_);
v___x_467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_467_, 0, v___y_464_);
lean_ctor_set(v___x_467_, 1, v___y_466_);
v___x_468_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__8));
v___x_469_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_469_, 0, v_message_457_);
v___x_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_470_, 0, v___x_468_);
lean_ctor_set(v___x_470_, 1, v___x_469_);
v___x_471_ = lean_box(0);
v___x_472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_470_);
lean_ctor_set(v___x_472_, 1, v___x_471_);
v___x_473_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_473_, 0, v___x_467_);
lean_ctor_set(v___x_473_, 1, v___x_472_);
v___x_474_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__9));
v___x_475_ = l_Lean_Json_opt___redArg(v___x_460_, v___x_474_, v_data_x3f_458_);
v___x_476_ = l_List_appendTR___redArg(v___x_473_, v___x_475_);
v___x_477_ = l_Lean_Json_mkObj(v___x_476_);
lean_dec(v___x_476_);
lean_inc_ref(v___y_465_);
v___x_478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_478_, 0, v___y_465_);
lean_ctor_set(v___x_478_, 1, v___x_477_);
v___x_479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
lean_ctor_set(v___x_479_, 1, v___x_471_);
v___x_480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_480_, 0, v___y_463_);
lean_ctor_set(v___x_480_, 1, v___x_479_);
v___x_481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_481_, 0, v___x_461_);
lean_ctor_set(v___x_481_, 1, v___x_480_);
v___x_482_ = l_Lean_Json_mkObj(v___x_481_);
lean_dec_ref_known(v___x_481_, 2);
v___x_483_ = l_Lean_Json_compress(v___x_482_);
v___x_484_ = lean_string_append(v___x_459_, v___x_483_);
lean_dec_ref(v___x_483_);
v___x_485_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_486_ = lean_string_append(v___x_484_, v___x_485_);
v___x_487_ = lean_mk_io_user_error(v___x_486_);
v_tag_488_ = 1;
struct lean_results_1 _res = {v___x_487_, v_tag_488_};
return _res;
}
v___jp_490_:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_492_, 0, v___x_489_);
lean_ctor_set(v___x_492_, 1, v___y_491_);
v___x_493_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__12));
v___x_494_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__13));
switch(v_code_456_)
{
case 0:
{
lean_object* v___x_495_; 
v___x_495_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_495_;
goto v___jp_462_;
}
case 1:
{
lean_object* v___x_496_; 
v___x_496_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_496_;
goto v___jp_462_;
}
case 2:
{
lean_object* v___x_497_; 
v___x_497_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_497_;
goto v___jp_462_;
}
case 3:
{
lean_object* v___x_498_; 
v___x_498_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_498_;
goto v___jp_462_;
}
case 4:
{
lean_object* v___x_499_; 
v___x_499_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_499_;
goto v___jp_462_;
}
case 5:
{
lean_object* v___x_500_; 
v___x_500_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_500_;
goto v___jp_462_;
}
case 6:
{
lean_object* v___x_501_; 
v___x_501_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_501_;
goto v___jp_462_;
}
case 7:
{
lean_object* v___x_502_; 
v___x_502_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_502_;
goto v___jp_462_;
}
case 8:
{
lean_object* v___x_503_; 
v___x_503_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_503_;
goto v___jp_462_;
}
case 9:
{
lean_object* v___x_504_; 
v___x_504_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_504_;
goto v___jp_462_;
}
case 10:
{
lean_object* v___x_505_; 
v___x_505_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_505_;
goto v___jp_462_;
}
case 11:
{
lean_object* v___x_506_; 
v___x_506_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61);
v___y_463_ = v___x_492_;
v___y_464_ = v___x_494_;
v___y_465_ = v___x_493_;
v___y_466_ = v___x_506_;
goto v___jp_462_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: 
{
lean_dec(v___y_405_);
goto _start;
}
}
v___jp_407_:
{
lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v_tag_412_; 
v___x_410_ = lean_string_append(v___y_408_, v___y_409_);
lean_dec_ref(v___y_409_);
v___x_411_ = lean_mk_io_user_error(v___x_410_);
v_tag_412_ = 1;
struct lean_results_1 _res = {v___x_411_, v_tag_412_};
return _res;
}
}
else
{
uint8_t v_tag_526_; 
lean_dec_ref(v_inst_400_);
lean_dec(v_expectedID_399_);
v_tag_526_ = 1;
struct lean_results_1 _res = {v___y_405_, v_tag_526_};
return _res;
}
}
else
{
uint8_t v_tag_527_; 
lean_dec_ref(v_inst_400_);
lean_dec(v_expectedID_399_);
v_tag_527_ = 1;
struct lean_results_1 _res = {v___y_403_, v_tag_527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___redArg___boxed(lean_object* v_expectedID_528_, lean_object* v_inst_529_, lean_object* v_a_530_, lean_object* v_a_531_){
_start:
{
lean_object* v_res_532_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___redArg(v_expectedID_528_, v_inst_529_, v_a_530_);
v_res_532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_532_, 0, _res.v0);
}
lean_dec_ref(v_a_530_);
return v_res_532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs(lean_object* v_expectedID_533_, lean_object* v_00_u03b1_534_, lean_object* v_inst_535_, lean_object* v_a_536_){
_start:
{
return l_Lean_Lsp_Ipc_readResponseAs___redArg(v_expectedID_533_, v_inst_535_, v_a_536_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___boxed(lean_object* v_expectedID_540_, lean_object* v_00_u03b1_541_, lean_object* v_inst_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
lean_object* v_res_545_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs(v_expectedID_540_, v_00_u03b1_541_, v_inst_542_, v_a_543_);
v_res_545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_545_, 0, _res.v0);
}
lean_dec_ref(v_a_543_);
return v_res_545_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_waitForExit(lean_object* v_a_546_){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = ((lean_object*)(l_Lean_Lsp_Ipc_ipcStdioConfig));
return l_IO_Process_Child_wait(v___x_548_, v_a_546_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_waitForExit___boxed(lean_object* v_a_551_, lean_object* v_a_552_){
_start:
{
lean_object* v_res_553_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_waitForExit(v_a_551_);
v_res_553_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_553_, 0, _res.v0);
}
lean_dec_ref(v_a_551_);
return v_res_553_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___lam__0(lean_object* v_d1_554_, lean_object* v_d2_555_){
_start:
{
uint8_t v___y_557_; lean_object* v___x_560_; lean_object* v___x_561_; uint8_t v___x_562_; 
v___x_560_ = l_Lean_Lsp_DiagnosticWith_fullRange___redArg(v_d1_554_);
v___x_561_ = l_Lean_Lsp_DiagnosticWith_fullRange___redArg(v_d2_555_);
v___x_562_ = l_Lean_Lsp_instOrdRange_ord(v___x_560_, v___x_561_);
lean_dec_ref(v___x_561_);
lean_dec_ref(v___x_560_);
if (v___x_562_ == 1)
{
lean_object* v_message_563_; lean_object* v_message_564_; uint8_t v___x_565_; 
v_message_563_ = lean_ctor_get(v_d1_554_, 6);
v_message_564_ = lean_ctor_get(v_d2_555_, 6);
v___x_565_ = lean_string_compare(v_message_563_, v_message_564_);
v___y_557_ = v___x_565_;
goto v___jp_556_;
}
else
{
v___y_557_ = v___x_562_;
goto v___jp_556_;
}
v___jp_556_:
{
if (v___y_557_ == 2)
{
uint8_t v___x_558_; 
v___x_558_ = 0;
return v___x_558_;
}
else
{
uint8_t v___x_559_; 
v___x_559_ = 1;
return v___x_559_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___lam__0___boxed(lean_object* v_d1_566_, lean_object* v_d2_567_){
_start:
{
uint8_t v_res_568_; lean_object* v_r_569_; 
v_res_568_ = l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___lam__0(v_d1_566_, v_d2_567_);
lean_dec_ref(v_d2_567_);
lean_dec_ref(v_d1_566_);
v_r_569_ = lean_box(v_res_568_);
return v_r_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams(lean_object* v_p_571_){
_start:
{
lean_object* v_uri_572_; lean_object* v_version_x3f_573_; lean_object* v_isIncremental_x3f_574_; lean_object* v_diagnostics_575_; lean_object* v___x_577_; uint8_t v_isShared_578_; uint8_t v_isSharedCheck_586_; 
v_uri_572_ = lean_ctor_get(v_p_571_, 0);
v_version_x3f_573_ = lean_ctor_get(v_p_571_, 1);
v_isIncremental_x3f_574_ = lean_ctor_get(v_p_571_, 2);
v_diagnostics_575_ = lean_ctor_get(v_p_571_, 3);
v_isSharedCheck_586_ = !lean_is_exclusive(v_p_571_);
if (v_isSharedCheck_586_ == 0)
{
v___x_577_ = v_p_571_;
v_isShared_578_ = v_isSharedCheck_586_;
goto v_resetjp_576_;
}
else
{
lean_inc(v_diagnostics_575_);
lean_inc(v_isIncremental_x3f_574_);
lean_inc(v_version_x3f_573_);
lean_inc(v_uri_572_);
lean_dec(v_p_571_);
v___x_577_ = lean_box(0);
v_isShared_578_ = v_isSharedCheck_586_;
goto v_resetjp_576_;
}
v_resetjp_576_:
{
lean_object* v___f_579_; lean_object* v___x_580_; lean_object* v_sorted_581_; lean_object* v___x_582_; lean_object* v___x_584_; 
v___f_579_ = ((lean_object*)(l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams___closed__0));
v___x_580_ = lean_array_to_list(v_diagnostics_575_);
v_sorted_581_ = l_List_MergeSort_Internal_mergeSortTR_u2082___redArg(v___x_580_, v___f_579_);
v___x_582_ = lean_array_mk(v_sorted_581_);
if (v_isShared_578_ == 0)
{
lean_ctor_set(v___x_577_, 3, v___x_582_);
v___x_584_ = v___x_577_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_uri_572_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_version_x3f_573_);
lean_ctor_set(v_reuseFailAlloc_585_, 2, v_isIncremental_x3f_574_);
lean_ctor_set(v_reuseFailAlloc_585_, 3, v___x_582_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_mergePublishDiagnosticsParams(lean_object* v_prev_x3f_590_, lean_object* v_next_591_){
_start:
{
lean_object* v_uri_592_; lean_object* v_version_x3f_593_; lean_object* v_isIncremental_x3f_594_; lean_object* v_diagnostics_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_618_; 
v_uri_592_ = lean_ctor_get(v_next_591_, 0);
v_version_x3f_593_ = lean_ctor_get(v_next_591_, 1);
v_isIncremental_x3f_594_ = lean_ctor_get(v_next_591_, 2);
v_diagnostics_595_ = lean_ctor_get(v_next_591_, 3);
v_isSharedCheck_618_ = !lean_is_exclusive(v_next_591_);
if (v_isSharedCheck_618_ == 0)
{
v___x_597_ = v_next_591_;
v_isShared_598_ = v_isSharedCheck_618_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_diagnostics_595_);
lean_inc(v_isIncremental_x3f_594_);
lean_inc(v_version_x3f_593_);
lean_inc(v_uri_592_);
lean_dec(v_next_591_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_618_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; lean_object* v_replace_601_; 
v___x_599_ = ((lean_object*)(l_Lean_Lsp_Ipc_mergePublishDiagnosticsParams___closed__0));
lean_inc_ref(v_diagnostics_595_);
lean_inc(v_version_x3f_593_);
lean_inc_ref(v_uri_592_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 2, v___x_599_);
v_replace_601_ = v___x_597_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v_uri_592_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v_version_x3f_593_);
lean_ctor_set(v_reuseFailAlloc_617_, 2, v___x_599_);
lean_ctor_set(v_reuseFailAlloc_617_, 3, v_diagnostics_595_);
v_replace_601_ = v_reuseFailAlloc_617_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
if (lean_obj_tag(v_prev_x3f_590_) == 1)
{
if (!lean_is_scalar(v_isIncremental_x3f_594_))
{
lean_object* v_val_602_; uint8_t v___x_603_; 
v_val_602_ = lean_ctor_get(v_isIncremental_x3f_594_, 0);
lean_inc(v_val_602_);
lean_dec_ref_known(v_isIncremental_x3f_594_, 1);
v___x_603_ = lean_unbox(v_val_602_);
lean_dec(v_val_602_);
if (v___x_603_ == 0)
{
lean_dec_ref_known(v_prev_x3f_590_, 1);
lean_dec_ref(v_diagnostics_595_);
lean_dec(v_version_x3f_593_);
lean_dec_ref(v_uri_592_);
return v_replace_601_;
}
else
{
lean_object* v_val_604_; lean_object* v_diagnostics_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_613_; 
lean_dec_ref(v_replace_601_);
v_val_604_ = lean_ctor_get(v_prev_x3f_590_, 0);
lean_inc(v_val_604_);
lean_dec_ref_known(v_prev_x3f_590_, 1);
v_diagnostics_605_ = lean_ctor_get(v_val_604_, 3);
v_isSharedCheck_613_ = !lean_is_exclusive(v_val_604_);
if (v_isSharedCheck_613_ == 0)
{
lean_object* v_unused_614_; lean_object* v_unused_615_; lean_object* v_unused_616_; 
v_unused_614_ = lean_ctor_get(v_val_604_, 2);
lean_dec(v_unused_614_);
v_unused_615_ = lean_ctor_get(v_val_604_, 1);
lean_dec(v_unused_615_);
v_unused_616_ = lean_ctor_get(v_val_604_, 0);
lean_dec(v_unused_616_);
v___x_607_ = v_val_604_;
v_isShared_608_ = v_isSharedCheck_613_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_diagnostics_605_);
lean_dec(v_val_604_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_613_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_609_ = l_Array_append___redArg(v_diagnostics_605_, v_diagnostics_595_);
lean_dec_ref(v_diagnostics_595_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 3, v___x_609_);
lean_ctor_set(v___x_607_, 2, v___x_599_);
lean_ctor_set(v___x_607_, 1, v_version_x3f_593_);
lean_ctor_set(v___x_607_, 0, v_uri_592_);
v___x_611_ = v___x_607_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_uri_592_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v_version_x3f_593_);
lean_ctor_set(v_reuseFailAlloc_612_, 2, v___x_599_);
lean_ctor_set(v_reuseFailAlloc_612_, 3, v___x_609_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
}
}
else
{
lean_dec_ref_known(v_prev_x3f_590_, 1);
lean_dec_ref(v_diagnostics_595_);
lean_dec(v_version_x3f_593_);
lean_dec_ref(v_uri_592_);
return v_replace_601_;
}
}
else
{
lean_dec_ref(v_diagnostics_595_);
lean_dec(v_isIncremental_x3f_594_);
lean_dec(v_version_x3f_593_);
lean_dec_ref(v_uri_592_);
lean_dec(v_prev_x3f_590_);
return v_replace_601_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop(lean_object* v_waitForDiagnosticsId_622_, lean_object* v_accumulated_x3f_623_, lean_object* v_a_624_){
_start:
{
lean_object* v___y_626_; uint8_t v___y_627_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readMessage(v_a_624_);
v___y_626_ = _res.v0;
v___y_627_ = _res.v1;
}
if (v___y_627_ == 0)
{
switch(lean_obj_tag(v___y_626_))
{
case 2:
{
lean_object* v_id_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_651_; 
v_id_628_ = lean_ctor_get(v___y_626_, 0);
v_isSharedCheck_651_ = !lean_is_exclusive(v___y_626_);
if (v_isSharedCheck_651_ == 0)
{
lean_object* v_unused_652_; 
v_unused_652_ = lean_ctor_get(v___y_626_, 1);
lean_dec(v_unused_652_);
v___x_630_ = v___y_626_;
v_isShared_631_ = v_isSharedCheck_651_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_id_628_);
lean_dec(v___y_626_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_651_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
uint8_t v___x_632_; 
v___x_632_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_628_, v_waitForDiagnosticsId_622_);
lean_dec(v_id_628_);
if (v___x_632_ == 0)
{
lean_del_object(v___x_630_);
goto _start;
}
else
{
if (!lean_is_scalar(v_accumulated_x3f_623_))
{
lean_object* v_val_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_650_; 
v_val_637_ = lean_ctor_get(v_accumulated_x3f_623_, 0);
v_isSharedCheck_650_ = !lean_is_exclusive(v_accumulated_x3f_623_);
if (v_isSharedCheck_650_ == 0)
{
v___x_639_ = v_accumulated_x3f_623_;
v_isShared_640_ = v_isSharedCheck_650_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_val_637_);
lean_dec(v_accumulated_x3f_623_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_650_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_644_; 
v___x_641_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__0));
v___x_642_ = l_Lean_Lsp_Ipc_normalizePublishDiagnosticsParams(v_val_637_);
if (v_isShared_631_ == 0)
{
lean_ctor_set_tag(v___x_630_, 0);
lean_ctor_set(v___x_630_, 1, v___x_642_);
lean_ctor_set(v___x_630_, 0, v___x_641_);
v___x_644_ = v___x_630_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v___x_641_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v___x_642_);
v___x_644_ = v_reuseFailAlloc_649_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
lean_object* v___x_646_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v___x_644_);
v___x_646_ = v___x_639_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_644_);
v___x_646_ = v_reuseFailAlloc_648_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
uint8_t v_tag_647_; 
v_tag_647_ = 0;
struct lean_results_1 _res = {v___x_646_, v_tag_647_};
return _res;
}
}
}
}
else
{
lean_object* v___x_635_; uint8_t v_tag_636_; 
lean_del_object(v___x_630_);
v___x_635_ = lean_box(0);
v_tag_636_ = 0;
struct lean_results_1 _res = {v___x_635_, v_tag_636_};
return _res;
}
}
}
}
case 3:
{
lean_object* v_id_653_; lean_object* v_message_654_; uint8_t v___x_655_; 
v_id_653_ = lean_ctor_get(v___y_626_, 0);
lean_inc(v_id_653_);
v_message_654_ = lean_ctor_get(v___y_626_, 1);
lean_inc_ref(v_message_654_);
lean_dec_ref_known(v___y_626_, 3);
v___x_655_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_653_, v_waitForDiagnosticsId_622_);
lean_dec(v_id_653_);
if (v___x_655_ == 0)
{
lean_dec_ref(v_message_654_);
goto _start;
}
else
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v_tag_661_; 
lean_dec(v_accumulated_x3f_623_);
v___x_658_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__1));
v___x_659_ = lean_string_append(v___x_658_, v_message_654_);
lean_dec_ref(v_message_654_);
v___x_660_ = lean_mk_io_user_error(v___x_659_);
v_tag_661_ = 1;
struct lean_results_1 _res = {v___x_660_, v_tag_661_};
return _res;
}
}
case 1:
{
lean_object* v_method_662_; lean_object* v_params_x3f_663_; lean_object* v___x_664_; uint8_t v___x_665_; 
v_method_662_ = lean_ctor_get(v___y_626_, 0);
lean_inc_ref(v_method_662_);
v_params_x3f_663_ = lean_ctor_get(v___y_626_, 1);
lean_inc(v_params_x3f_663_);
lean_dec_ref_known(v___y_626_, 2);
v___x_664_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__0));
v___x_665_ = lean_string_dec_eq(v_method_662_, v___x_664_);
lean_dec_ref(v_method_662_);
if (v___x_665_ == 0)
{
lean_dec(v_params_x3f_663_);
goto _start;
}
else
{
if (lean_obj_tag(v_params_x3f_663_) == 1)
{
lean_object* v_val_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_685_; 
v_val_668_ = lean_ctor_get(v_params_x3f_663_, 0);
v_isSharedCheck_685_ = !lean_is_exclusive(v_params_x3f_663_);
if (v_isSharedCheck_685_ == 0)
{
v___x_670_ = v_params_x3f_663_;
v_isShared_671_ = v_isSharedCheck_685_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_val_668_);
lean_dec(v_params_x3f_663_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_685_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___x_672_; lean_object* v___y_673_; uint8_t v___y_674_; 
v___x_672_ = l_Lean_Json_Structured_toJson(v_val_668_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonPublishDiagnosticsParams_fromJson(v___x_672_);
v___y_673_ = _res.v0;
v___y_674_ = _res.v1;
}
lean_dec(v___x_672_);
if (v___y_674_ == 0)
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; uint8_t v_tag_678_; 
lean_del_object(v___x_670_);
lean_dec(v_accumulated_x3f_623_);
v___x_675_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___closed__2));
v___x_676_ = lean_string_append(v___x_675_, v___y_673_);
lean_dec(v___y_673_);
v___x_677_ = lean_mk_io_user_error(v___x_676_);
v_tag_678_ = 1;
struct lean_results_1 _res = {v___x_677_, v_tag_678_};
return _res;
}
else
{
lean_object* v___x_679_; lean_object* v___x_681_; 
v___x_679_ = l_Lean_Lsp_Ipc_mergePublishDiagnosticsParams(v_accumulated_x3f_623_, v___y_673_);
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 0, v___x_679_);
v___x_681_ = v___x_670_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v___x_679_);
v___x_681_ = v_reuseFailAlloc_684_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
v_accumulated_x3f_623_ = v___x_681_;
goto _start;
}
}
}
}
else
{
lean_dec(v_params_x3f_663_);
goto _start;
}
}
}
default: 
{
lean_dec(v___y_626_);
goto _start;
}
}
}
else
{
uint8_t v_tag_690_; 
lean_dec(v_accumulated_x3f_623_);
v_tag_690_ = 1;
struct lean_results_1 _res = {v___y_626_, v_tag_690_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop___boxed(lean_object* v_waitForDiagnosticsId_691_, lean_object* v_accumulated_x3f_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop(v_waitForDiagnosticsId_691_, v_accumulated_x3f_692_, v_a_693_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec_ref(v_a_693_);
lean_dec(v_waitForDiagnosticsId_691_);
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0_spec__1(lean_object* v_v_696_){
_start:
{
lean_object* v___x_697_; 
v___x_697_ = l_Lean_Lsp_instToJsonWaitForDiagnosticsParams_toJson(v_v_696_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_697_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0_spec__1___boxed(lean_object* v_v_700_){
_start:
{
lean_object* v_res_701_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0_spec__1(v_v_700_);
v_res_701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_701_, 0, _res.v0);
}
return v_res_701_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0(lean_object* v_h_702_, lean_object* v_r_703_){
_start:
{
lean_object* v_id_705_; lean_object* v_method_706_; lean_object* v_param_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_722_; 
v_id_705_ = lean_ctor_get(v_r_703_, 0);
v_method_706_ = lean_ctor_get(v_r_703_, 1);
v_param_707_ = lean_ctor_get(v_r_703_, 2);
v_isSharedCheck_722_ = !lean_is_exclusive(v_r_703_);
if (v_isSharedCheck_722_ == 0)
{
v___x_709_ = v_r_703_;
v_isShared_710_ = v_isSharedCheck_722_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_param_707_);
lean_inc(v_method_706_);
lean_inc(v_id_705_);
lean_dec(v_r_703_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_722_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___y_712_; lean_object* v___y_718_; uint8_t v___y_719_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0_spec__1(v_param_707_);
v___y_718_ = _res.v0;
v___y_719_ = _res.v1;
}
if (v___y_719_ == 0)
{
lean_object* v___x_720_; 
lean_dec(v___y_718_);
v___x_720_ = lean_box(0);
v___y_712_ = v___x_720_;
goto v___jp_711_;
}
else
{
lean_object* v___x_721_; 
v___x_721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_721_, 0, v___y_718_);
v___y_712_ = v___x_721_;
goto v___jp_711_;
}
v___jp_711_:
{
lean_object* v___x_714_; 
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 2, v___y_712_);
v___x_714_ = v___x_709_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v_id_705_);
lean_ctor_set(v_reuseFailAlloc_717_, 1, v_method_706_);
lean_ctor_set(v_reuseFailAlloc_717_, 2, v___y_712_);
v___x_714_ = v_reuseFailAlloc_717_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_702_, v___x_714_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0___boxed(lean_object* v_h_723_, lean_object* v_r_724_, lean_object* v_a_725_){
_start:
{
lean_object* v_res_726_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0(v_h_723_, v_r_724_);
v_res_726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_726_, 0, _res.v0);
}
return v_res_726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0(lean_object* v_r_727_, lean_object* v_a_728_){
_start:
{
lean_object* v___y_730_; uint8_t v___y_731_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_728_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0_spec__0(v___y_730_, v_r_727_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0___boxed(lean_object* v_r_734_, lean_object* v_a_735_, lean_object* v_a_736_){
_start:
{
lean_object* v_res_737_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0(v_r_734_, v_a_735_);
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
lean_dec_ref(v_a_735_);
return v_res_737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_collectDiagnostics(lean_object* v_waitForDiagnosticsId_739_, lean_object* v_target_740_, lean_object* v_version_741_, lean_object* v_a_742_){
_start:
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___y_747_; uint8_t v___y_748_; 
v___x_744_ = ((lean_object*)(l_Lean_Lsp_Ipc_collectDiagnostics___closed__0));
v___x_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_745_, 0, v_target_740_);
lean_ctor_set(v___x_745_, 1, v_version_741_);
lean_inc(v_waitForDiagnosticsId_739_);
v___x_746_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_746_, 0, v_waitForDiagnosticsId_739_);
lean_ctor_set(v___x_746_, 1, v___x_744_);
lean_ctor_set(v___x_746_, 2, v___x_745_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_collectDiagnostics_spec__0(v___x_746_, v_a_742_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
if (v___y_748_ == 0)
{
lean_object* v___x_749_; lean_object* v___y_750_; uint8_t v___y_751_; 
lean_dec(v___y_747_);
v___x_749_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_collectDiagnostics_loop(v_waitForDiagnosticsId_739_, v___x_749_, v_a_742_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
lean_dec(v_waitForDiagnosticsId_739_);
struct lean_results_1 _res = {v___y_750_, v___y_751_};
return _res;
}
else
{
uint8_t v_tag_752_; 
lean_dec(v_waitForDiagnosticsId_739_);
v_tag_752_ = 1;
struct lean_results_1 _res = {v___y_747_, v_tag_752_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_collectDiagnostics___boxed(lean_object* v_waitForDiagnosticsId_753_, lean_object* v_target_754_, lean_object* v_version_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
lean_object* v_res_758_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_collectDiagnostics(v_waitForDiagnosticsId_753_, v_target_754_, v_version_755_, v_a_756_);
v_res_758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_758_, 0, _res.v0);
}
lean_dec_ref(v_a_756_);
return v_res_758_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0_spec__1(lean_object* v_v_759_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = l_Lean_Lsp_instToJsonWaitForILeansParams_toJson(v_v_759_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_760_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0_spec__1___boxed(lean_object* v_v_763_){
_start:
{
lean_object* v_res_764_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0_spec__1(v_v_763_);
v_res_764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_764_, 0, _res.v0);
}
return v_res_764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0(lean_object* v_h_765_, lean_object* v_r_766_){
_start:
{
lean_object* v_id_768_; lean_object* v_method_769_; lean_object* v_param_770_; lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_785_; 
v_id_768_ = lean_ctor_get(v_r_766_, 0);
v_method_769_ = lean_ctor_get(v_r_766_, 1);
v_param_770_ = lean_ctor_get(v_r_766_, 2);
v_isSharedCheck_785_ = !lean_is_exclusive(v_r_766_);
if (v_isSharedCheck_785_ == 0)
{
v___x_772_ = v_r_766_;
v_isShared_773_ = v_isSharedCheck_785_;
goto v_resetjp_771_;
}
else
{
lean_inc(v_param_770_);
lean_inc(v_method_769_);
lean_inc(v_id_768_);
lean_dec(v_r_766_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_785_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v___y_775_; lean_object* v___y_781_; uint8_t v___y_782_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0_spec__1(v_param_770_);
v___y_781_ = _res.v0;
v___y_782_ = _res.v1;
}
if (v___y_782_ == 0)
{
lean_object* v___x_783_; 
lean_dec(v___y_781_);
v___x_783_ = lean_box(0);
v___y_775_ = v___x_783_;
goto v___jp_774_;
}
else
{
lean_object* v___x_784_; 
v___x_784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_784_, 0, v___y_781_);
v___y_775_ = v___x_784_;
goto v___jp_774_;
}
v___jp_774_:
{
lean_object* v___x_777_; 
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 2, v___y_775_);
v___x_777_ = v___x_772_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_id_768_);
lean_ctor_set(v_reuseFailAlloc_780_, 1, v_method_769_);
lean_ctor_set(v_reuseFailAlloc_780_, 2, v___y_775_);
v___x_777_ = v_reuseFailAlloc_780_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_765_, v___x_777_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0___boxed(lean_object* v_h_786_, lean_object* v_r_787_, lean_object* v_a_788_){
_start:
{
lean_object* v_res_789_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0(v_h_786_, v_r_787_);
v_res_789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_789_, 0, _res.v0);
}
return v_res_789_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0(lean_object* v_r_790_, lean_object* v_a_791_){
_start:
{
lean_object* v___y_793_; uint8_t v___y_794_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_791_);
v___y_793_ = _res.v0;
v___y_794_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0_spec__0(v___y_793_, v_r_790_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0___boxed(lean_object* v_r_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v_res_800_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0(v_r_797_, v_a_798_);
v_res_800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_800_, 0, _res.v0);
}
lean_dec_ref(v_a_798_);
return v_res_800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg(lean_object* v_waitForILeansId_807_, lean_object* v___y_808_){
_start:
{
lean_object* v___y_810_; uint8_t v___y_811_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readMessage(v___y_808_);
v___y_810_ = _res.v0;
v___y_811_ = _res.v1;
}
if (v___y_811_ == 0)
{
switch(lean_obj_tag(v___y_810_))
{
case 2:
{
lean_object* v_id_812_; uint8_t v___x_813_; 
v_id_812_ = lean_ctor_get(v___y_810_, 0);
lean_inc(v_id_812_);
lean_dec_ref_known(v___y_810_, 2);
v___x_813_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_812_, v_waitForILeansId_807_);
lean_dec(v_id_812_);
if (v___x_813_ == 0)
{
goto _start;
}
else
{
lean_object* v___x_816_; uint8_t v_tag_817_; 
v___x_816_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__1));
v_tag_817_ = 0;
struct lean_results_1 _res = {v___x_816_, v_tag_817_};
return _res;
}
}
case 3:
{
lean_object* v_id_818_; lean_object* v_message_819_; uint8_t v___x_820_; 
v_id_818_ = lean_ctor_get(v___y_810_, 0);
lean_inc(v_id_818_);
v_message_819_ = lean_ctor_get(v___y_810_, 1);
lean_inc_ref(v_message_819_);
lean_dec_ref_known(v___y_810_, 3);
v___x_820_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_818_, v_waitForILeansId_807_);
lean_dec(v_id_818_);
if (v___x_820_ == 0)
{
lean_dec_ref(v_message_819_);
goto _start;
}
else
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v_tag_826_; 
v___x_823_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___closed__2));
v___x_824_ = lean_string_append(v___x_823_, v_message_819_);
lean_dec_ref(v_message_819_);
v___x_825_ = lean_mk_io_user_error(v___x_824_);
v_tag_826_ = 1;
struct lean_results_1 _res = {v___x_825_, v_tag_826_};
return _res;
}
}
default: 
{
lean_dec(v___y_810_);
goto _start;
}
}
}
else
{
uint8_t v_tag_829_; 
v_tag_829_ = 1;
struct lean_results_1 _res = {v___y_810_, v_tag_829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg___boxed(lean_object* v_waitForILeansId_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
lean_object* v_res_833_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg(v_waitForILeansId_830_, v___y_831_);
v_res_833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_833_, 0, _res.v0);
}
lean_dec_ref(v___y_831_);
lean_dec(v_waitForILeansId_830_);
return v_res_833_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_waitForILeans(lean_object* v_waitForILeansId_835_, lean_object* v_target_836_, lean_object* v_version_837_, lean_object* v_a_838_){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___y_845_; uint8_t v___y_846_; 
v___x_840_ = ((lean_object*)(l_Lean_Lsp_Ipc_waitForILeans___closed__0));
v___x_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_841_, 0, v_target_836_);
v___x_842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_842_, 0, v_version_837_);
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_841_);
lean_ctor_set(v___x_843_, 1, v___x_842_);
lean_inc(v_waitForILeansId_835_);
v___x_844_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_844_, 0, v_waitForILeansId_835_);
lean_ctor_set(v___x_844_, 1, v___x_840_);
lean_ctor_set(v___x_844_, 2, v___x_843_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0(v___x_844_, v_a_838_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
if (v___y_846_ == 0)
{
lean_object* v___x_847_; lean_object* v___y_848_; uint8_t v___y_849_; 
lean_dec(v___y_845_);
v___x_847_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg(v_waitForILeansId_835_, v_a_838_);
v___y_848_ = _res.v0;
v___y_849_ = _res.v1;
}
lean_dec(v_waitForILeansId_835_);
if (v___y_849_ == 0)
{
lean_object* v_fst_850_; 
v_fst_850_ = lean_ctor_get(v___y_848_, 0);
lean_inc(v_fst_850_);
lean_dec(v___y_848_);
if (!lean_is_scalar(v_fst_850_))
{
lean_object* v_val_852_; uint8_t v_tag_853_; 
v_val_852_ = lean_ctor_get(v_fst_850_, 0);
lean_inc(v_val_852_);
lean_dec_ref_known(v_fst_850_, 1);
v_tag_853_ = 0;
struct lean_results_1 _res = {v_val_852_, v_tag_853_};
return _res;
}
else
{
uint8_t v_tag_851_; 
v_tag_851_ = 0;
struct lean_results_1 _res = {v___x_847_, v_tag_851_};
return _res;
}
}
else
{
uint8_t v_tag_854_; 
v_tag_854_ = 1;
struct lean_results_1 _res = {v___y_848_, v_tag_854_};
return _res;
}
}
else
{
lean_dec(v_waitForILeansId_835_);
struct lean_results_1 _res = {v___y_845_, v___y_846_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_waitForILeans___boxed(lean_object* v_waitForILeansId_855_, lean_object* v_target_856_, lean_object* v_version_857_, lean_object* v_a_858_, lean_object* v_a_859_){
_start:
{
lean_object* v_res_860_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_waitForILeans(v_waitForILeansId_855_, v_target_856_, v_version_857_, v_a_858_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec_ref(v_a_858_);
return v_res_860_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1(lean_object* v_waitForILeansId_861_, lean_object* v_inst_862_, lean_object* v_a_863_, lean_object* v___y_864_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg(v_waitForILeansId_861_, v___y_864_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___boxed(lean_object* v_waitForILeansId_868_, lean_object* v_inst_869_, lean_object* v_a_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
lean_object* v_res_873_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1(v_waitForILeansId_868_, v_inst_869_, v_a_870_, v___y_871_);
v_res_873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_873_, 0, _res.v0);
}
lean_dec_ref(v___y_871_);
lean_dec_ref(v_a_870_);
lean_dec(v_waitForILeansId_868_);
return v_res_873_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_waitForWatchdogILeans(lean_object* v_waitForILeansId_876_, lean_object* v_a_877_){
_start:
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___y_882_; uint8_t v___y_883_; 
v___x_879_ = ((lean_object*)(l_Lean_Lsp_Ipc_waitForILeans___closed__0));
v___x_880_ = ((lean_object*)(l_Lean_Lsp_Ipc_waitForWatchdogILeans___closed__0));
lean_inc(v_waitForILeansId_876_);
v___x_881_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_881_, 0, v_waitForILeansId_876_);
lean_ctor_set(v___x_881_, 1, v___x_879_);
lean_ctor_set(v___x_881_, 2, v___x_880_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_waitForILeans_spec__0(v___x_881_, v_a_877_);
v___y_882_ = _res.v0;
v___y_883_ = _res.v1;
}
if (v___y_883_ == 0)
{
lean_object* v___x_884_; lean_object* v___y_885_; uint8_t v___y_886_; 
lean_dec(v___y_882_);
v___x_884_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_waitForILeans_spec__1___redArg(v_waitForILeansId_876_, v_a_877_);
v___y_885_ = _res.v0;
v___y_886_ = _res.v1;
}
lean_dec(v_waitForILeansId_876_);
if (v___y_886_ == 0)
{
lean_object* v_fst_887_; 
v_fst_887_ = lean_ctor_get(v___y_885_, 0);
lean_inc(v_fst_887_);
lean_dec(v___y_885_);
if (!lean_is_scalar(v_fst_887_))
{
lean_object* v_val_889_; uint8_t v_tag_890_; 
v_val_889_ = lean_ctor_get(v_fst_887_, 0);
lean_inc(v_val_889_);
lean_dec_ref_known(v_fst_887_, 1);
v_tag_890_ = 0;
struct lean_results_1 _res = {v_val_889_, v_tag_890_};
return _res;
}
else
{
uint8_t v_tag_888_; 
v_tag_888_ = 0;
struct lean_results_1 _res = {v___x_884_, v_tag_888_};
return _res;
}
}
else
{
uint8_t v_tag_891_; 
v_tag_891_ = 1;
struct lean_results_1 _res = {v___y_885_, v_tag_891_};
return _res;
}
}
else
{
lean_dec(v_waitForILeansId_876_);
struct lean_results_1 _res = {v___y_882_, v___y_883_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_waitForWatchdogILeans___boxed(lean_object* v_waitForILeansId_892_, lean_object* v_a_893_, lean_object* v_a_894_){
_start:
{
lean_object* v_res_895_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_waitForWatchdogILeans(v_waitForILeansId_892_, v_a_893_);
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
lean_dec_ref(v_a_893_);
return v_res_895_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__0(lean_object* v_j_896_, lean_object* v_k_897_){
_start:
{
lean_object* v___x_898_; lean_object* v___y_899_; uint8_t v___y_900_; 
v___x_898_ = l_Lean_Json_getObjValD(v_j_896_, v_k_897_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonCallHierarchyItem_fromJson(v___x_898_);
v___y_899_ = _res.v0;
v___y_900_ = _res.v1;
}
lean_dec(v___x_898_);
struct lean_results_1 _res = {v___y_899_, v___y_900_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__0___boxed(lean_object* v_j_901_, lean_object* v_k_902_){
_start:
{
lean_object* v_res_903_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__0(v_j_901_, v_k_902_);
v_res_903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_903_, 0, _res.v0);
}
lean_dec_ref(v_k_902_);
lean_dec(v_j_901_);
return v_res_903_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1_spec__2(size_t v_sz_904_, size_t v_i_905_, lean_object* v_bs_906_){
_start:
{
uint8_t v___x_907_; 
v___x_907_ = lean_usize_dec_lt(v_i_905_, v_sz_904_);
if (v___x_907_ == 0)
{
uint8_t v_tag_908_; 
v_tag_908_ = 1;
struct lean_results_1 _res = {v_bs_906_, v_tag_908_};
return _res;
}
else
{
lean_object* v_v_909_; lean_object* v___y_910_; uint8_t v___y_911_; 
v_v_909_ = lean_array_uget_borrowed(v_bs_906_, v_i_905_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonRange_fromJson(v_v_909_);
v___y_910_ = _res.v0;
v___y_911_ = _res.v1;
}
if (v___y_911_ == 0)
{
uint8_t v_tag_912_; 
lean_dec_ref(v_bs_906_);
v_tag_912_ = 0;
struct lean_results_1 _res = {v___y_910_, v_tag_912_};
return _res;
}
else
{
lean_object* v___x_913_; lean_object* v_bs_x27_914_; size_t v___x_915_; size_t v___x_916_; lean_object* v___x_917_; 
v___x_913_ = lean_unsigned_to_nat(0u);
v_bs_x27_914_ = lean_array_uset(v_bs_906_, v_i_905_, v___x_913_);
v___x_915_ = ((size_t)1ULL);
v___x_916_ = lean_usize_add(v_i_905_, v___x_915_);
v___x_917_ = lean_array_uset(v_bs_x27_914_, v_i_905_, v___y_910_);
v_i_905_ = v___x_916_;
v_bs_906_ = v___x_917_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_920_, lean_object* v_i_921_, lean_object* v_bs_922_){
_start:
{
size_t v_sz_boxed_923_; size_t v_i_boxed_924_; lean_object* v_res_925_; 
v_sz_boxed_923_ = lean_unbox_usize(v_sz_920_);
lean_dec(v_sz_920_);
v_i_boxed_924_ = lean_unbox_usize(v_i_921_);
lean_dec(v_i_921_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1_spec__2(v_sz_boxed_923_, v_i_boxed_924_, v_bs_922_);
v_res_925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_925_, 0, _res.v0);
}
return v_res_925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1(lean_object* v_x_927_){
_start:
{
if (lean_obj_tag(v_x_927_) == 4)
{
lean_object* v_elems_928_; size_t v_sz_929_; size_t v___x_930_; 
v_elems_928_ = lean_ctor_get(v_x_927_, 0);
lean_inc_ref(v_elems_928_);
lean_dec_ref_known(v_x_927_, 1);
v_sz_929_ = lean_array_size(v_elems_928_);
v___x_930_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1_spec__2(v_sz_929_, v___x_930_, v_elems_928_);
}
else
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; uint8_t v_tag_939_; 
v___x_933_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0));
v___x_934_ = lean_unsigned_to_nat(80u);
v___x_935_ = l_Lean_Json_pretty(v_x_927_, v___x_934_);
v___x_936_ = lean_string_append(v___x_933_, v___x_935_);
lean_dec_ref(v___x_935_);
v___x_937_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_938_ = lean_string_append(v___x_936_, v___x_937_);
v_tag_939_ = 0;
struct lean_results_1 _res = {v___x_938_, v_tag_939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___boxed(lean_object* v_x_940_){
_start:
{
lean_object* v_res_941_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1(v_x_940_);
v_res_941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_941_, 0, _res.v0);
}
return v_res_941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1(lean_object* v_j_942_, lean_object* v_k_943_){
_start:
{
lean_object* v___x_944_; 
v___x_944_ = l_Lean_Json_getObjValD(v_j_942_, v_k_943_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1(v___x_944_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1___boxed(lean_object* v_j_947_, lean_object* v_k_948_){
_start:
{
lean_object* v_res_949_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1(v_j_947_, v_k_948_);
v_res_949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_949_, 0, _res.v0);
}
lean_dec_ref(v_k_948_);
lean_dec(v_j_947_);
return v_res_949_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__10(void){
_start:
{
uint8_t v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_954_ = 1;
v___x_955_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__9));
v___x_956_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_955_, v___x_954_);
return v___x_956_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__6(void){
_start:
{
uint8_t v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_967_ = 1;
v___x_968_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__5));
v___x_969_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_968_, v___x_967_);
return v___x_969_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8(void){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; 
v___x_970_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__7));
v___x_971_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__6, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__6_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__6);
v___x_972_ = lean_string_append(v___x_971_, v___x_970_);
return v___x_972_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__11(void){
_start:
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
v___x_973_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__10, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__10_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__10);
v___x_974_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8);
v___x_975_ = lean_string_append(v___x_974_, v___x_973_);
return v___x_975_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__13(void){
_start:
{
lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_976_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__12));
v___x_977_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__11, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__11_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__11);
v___x_978_ = lean_string_append(v___x_977_, v___x_976_);
return v___x_978_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__16(void){
_start:
{
uint8_t v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_982_ = 1;
v___x_983_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__15));
v___x_984_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_983_, v___x_982_);
return v___x_984_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__17(void){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_985_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__16, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__16_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__16);
v___x_986_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8);
v___x_987_ = lean_string_append(v___x_986_, v___x_985_);
return v___x_987_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__18(void){
_start:
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_988_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__12));
v___x_989_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__17, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__17_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__17);
v___x_990_ = lean_string_append(v___x_989_, v___x_988_);
return v___x_990_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__21(void){
_start:
{
uint8_t v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_994_ = 1;
v___x_995_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__20));
v___x_996_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_995_, v___x_994_);
return v___x_996_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__22(void){
_start:
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_997_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__21, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__21_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__21);
v___x_998_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__8);
v___x_999_ = lean_string_append(v___x_998_, v___x_997_);
return v___x_999_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__23(void){
_start:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_1000_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__12));
v___x_1001_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__22, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__22_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__22);
v___x_1002_ = lean_string_append(v___x_1001_, v___x_1000_);
return v___x_1002_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson(lean_object* v_json_1003_){
_start:
{
lean_object* v___x_1004_; lean_object* v___y_1005_; uint8_t v___y_1006_; 
v___x_1004_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__0(v_json_1003_, v___x_1004_);
v___y_1005_ = _res.v0;
v___y_1006_ = _res.v1;
}
if (v___y_1006_ == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1008_; uint8_t v_tag_1009_; 
v___x_1007_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__13, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__13_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__13);
v___x_1008_ = lean_string_append(v___x_1007_, v___y_1005_);
lean_dec(v___y_1005_);
v_tag_1009_ = 0;
struct lean_results_1 _res = {v___x_1008_, v_tag_1009_};
return _res;
}
else
{
lean_object* v___x_1010_; lean_object* v___y_1011_; uint8_t v___y_1012_; 
v___x_1010_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__14));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1(v_json_1003_, v___x_1010_);
v___y_1011_ = _res.v0;
v___y_1012_ = _res.v1;
}
if (v___y_1012_ == 0)
{
lean_object* v___x_1013_; lean_object* v___x_1014_; uint8_t v_tag_1015_; 
lean_dec(v___y_1005_);
v___x_1013_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__18, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__18_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__18);
v___x_1014_ = lean_string_append(v___x_1013_, v___y_1011_);
lean_dec(v___y_1011_);
v_tag_1015_ = 0;
struct lean_results_1 _res = {v___x_1014_, v_tag_1015_};
return _res;
}
else
{
lean_object* v___x_1016_; lean_object* v___y_1017_; uint8_t v___y_1018_; 
v___x_1016_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__19));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2(v_json_1003_, v___x_1016_);
v___y_1017_ = _res.v0;
v___y_1018_ = _res.v1;
}
if (v___y_1018_ == 0)
{
lean_object* v___x_1019_; lean_object* v___x_1020_; uint8_t v_tag_1021_; 
lean_dec(v___y_1011_);
lean_dec(v___y_1005_);
v___x_1019_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__23, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__23_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__23);
v___x_1020_ = lean_string_append(v___x_1019_, v___y_1017_);
lean_dec(v___y_1017_);
v_tag_1021_ = 0;
struct lean_results_1 _res = {v___x_1020_, v_tag_1021_};
return _res;
}
else
{
lean_object* v___x_1022_; uint8_t v_tag_1023_; 
v___x_1022_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1022_, 0, v___y_1005_);
lean_ctor_set(v___x_1022_, 1, v___y_1011_);
lean_ctor_set(v___x_1022_, 2, v___y_1017_);
v_tag_1023_ = 1;
struct lean_results_1 _res = {v___x_1022_, v_tag_1023_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3_spec__5(size_t v_sz_1024_, size_t v_i_1025_, lean_object* v_bs_1026_){
_start:
{
uint8_t v___x_1027_; 
v___x_1027_ = lean_usize_dec_lt(v_i_1025_, v_sz_1024_);
if (v___x_1027_ == 0)
{
uint8_t v_tag_1028_; 
v_tag_1028_ = 1;
struct lean_results_1 _res = {v_bs_1026_, v_tag_1028_};
return _res;
}
else
{
lean_object* v_v_1029_; lean_object* v___y_1030_; uint8_t v___y_1031_; 
v_v_1029_ = lean_array_uget_borrowed(v_bs_1026_, v_i_1025_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson(v_v_1029_);
v___y_1030_ = _res.v0;
v___y_1031_ = _res.v1;
}
if (v___y_1031_ == 0)
{
uint8_t v_tag_1032_; 
lean_dec_ref(v_bs_1026_);
v_tag_1032_ = 0;
struct lean_results_1 _res = {v___y_1030_, v_tag_1032_};
return _res;
}
else
{
lean_object* v___x_1033_; lean_object* v_bs_x27_1034_; size_t v___x_1035_; size_t v___x_1036_; lean_object* v___x_1037_; 
v___x_1033_ = lean_unsigned_to_nat(0u);
v_bs_x27_1034_ = lean_array_uset(v_bs_1026_, v_i_1025_, v___x_1033_);
v___x_1035_ = ((size_t)1ULL);
v___x_1036_ = lean_usize_add(v_i_1025_, v___x_1035_);
v___x_1037_ = lean_array_uset(v_bs_x27_1034_, v_i_1025_, v___y_1030_);
v_i_1025_ = v___x_1036_;
v_bs_1026_ = v___x_1037_;
goto _start;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3(lean_object* v_x_1040_){
_start:
{
if (lean_obj_tag(v_x_1040_) == 4)
{
lean_object* v_elems_1041_; size_t v_sz_1042_; size_t v___x_1043_; 
v_elems_1041_ = lean_ctor_get(v_x_1040_, 0);
lean_inc_ref(v_elems_1041_);
lean_dec_ref_known(v_x_1040_, 1);
v_sz_1042_ = lean_array_size(v_elems_1041_);
v___x_1043_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3_spec__5(v_sz_1042_, v___x_1043_, v_elems_1041_);
}
else
{
lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; uint8_t v_tag_1052_; 
v___x_1046_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0));
v___x_1047_ = lean_unsigned_to_nat(80u);
v___x_1048_ = l_Lean_Json_pretty(v_x_1040_, v___x_1047_);
v___x_1049_ = lean_string_append(v___x_1046_, v___x_1048_);
lean_dec_ref(v___x_1048_);
v___x_1050_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_1051_ = lean_string_append(v___x_1049_, v___x_1050_);
v_tag_1052_ = 0;
struct lean_results_1 _res = {v___x_1051_, v_tag_1052_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2(lean_object* v_j_1053_, lean_object* v_k_1054_){
_start:
{
lean_object* v___x_1055_; 
v___x_1055_ = l_Lean_Json_getObjValD(v_j_1053_, v_k_1054_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3(v___x_1055_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2___boxed(lean_object* v_j_1058_, lean_object* v_k_1059_){
_start:
{
lean_object* v_res_1060_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2(v_j_1058_, v_k_1059_);
v_res_1060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1060_, 0, _res.v0);
}
lean_dec_ref(v_k_1059_);
lean_dec(v_j_1058_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3___boxed(lean_object* v_x_1061_){
_start:
{
lean_object* v_res_1062_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3(v_x_1061_);
v_res_1062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1062_, 0, _res.v0);
}
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3_spec__5___boxed(lean_object* v_sz_1063_, lean_object* v_i_1064_, lean_object* v_bs_1065_){
_start:
{
size_t v_sz_boxed_1066_; size_t v_i_boxed_1067_; lean_object* v_res_1068_; 
v_sz_boxed_1066_ = lean_unbox_usize(v_sz_1063_);
lean_dec(v_sz_1063_);
v_i_boxed_1067_ = lean_unbox_usize(v_i_1064_);
lean_dec(v_i_1064_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__2_spec__3_spec__5(v_sz_boxed_1066_, v_i_boxed_1067_, v_bs_1065_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___boxed(lean_object* v_json_1069_){
_start:
{
lean_object* v_res_1070_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson(v_json_1069_);
v_res_1070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1070_, 0, _res.v0);
}
lean_dec(v_json_1069_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__2(lean_object* v_a_1073_, lean_object* v_a_1074_){
_start:
{
if (!lean_is_scalar(v_a_1073_))
{
lean_object* v_head_1076_; lean_object* v_tail_1077_; lean_object* v___x_1078_; 
v_head_1076_ = lean_ctor_get(v_a_1073_, 0);
lean_inc(v_head_1076_);
v_tail_1077_ = lean_ctor_get(v_a_1073_, 1);
lean_inc(v_tail_1077_);
lean_dec_ref_known(v_a_1073_, 2);
v___x_1078_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1074_, v_head_1076_);
v_a_1073_ = v_tail_1077_;
v_a_1074_ = v___x_1078_;
goto _start;
}
else
{
lean_object* v___x_1075_; 
v___x_1075_ = lean_array_to_list(v_a_1074_);
return v___x_1075_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__0_spec__0(size_t v_sz_1080_, size_t v_i_1081_, lean_object* v_bs_1082_){
_start:
{
uint8_t v___x_1083_; 
v___x_1083_ = lean_usize_dec_lt(v_i_1081_, v_sz_1080_);
if (v___x_1083_ == 0)
{
return v_bs_1082_;
}
else
{
lean_object* v_v_1084_; lean_object* v___x_1085_; lean_object* v_bs_x27_1086_; lean_object* v___x_1087_; size_t v___x_1088_; size_t v___x_1089_; lean_object* v___x_1090_; 
v_v_1084_ = lean_array_uget(v_bs_1082_, v_i_1081_);
v___x_1085_ = lean_unsigned_to_nat(0u);
v_bs_x27_1086_ = lean_array_uset(v_bs_1082_, v_i_1081_, v___x_1085_);
v___x_1087_ = l_Lean_Lsp_instToJsonRange_toJson(v_v_1084_);
v___x_1088_ = ((size_t)1ULL);
v___x_1089_ = lean_usize_add(v_i_1081_, v___x_1088_);
v___x_1090_ = lean_array_uset(v_bs_x27_1086_, v_i_1081_, v___x_1087_);
v_i_1081_ = v___x_1089_;
v_bs_1082_ = v___x_1090_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1092_, lean_object* v_i_1093_, lean_object* v_bs_1094_){
_start:
{
size_t v_sz_boxed_1095_; size_t v_i_boxed_1096_; lean_object* v_res_1097_; 
v_sz_boxed_1095_ = lean_unbox_usize(v_sz_1092_);
lean_dec(v_sz_1092_);
v_i_boxed_1096_ = lean_unbox_usize(v_i_1093_);
lean_dec(v_i_1093_);
v_res_1097_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__0_spec__0(v_sz_boxed_1095_, v_i_boxed_1096_, v_bs_1094_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__0(lean_object* v_a_1098_){
_start:
{
size_t v_sz_1099_; size_t v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; 
v_sz_1099_ = lean_array_size(v_a_1098_);
v___x_1100_ = ((size_t)0ULL);
v___x_1101_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__0_spec__0(v_sz_1099_, v___x_1100_, v_a_1098_);
v___x_1102_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1101_);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson(lean_object* v_x_1105_){
_start:
{
lean_object* v_item_1106_; lean_object* v_fromRanges_1107_; lean_object* v_children_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v_item_1106_ = lean_ctor_get(v_x_1105_, 0);
lean_inc_ref(v_item_1106_);
v_fromRanges_1107_ = lean_ctor_get(v_x_1105_, 1);
lean_inc_ref(v_fromRanges_1107_);
v_children_1108_ = lean_ctor_get(v_x_1105_, 2);
lean_inc_ref(v_children_1108_);
lean_dec_ref(v_x_1105_);
v___x_1109_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__0));
v___x_1110_ = l_Lean_Lsp_instToJsonCallHierarchyItem_toJson(v_item_1106_);
v___x_1111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1109_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
v___x_1112_ = lean_box(0);
v___x_1113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1111_);
lean_ctor_set(v___x_1113_, 1, v___x_1112_);
v___x_1114_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__14));
v___x_1115_ = l_Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__0(v_fromRanges_1107_);
v___x_1116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1114_);
lean_ctor_set(v___x_1116_, 1, v___x_1115_);
v___x_1117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1116_);
lean_ctor_set(v___x_1117_, 1, v___x_1112_);
v___x_1118_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__19));
v___x_1119_ = l_Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__1(v_children_1108_);
v___x_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1118_);
lean_ctor_set(v___x_1120_, 1, v___x_1119_);
v___x_1121_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1121_, 0, v___x_1120_);
lean_ctor_set(v___x_1121_, 1, v___x_1112_);
v___x_1122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1122_, 0, v___x_1121_);
lean_ctor_set(v___x_1122_, 1, v___x_1112_);
v___x_1123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1123_, 0, v___x_1117_);
lean_ctor_set(v___x_1123_, 1, v___x_1122_);
v___x_1124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1113_);
lean_ctor_set(v___x_1124_, 1, v___x_1123_);
v___x_1125_ = ((lean_object*)(l_Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson___closed__0));
v___x_1126_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__2(v___x_1124_, v___x_1125_);
v___x_1127_ = l_Lean_Json_mkObj(v___x_1126_);
lean_dec(v___x_1126_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__1_spec__2(size_t v_sz_1128_, size_t v_i_1129_, lean_object* v_bs_1130_){
_start:
{
uint8_t v___x_1131_; 
v___x_1131_ = lean_usize_dec_lt(v_i_1129_, v_sz_1128_);
if (v___x_1131_ == 0)
{
return v_bs_1130_;
}
else
{
lean_object* v_v_1132_; lean_object* v___x_1133_; lean_object* v_bs_x27_1134_; lean_object* v___x_1135_; size_t v___x_1136_; size_t v___x_1137_; lean_object* v___x_1138_; 
v_v_1132_ = lean_array_uget(v_bs_1130_, v_i_1129_);
v___x_1133_ = lean_unsigned_to_nat(0u);
v_bs_x27_1134_ = lean_array_uset(v_bs_1130_, v_i_1129_, v___x_1133_);
v___x_1135_ = l_Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson(v_v_1132_);
v___x_1136_ = ((size_t)1ULL);
v___x_1137_ = lean_usize_add(v_i_1129_, v___x_1136_);
v___x_1138_ = lean_array_uset(v_bs_x27_1134_, v_i_1129_, v___x_1135_);
v_i_1129_ = v___x_1137_;
v_bs_1130_ = v___x_1138_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__1(lean_object* v_a_1140_){
_start:
{
size_t v_sz_1141_; size_t v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; 
v_sz_1141_ = lean_array_size(v_a_1140_);
v___x_1142_ = ((size_t)0ULL);
v___x_1143_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__1_spec__2(v_sz_1141_, v___x_1142_, v_a_1140_);
v___x_1144_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__1_spec__2___boxed(lean_object* v_sz_1145_, lean_object* v_i_1146_, lean_object* v_bs_1147_){
_start:
{
size_t v_sz_boxed_1148_; size_t v_i_boxed_1149_; lean_object* v_res_1150_; 
v_sz_boxed_1148_ = lean_unbox_usize(v_sz_1145_);
lean_dec(v_sz_1145_);
v_i_boxed_1149_ = lean_unbox_usize(v_i_1146_);
lean_dec(v_i_1146_);
v_res_1150_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__1_spec__2(v_sz_boxed_1148_, v_i_boxed_1149_, v_bs_1147_);
return v_res_1150_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4___redArg(lean_object* v_k_1153_, lean_object* v_v_1154_, lean_object* v_t_1155_){
_start:
{
if (!lean_is_scalar(v_t_1155_))
{
lean_object* v_size_1156_; lean_object* v_k_1157_; lean_object* v_v_1158_; lean_object* v_l_1159_; lean_object* v_r_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1422_; 
v_size_1156_ = lean_ctor_get(v_t_1155_, 0);
v_k_1157_ = lean_ctor_get(v_t_1155_, 1);
v_v_1158_ = lean_ctor_get(v_t_1155_, 2);
v_l_1159_ = lean_ctor_get(v_t_1155_, 3);
v_r_1160_ = lean_ctor_get(v_t_1155_, 4);
v_isSharedCheck_1422_ = !lean_is_exclusive(v_t_1155_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1162_ = v_t_1155_;
v_isShared_1163_ = v_isSharedCheck_1422_;
goto v_resetjp_1161_;
}
else
{
lean_inc(v_r_1160_);
lean_inc(v_l_1159_);
lean_inc(v_v_1158_);
lean_inc(v_k_1157_);
lean_inc(v_size_1156_);
lean_dec(v_t_1155_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1422_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
uint8_t v___x_1164_; 
v___x_1164_ = lean_string_compare(v_k_1153_, v_k_1157_);
switch(v___x_1164_)
{
case 0:
{
lean_object* v_impl_1165_; lean_object* v___x_1166_; 
lean_dec(v_size_1156_);
v_impl_1165_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4___redArg(v_k_1153_, v_v_1154_, v_l_1159_);
v___x_1166_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_1160_))
{
lean_object* v_size_1167_; lean_object* v_size_1168_; lean_object* v_k_1169_; lean_object* v_v_1170_; lean_object* v_l_1171_; lean_object* v_r_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; 
v_size_1167_ = lean_ctor_get(v_r_1160_, 0);
v_size_1168_ = lean_ctor_get(v_impl_1165_, 0);
v_k_1169_ = lean_ctor_get(v_impl_1165_, 1);
v_v_1170_ = lean_ctor_get(v_impl_1165_, 2);
v_l_1171_ = lean_ctor_get(v_impl_1165_, 3);
v_r_1172_ = lean_ctor_get(v_impl_1165_, 4);
lean_inc(v_r_1172_);
v___x_1173_ = lean_unsigned_to_nat(3u);
v___x_1174_ = lean_nat_mul(v___x_1173_, v_size_1167_);
v___x_1175_ = lean_nat_dec_lt(v___x_1174_, v_size_1168_);
lean_dec(v___x_1174_);
if (v___x_1175_ == 0)
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1179_; 
lean_dec(v_r_1172_);
v___x_1176_ = lean_nat_add(v___x_1166_, v_size_1168_);
v___x_1177_ = lean_nat_add(v___x_1176_, v_size_1167_);
lean_dec(v___x_1176_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 3, v_impl_1165_);
lean_ctor_set(v___x_1162_, 0, v___x_1177_);
v___x_1179_ = v___x_1162_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v___x_1177_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1180_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1180_, 3, v_impl_1165_);
lean_ctor_set(v_reuseFailAlloc_1180_, 4, v_r_1160_);
v___x_1179_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
return v___x_1179_;
}
}
else
{
lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1237_; 
lean_inc(v_l_1171_);
lean_inc(v_v_1170_);
lean_inc(v_k_1169_);
lean_inc(v_size_1168_);
v_isSharedCheck_1237_ = !lean_is_exclusive(v_impl_1165_);
if (v_isSharedCheck_1237_ == 0)
{
lean_object* v_unused_1238_; lean_object* v_unused_1239_; lean_object* v_unused_1240_; lean_object* v_unused_1241_; lean_object* v_unused_1242_; 
v_unused_1238_ = lean_ctor_get(v_impl_1165_, 4);
lean_dec(v_unused_1238_);
v_unused_1239_ = lean_ctor_get(v_impl_1165_, 3);
lean_dec(v_unused_1239_);
v_unused_1240_ = lean_ctor_get(v_impl_1165_, 2);
lean_dec(v_unused_1240_);
v_unused_1241_ = lean_ctor_get(v_impl_1165_, 1);
lean_dec(v_unused_1241_);
v_unused_1242_ = lean_ctor_get(v_impl_1165_, 0);
lean_dec(v_unused_1242_);
v___x_1182_ = v_impl_1165_;
v_isShared_1183_ = v_isSharedCheck_1237_;
goto v_resetjp_1181_;
}
else
{
lean_dec(v_impl_1165_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1237_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v_size_1184_; lean_object* v_size_1185_; lean_object* v_k_1186_; lean_object* v_v_1187_; lean_object* v_l_1188_; lean_object* v_r_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; uint8_t v___x_1192_; 
v_size_1184_ = lean_ctor_get(v_l_1171_, 0);
v_size_1185_ = lean_ctor_get(v_r_1172_, 0);
v_k_1186_ = lean_ctor_get(v_r_1172_, 1);
v_v_1187_ = lean_ctor_get(v_r_1172_, 2);
v_l_1188_ = lean_ctor_get(v_r_1172_, 3);
v_r_1189_ = lean_ctor_get(v_r_1172_, 4);
v___x_1190_ = lean_unsigned_to_nat(2u);
v___x_1191_ = lean_nat_mul(v___x_1190_, v_size_1184_);
v___x_1192_ = lean_nat_dec_lt(v_size_1185_, v___x_1191_);
lean_dec(v___x_1191_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1221_; 
lean_inc(v_r_1189_);
lean_inc(v_l_1188_);
lean_inc(v_v_1187_);
lean_inc(v_k_1186_);
v_isSharedCheck_1221_ = !lean_is_exclusive(v_r_1172_);
if (v_isSharedCheck_1221_ == 0)
{
lean_object* v_unused_1222_; lean_object* v_unused_1223_; lean_object* v_unused_1224_; lean_object* v_unused_1225_; lean_object* v_unused_1226_; 
v_unused_1222_ = lean_ctor_get(v_r_1172_, 4);
lean_dec(v_unused_1222_);
v_unused_1223_ = lean_ctor_get(v_r_1172_, 3);
lean_dec(v_unused_1223_);
v_unused_1224_ = lean_ctor_get(v_r_1172_, 2);
lean_dec(v_unused_1224_);
v_unused_1225_ = lean_ctor_get(v_r_1172_, 1);
lean_dec(v_unused_1225_);
v_unused_1226_ = lean_ctor_get(v_r_1172_, 0);
lean_dec(v_unused_1226_);
v___x_1194_ = v_r_1172_;
v_isShared_1195_ = v_isSharedCheck_1221_;
goto v_resetjp_1193_;
}
else
{
lean_dec(v_r_1172_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1221_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___y_1199_; lean_object* v___y_1200_; lean_object* v___y_1201_; lean_object* v___x_1209_; lean_object* v___y_1211_; 
v___x_1196_ = lean_nat_add(v___x_1166_, v_size_1168_);
lean_dec(v_size_1168_);
v___x_1197_ = lean_nat_add(v___x_1196_, v_size_1167_);
lean_dec(v___x_1196_);
v___x_1209_ = lean_nat_add(v___x_1166_, v_size_1184_);
if (!lean_is_scalar(v_l_1188_))
{
lean_object* v_size_1219_; 
v_size_1219_ = lean_ctor_get(v_l_1188_, 0);
lean_inc(v_size_1219_);
v___y_1211_ = v_size_1219_;
goto v___jp_1210_;
}
else
{
lean_object* v___x_1220_; 
v___x_1220_ = lean_unsigned_to_nat(0u);
v___y_1211_ = v___x_1220_;
goto v___jp_1210_;
}
v___jp_1198_:
{
lean_object* v___x_1202_; lean_object* v___x_1204_; 
v___x_1202_ = lean_nat_add(v___y_1199_, v___y_1201_);
lean_dec(v___y_1201_);
lean_dec(v___y_1199_);
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 4, v_r_1160_);
lean_ctor_set(v___x_1194_, 3, v_r_1189_);
lean_ctor_set(v___x_1194_, 2, v_v_1158_);
lean_ctor_set(v___x_1194_, 1, v_k_1157_);
lean_ctor_set(v___x_1194_, 0, v___x_1202_);
v___x_1204_ = v___x_1194_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1208_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1208_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1208_, 3, v_r_1189_);
lean_ctor_set(v_reuseFailAlloc_1208_, 4, v_r_1160_);
v___x_1204_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
lean_object* v___x_1206_; 
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 4, v___x_1204_);
lean_ctor_set(v___x_1182_, 3, v___y_1200_);
lean_ctor_set(v___x_1182_, 2, v_v_1187_);
lean_ctor_set(v___x_1182_, 1, v_k_1186_);
lean_ctor_set(v___x_1182_, 0, v___x_1197_);
v___x_1206_ = v___x_1182_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v___x_1197_);
lean_ctor_set(v_reuseFailAlloc_1207_, 1, v_k_1186_);
lean_ctor_set(v_reuseFailAlloc_1207_, 2, v_v_1187_);
lean_ctor_set(v_reuseFailAlloc_1207_, 3, v___y_1200_);
lean_ctor_set(v_reuseFailAlloc_1207_, 4, v___x_1204_);
v___x_1206_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
return v___x_1206_;
}
}
}
v___jp_1210_:
{
lean_object* v___x_1212_; lean_object* v___x_1214_; 
v___x_1212_ = lean_nat_add(v___x_1209_, v___y_1211_);
lean_dec(v___y_1211_);
lean_dec(v___x_1209_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v_l_1188_);
lean_ctor_set(v___x_1162_, 3, v_l_1171_);
lean_ctor_set(v___x_1162_, 2, v_v_1170_);
lean_ctor_set(v___x_1162_, 1, v_k_1169_);
lean_ctor_set(v___x_1162_, 0, v___x_1212_);
v___x_1214_ = v___x_1162_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v___x_1212_);
lean_ctor_set(v_reuseFailAlloc_1218_, 1, v_k_1169_);
lean_ctor_set(v_reuseFailAlloc_1218_, 2, v_v_1170_);
lean_ctor_set(v_reuseFailAlloc_1218_, 3, v_l_1171_);
lean_ctor_set(v_reuseFailAlloc_1218_, 4, v_l_1188_);
v___x_1214_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
lean_object* v___x_1215_; 
v___x_1215_ = lean_nat_add(v___x_1166_, v_size_1167_);
if (!lean_is_scalar(v_r_1189_))
{
lean_object* v_size_1216_; 
v_size_1216_ = lean_ctor_get(v_r_1189_, 0);
lean_inc(v_size_1216_);
v___y_1199_ = v___x_1215_;
v___y_1200_ = v___x_1214_;
v___y_1201_ = v_size_1216_;
goto v___jp_1198_;
}
else
{
lean_object* v___x_1217_; 
v___x_1217_ = lean_unsigned_to_nat(0u);
v___y_1199_ = v___x_1215_;
v___y_1200_ = v___x_1214_;
v___y_1201_ = v___x_1217_;
goto v___jp_1198_;
}
}
}
}
}
else
{
lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1232_; 
v___x_1227_ = lean_nat_add(v___x_1166_, v_size_1168_);
lean_dec(v_size_1168_);
v___x_1228_ = lean_nat_add(v___x_1227_, v_size_1167_);
lean_dec(v___x_1227_);
v___x_1229_ = lean_nat_add(v___x_1166_, v_size_1167_);
v___x_1230_ = lean_nat_add(v___x_1229_, v_size_1185_);
lean_dec(v___x_1229_);
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 4, v_r_1160_);
lean_ctor_set(v___x_1182_, 3, v_r_1172_);
lean_ctor_set(v___x_1182_, 2, v_v_1158_);
lean_ctor_set(v___x_1182_, 1, v_k_1157_);
lean_ctor_set(v___x_1182_, 0, v___x_1230_);
v___x_1232_ = v___x_1182_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___x_1230_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1236_, 3, v_r_1172_);
lean_ctor_set(v_reuseFailAlloc_1236_, 4, v_r_1160_);
v___x_1232_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_object* v___x_1234_; 
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v___x_1232_);
lean_ctor_set(v___x_1162_, 3, v_l_1171_);
lean_ctor_set(v___x_1162_, 2, v_v_1170_);
lean_ctor_set(v___x_1162_, 1, v_k_1169_);
lean_ctor_set(v___x_1162_, 0, v___x_1228_);
v___x_1234_ = v___x_1162_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1228_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_k_1169_);
lean_ctor_set(v_reuseFailAlloc_1235_, 2, v_v_1170_);
lean_ctor_set(v_reuseFailAlloc_1235_, 3, v_l_1171_);
lean_ctor_set(v_reuseFailAlloc_1235_, 4, v___x_1232_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
}
}
}
}
else
{
lean_object* v_l_1243_; 
v_l_1243_ = lean_ctor_get(v_impl_1165_, 3);
if (!lean_is_scalar(v_l_1243_))
{
lean_object* v_r_1244_; lean_object* v_k_1245_; lean_object* v_v_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1257_; 
lean_inc_ref(v_l_1243_);
v_r_1244_ = lean_ctor_get(v_impl_1165_, 4);
v_k_1245_ = lean_ctor_get(v_impl_1165_, 1);
v_v_1246_ = lean_ctor_get(v_impl_1165_, 2);
v_isSharedCheck_1257_ = !lean_is_exclusive(v_impl_1165_);
if (v_isSharedCheck_1257_ == 0)
{
lean_object* v_unused_1258_; lean_object* v_unused_1259_; 
v_unused_1258_ = lean_ctor_get(v_impl_1165_, 3);
lean_dec(v_unused_1258_);
v_unused_1259_ = lean_ctor_get(v_impl_1165_, 0);
lean_dec(v_unused_1259_);
v___x_1248_ = v_impl_1165_;
v_isShared_1249_ = v_isSharedCheck_1257_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_r_1244_);
lean_inc(v_v_1246_);
lean_inc(v_k_1245_);
lean_dec(v_impl_1165_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1257_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v___x_1250_; lean_object* v___x_1252_; 
v___x_1250_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1244_);
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 3, v_r_1244_);
lean_ctor_set(v___x_1248_, 2, v_v_1158_);
lean_ctor_set(v___x_1248_, 1, v_k_1157_);
lean_ctor_set(v___x_1248_, 0, v___x_1166_);
v___x_1252_ = v___x_1248_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v___x_1166_);
lean_ctor_set(v_reuseFailAlloc_1256_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1256_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1256_, 3, v_r_1244_);
lean_ctor_set(v_reuseFailAlloc_1256_, 4, v_r_1244_);
v___x_1252_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
lean_object* v___x_1254_; 
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v___x_1252_);
lean_ctor_set(v___x_1162_, 3, v_l_1243_);
lean_ctor_set(v___x_1162_, 2, v_v_1246_);
lean_ctor_set(v___x_1162_, 1, v_k_1245_);
lean_ctor_set(v___x_1162_, 0, v___x_1250_);
v___x_1254_ = v___x_1162_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v___x_1250_);
lean_ctor_set(v_reuseFailAlloc_1255_, 1, v_k_1245_);
lean_ctor_set(v_reuseFailAlloc_1255_, 2, v_v_1246_);
lean_ctor_set(v_reuseFailAlloc_1255_, 3, v_l_1243_);
lean_ctor_set(v_reuseFailAlloc_1255_, 4, v___x_1252_);
v___x_1254_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
return v___x_1254_;
}
}
}
}
else
{
lean_object* v_r_1260_; 
v_r_1260_ = lean_ctor_get(v_impl_1165_, 4);
lean_inc(v_r_1260_);
if (!lean_is_scalar(v_r_1260_))
{
lean_object* v_k_1261_; lean_object* v_v_1262_; lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1285_; 
lean_inc(v_l_1243_);
v_k_1261_ = lean_ctor_get(v_impl_1165_, 1);
v_v_1262_ = lean_ctor_get(v_impl_1165_, 2);
v_isSharedCheck_1285_ = !lean_is_exclusive(v_impl_1165_);
if (v_isSharedCheck_1285_ == 0)
{
lean_object* v_unused_1286_; lean_object* v_unused_1287_; lean_object* v_unused_1288_; 
v_unused_1286_ = lean_ctor_get(v_impl_1165_, 4);
lean_dec(v_unused_1286_);
v_unused_1287_ = lean_ctor_get(v_impl_1165_, 3);
lean_dec(v_unused_1287_);
v_unused_1288_ = lean_ctor_get(v_impl_1165_, 0);
lean_dec(v_unused_1288_);
v___x_1264_ = v_impl_1165_;
v_isShared_1265_ = v_isSharedCheck_1285_;
goto v_resetjp_1263_;
}
else
{
lean_inc(v_v_1262_);
lean_inc(v_k_1261_);
lean_dec(v_impl_1165_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1285_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v_k_1266_; lean_object* v_v_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1281_; 
v_k_1266_ = lean_ctor_get(v_r_1260_, 1);
v_v_1267_ = lean_ctor_get(v_r_1260_, 2);
v_isSharedCheck_1281_ = !lean_is_exclusive(v_r_1260_);
if (v_isSharedCheck_1281_ == 0)
{
lean_object* v_unused_1282_; lean_object* v_unused_1283_; lean_object* v_unused_1284_; 
v_unused_1282_ = lean_ctor_get(v_r_1260_, 4);
lean_dec(v_unused_1282_);
v_unused_1283_ = lean_ctor_get(v_r_1260_, 3);
lean_dec(v_unused_1283_);
v_unused_1284_ = lean_ctor_get(v_r_1260_, 0);
lean_dec(v_unused_1284_);
v___x_1269_ = v_r_1260_;
v_isShared_1270_ = v_isSharedCheck_1281_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_v_1267_);
lean_inc(v_k_1266_);
lean_dec(v_r_1260_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1281_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1271_; lean_object* v___x_1273_; 
v___x_1271_ = lean_unsigned_to_nat(3u);
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 4, v_l_1243_);
lean_ctor_set(v___x_1269_, 3, v_l_1243_);
lean_ctor_set(v___x_1269_, 2, v_v_1262_);
lean_ctor_set(v___x_1269_, 1, v_k_1261_);
lean_ctor_set(v___x_1269_, 0, v___x_1166_);
v___x_1273_ = v___x_1269_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v___x_1166_);
lean_ctor_set(v_reuseFailAlloc_1280_, 1, v_k_1261_);
lean_ctor_set(v_reuseFailAlloc_1280_, 2, v_v_1262_);
lean_ctor_set(v_reuseFailAlloc_1280_, 3, v_l_1243_);
lean_ctor_set(v_reuseFailAlloc_1280_, 4, v_l_1243_);
v___x_1273_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
lean_object* v___x_1275_; 
if (v_isShared_1265_ == 0)
{
lean_ctor_set(v___x_1264_, 4, v_l_1243_);
lean_ctor_set(v___x_1264_, 2, v_v_1158_);
lean_ctor_set(v___x_1264_, 1, v_k_1157_);
lean_ctor_set(v___x_1264_, 0, v___x_1166_);
v___x_1275_ = v___x_1264_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v___x_1166_);
lean_ctor_set(v_reuseFailAlloc_1279_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1279_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1279_, 3, v_l_1243_);
lean_ctor_set(v_reuseFailAlloc_1279_, 4, v_l_1243_);
v___x_1275_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
lean_object* v___x_1277_; 
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v___x_1275_);
lean_ctor_set(v___x_1162_, 3, v___x_1273_);
lean_ctor_set(v___x_1162_, 2, v_v_1267_);
lean_ctor_set(v___x_1162_, 1, v_k_1266_);
lean_ctor_set(v___x_1162_, 0, v___x_1271_);
v___x_1277_ = v___x_1162_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v___x_1271_);
lean_ctor_set(v_reuseFailAlloc_1278_, 1, v_k_1266_);
lean_ctor_set(v_reuseFailAlloc_1278_, 2, v_v_1267_);
lean_ctor_set(v_reuseFailAlloc_1278_, 3, v___x_1273_);
lean_ctor_set(v_reuseFailAlloc_1278_, 4, v___x_1275_);
v___x_1277_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
return v___x_1277_;
}
}
}
}
}
}
else
{
lean_object* v___x_1289_; lean_object* v___x_1291_; 
v___x_1289_ = lean_unsigned_to_nat(2u);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v_r_1260_);
lean_ctor_set(v___x_1162_, 3, v_impl_1165_);
lean_ctor_set(v___x_1162_, 0, v___x_1289_);
v___x_1291_ = v___x_1162_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v___x_1289_);
lean_ctor_set(v_reuseFailAlloc_1292_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1292_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1292_, 3, v_impl_1165_);
lean_ctor_set(v_reuseFailAlloc_1292_, 4, v_r_1260_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
return v___x_1291_;
}
}
}
}
}
case 1:
{
lean_object* v___x_1294_; 
lean_dec(v_v_1158_);
lean_dec(v_k_1157_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 2, v_v_1154_);
lean_ctor_set(v___x_1162_, 1, v_k_1153_);
v___x_1294_ = v___x_1162_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v_size_1156_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v_k_1153_);
lean_ctor_set(v_reuseFailAlloc_1295_, 2, v_v_1154_);
lean_ctor_set(v_reuseFailAlloc_1295_, 3, v_l_1159_);
lean_ctor_set(v_reuseFailAlloc_1295_, 4, v_r_1160_);
v___x_1294_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
return v___x_1294_;
}
}
case 2:
{
lean_object* v_impl_1296_; lean_object* v___x_1297_; 
lean_dec(v_size_1156_);
v_impl_1296_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4___redArg(v_k_1153_, v_v_1154_, v_r_1160_);
v___x_1297_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_1159_))
{
lean_object* v_size_1298_; lean_object* v_size_1299_; lean_object* v_k_1300_; lean_object* v_v_1301_; lean_object* v_l_1302_; lean_object* v_r_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; uint8_t v___x_1306_; 
v_size_1298_ = lean_ctor_get(v_l_1159_, 0);
v_size_1299_ = lean_ctor_get(v_impl_1296_, 0);
v_k_1300_ = lean_ctor_get(v_impl_1296_, 1);
v_v_1301_ = lean_ctor_get(v_impl_1296_, 2);
v_l_1302_ = lean_ctor_get(v_impl_1296_, 3);
lean_inc(v_l_1302_);
v_r_1303_ = lean_ctor_get(v_impl_1296_, 4);
v___x_1304_ = lean_unsigned_to_nat(3u);
v___x_1305_ = lean_nat_mul(v___x_1304_, v_size_1298_);
v___x_1306_ = lean_nat_dec_lt(v___x_1305_, v_size_1299_);
lean_dec(v___x_1305_);
if (v___x_1306_ == 0)
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1310_; 
lean_dec(v_l_1302_);
v___x_1307_ = lean_nat_add(v___x_1297_, v_size_1298_);
v___x_1308_ = lean_nat_add(v___x_1307_, v_size_1299_);
lean_dec(v___x_1307_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v_impl_1296_);
lean_ctor_set(v___x_1162_, 0, v___x_1308_);
v___x_1310_ = v___x_1162_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v___x_1308_);
lean_ctor_set(v_reuseFailAlloc_1311_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1311_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1311_, 3, v_l_1159_);
lean_ctor_set(v_reuseFailAlloc_1311_, 4, v_impl_1296_);
v___x_1310_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
return v___x_1310_;
}
}
else
{
lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1366_; 
lean_inc(v_r_1303_);
lean_inc(v_v_1301_);
lean_inc(v_k_1300_);
lean_inc(v_size_1299_);
v_isSharedCheck_1366_ = !lean_is_exclusive(v_impl_1296_);
if (v_isSharedCheck_1366_ == 0)
{
lean_object* v_unused_1367_; lean_object* v_unused_1368_; lean_object* v_unused_1369_; lean_object* v_unused_1370_; lean_object* v_unused_1371_; 
v_unused_1367_ = lean_ctor_get(v_impl_1296_, 4);
lean_dec(v_unused_1367_);
v_unused_1368_ = lean_ctor_get(v_impl_1296_, 3);
lean_dec(v_unused_1368_);
v_unused_1369_ = lean_ctor_get(v_impl_1296_, 2);
lean_dec(v_unused_1369_);
v_unused_1370_ = lean_ctor_get(v_impl_1296_, 1);
lean_dec(v_unused_1370_);
v_unused_1371_ = lean_ctor_get(v_impl_1296_, 0);
lean_dec(v_unused_1371_);
v___x_1313_ = v_impl_1296_;
v_isShared_1314_ = v_isSharedCheck_1366_;
goto v_resetjp_1312_;
}
else
{
lean_dec(v_impl_1296_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1366_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v_size_1315_; lean_object* v_k_1316_; lean_object* v_v_1317_; lean_object* v_l_1318_; lean_object* v_r_1319_; lean_object* v_size_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; uint8_t v___x_1323_; 
v_size_1315_ = lean_ctor_get(v_l_1302_, 0);
v_k_1316_ = lean_ctor_get(v_l_1302_, 1);
v_v_1317_ = lean_ctor_get(v_l_1302_, 2);
v_l_1318_ = lean_ctor_get(v_l_1302_, 3);
v_r_1319_ = lean_ctor_get(v_l_1302_, 4);
v_size_1320_ = lean_ctor_get(v_r_1303_, 0);
v___x_1321_ = lean_unsigned_to_nat(2u);
v___x_1322_ = lean_nat_mul(v___x_1321_, v_size_1320_);
v___x_1323_ = lean_nat_dec_lt(v_size_1315_, v___x_1322_);
lean_dec(v___x_1322_);
if (v___x_1323_ == 0)
{
lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1351_; 
lean_inc(v_r_1319_);
lean_inc(v_l_1318_);
lean_inc(v_v_1317_);
lean_inc(v_k_1316_);
v_isSharedCheck_1351_ = !lean_is_exclusive(v_l_1302_);
if (v_isSharedCheck_1351_ == 0)
{
lean_object* v_unused_1352_; lean_object* v_unused_1353_; lean_object* v_unused_1354_; lean_object* v_unused_1355_; lean_object* v_unused_1356_; 
v_unused_1352_ = lean_ctor_get(v_l_1302_, 4);
lean_dec(v_unused_1352_);
v_unused_1353_ = lean_ctor_get(v_l_1302_, 3);
lean_dec(v_unused_1353_);
v_unused_1354_ = lean_ctor_get(v_l_1302_, 2);
lean_dec(v_unused_1354_);
v_unused_1355_ = lean_ctor_get(v_l_1302_, 1);
lean_dec(v_unused_1355_);
v_unused_1356_ = lean_ctor_get(v_l_1302_, 0);
lean_dec(v_unused_1356_);
v___x_1325_ = v_l_1302_;
v_isShared_1326_ = v_isSharedCheck_1351_;
goto v_resetjp_1324_;
}
else
{
lean_dec(v_l_1302_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1351_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___y_1330_; lean_object* v___y_1331_; lean_object* v___y_1332_; lean_object* v___y_1341_; 
v___x_1327_ = lean_nat_add(v___x_1297_, v_size_1298_);
v___x_1328_ = lean_nat_add(v___x_1327_, v_size_1299_);
lean_dec(v_size_1299_);
if (!lean_is_scalar(v_l_1318_))
{
lean_object* v_size_1349_; 
v_size_1349_ = lean_ctor_get(v_l_1318_, 0);
lean_inc(v_size_1349_);
v___y_1341_ = v_size_1349_;
goto v___jp_1340_;
}
else
{
lean_object* v___x_1350_; 
v___x_1350_ = lean_unsigned_to_nat(0u);
v___y_1341_ = v___x_1350_;
goto v___jp_1340_;
}
v___jp_1329_:
{
lean_object* v___x_1333_; lean_object* v___x_1335_; 
v___x_1333_ = lean_nat_add(v___y_1330_, v___y_1332_);
lean_dec(v___y_1332_);
lean_dec(v___y_1330_);
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 4, v_r_1303_);
lean_ctor_set(v___x_1325_, 3, v_r_1319_);
lean_ctor_set(v___x_1325_, 2, v_v_1301_);
lean_ctor_set(v___x_1325_, 1, v_k_1300_);
lean_ctor_set(v___x_1325_, 0, v___x_1333_);
v___x_1335_ = v___x_1325_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1333_);
lean_ctor_set(v_reuseFailAlloc_1339_, 1, v_k_1300_);
lean_ctor_set(v_reuseFailAlloc_1339_, 2, v_v_1301_);
lean_ctor_set(v_reuseFailAlloc_1339_, 3, v_r_1319_);
lean_ctor_set(v_reuseFailAlloc_1339_, 4, v_r_1303_);
v___x_1335_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
lean_object* v___x_1337_; 
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 4, v___x_1335_);
lean_ctor_set(v___x_1313_, 3, v___y_1331_);
lean_ctor_set(v___x_1313_, 2, v_v_1317_);
lean_ctor_set(v___x_1313_, 1, v_k_1316_);
lean_ctor_set(v___x_1313_, 0, v___x_1328_);
v___x_1337_ = v___x_1313_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v___x_1328_);
lean_ctor_set(v_reuseFailAlloc_1338_, 1, v_k_1316_);
lean_ctor_set(v_reuseFailAlloc_1338_, 2, v_v_1317_);
lean_ctor_set(v_reuseFailAlloc_1338_, 3, v___y_1331_);
lean_ctor_set(v_reuseFailAlloc_1338_, 4, v___x_1335_);
v___x_1337_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
return v___x_1337_;
}
}
}
v___jp_1340_:
{
lean_object* v___x_1342_; lean_object* v___x_1344_; 
v___x_1342_ = lean_nat_add(v___x_1327_, v___y_1341_);
lean_dec(v___y_1341_);
lean_dec(v___x_1327_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v_l_1318_);
lean_ctor_set(v___x_1162_, 0, v___x_1342_);
v___x_1344_ = v___x_1162_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v___x_1342_);
lean_ctor_set(v_reuseFailAlloc_1348_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1348_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1348_, 3, v_l_1159_);
lean_ctor_set(v_reuseFailAlloc_1348_, 4, v_l_1318_);
v___x_1344_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
lean_object* v___x_1345_; 
v___x_1345_ = lean_nat_add(v___x_1297_, v_size_1320_);
if (!lean_is_scalar(v_r_1319_))
{
lean_object* v_size_1346_; 
v_size_1346_ = lean_ctor_get(v_r_1319_, 0);
lean_inc(v_size_1346_);
v___y_1330_ = v___x_1345_;
v___y_1331_ = v___x_1344_;
v___y_1332_ = v_size_1346_;
goto v___jp_1329_;
}
else
{
lean_object* v___x_1347_; 
v___x_1347_ = lean_unsigned_to_nat(0u);
v___y_1330_ = v___x_1345_;
v___y_1331_ = v___x_1344_;
v___y_1332_ = v___x_1347_;
goto v___jp_1329_;
}
}
}
}
}
else
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1361_; 
v___x_1357_ = lean_nat_add(v___x_1297_, v_size_1298_);
v___x_1358_ = lean_nat_add(v___x_1357_, v_size_1299_);
lean_dec(v_size_1299_);
v___x_1359_ = lean_nat_add(v___x_1357_, v_size_1315_);
lean_dec(v___x_1357_);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 4, v_l_1302_);
lean_ctor_set(v___x_1313_, 3, v_l_1159_);
lean_ctor_set(v___x_1313_, 2, v_v_1158_);
lean_ctor_set(v___x_1313_, 1, v_k_1157_);
lean_ctor_set(v___x_1313_, 0, v___x_1359_);
v___x_1361_ = v___x_1313_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v___x_1359_);
lean_ctor_set(v_reuseFailAlloc_1365_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1365_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1365_, 3, v_l_1159_);
lean_ctor_set(v_reuseFailAlloc_1365_, 4, v_l_1302_);
v___x_1361_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
lean_object* v___x_1363_; 
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v_r_1303_);
lean_ctor_set(v___x_1162_, 3, v___x_1361_);
lean_ctor_set(v___x_1162_, 2, v_v_1301_);
lean_ctor_set(v___x_1162_, 1, v_k_1300_);
lean_ctor_set(v___x_1162_, 0, v___x_1358_);
v___x_1363_ = v___x_1162_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v___x_1358_);
lean_ctor_set(v_reuseFailAlloc_1364_, 1, v_k_1300_);
lean_ctor_set(v_reuseFailAlloc_1364_, 2, v_v_1301_);
lean_ctor_set(v_reuseFailAlloc_1364_, 3, v___x_1361_);
lean_ctor_set(v_reuseFailAlloc_1364_, 4, v_r_1303_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
return v___x_1363_;
}
}
}
}
}
}
else
{
lean_object* v_l_1372_; 
v_l_1372_ = lean_ctor_get(v_impl_1296_, 3);
lean_inc(v_l_1372_);
if (!lean_is_scalar(v_l_1372_))
{
lean_object* v_r_1373_; lean_object* v_k_1374_; lean_object* v_v_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1398_; 
v_r_1373_ = lean_ctor_get(v_impl_1296_, 4);
v_k_1374_ = lean_ctor_get(v_impl_1296_, 1);
v_v_1375_ = lean_ctor_get(v_impl_1296_, 2);
v_isSharedCheck_1398_ = !lean_is_exclusive(v_impl_1296_);
if (v_isSharedCheck_1398_ == 0)
{
lean_object* v_unused_1399_; lean_object* v_unused_1400_; 
v_unused_1399_ = lean_ctor_get(v_impl_1296_, 3);
lean_dec(v_unused_1399_);
v_unused_1400_ = lean_ctor_get(v_impl_1296_, 0);
lean_dec(v_unused_1400_);
v___x_1377_ = v_impl_1296_;
v_isShared_1378_ = v_isSharedCheck_1398_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_r_1373_);
lean_inc(v_v_1375_);
lean_inc(v_k_1374_);
lean_dec(v_impl_1296_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1398_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
lean_object* v_k_1379_; lean_object* v_v_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1394_; 
v_k_1379_ = lean_ctor_get(v_l_1372_, 1);
v_v_1380_ = lean_ctor_get(v_l_1372_, 2);
v_isSharedCheck_1394_ = !lean_is_exclusive(v_l_1372_);
if (v_isSharedCheck_1394_ == 0)
{
lean_object* v_unused_1395_; lean_object* v_unused_1396_; lean_object* v_unused_1397_; 
v_unused_1395_ = lean_ctor_get(v_l_1372_, 4);
lean_dec(v_unused_1395_);
v_unused_1396_ = lean_ctor_get(v_l_1372_, 3);
lean_dec(v_unused_1396_);
v_unused_1397_ = lean_ctor_get(v_l_1372_, 0);
lean_dec(v_unused_1397_);
v___x_1382_ = v_l_1372_;
v_isShared_1383_ = v_isSharedCheck_1394_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_v_1380_);
lean_inc(v_k_1379_);
lean_dec(v_l_1372_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1394_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
lean_object* v___x_1384_; lean_object* v___x_1386_; 
v___x_1384_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1373_, 2);
if (v_isShared_1383_ == 0)
{
lean_ctor_set(v___x_1382_, 4, v_r_1373_);
lean_ctor_set(v___x_1382_, 3, v_r_1373_);
lean_ctor_set(v___x_1382_, 2, v_v_1158_);
lean_ctor_set(v___x_1382_, 1, v_k_1157_);
lean_ctor_set(v___x_1382_, 0, v___x_1297_);
v___x_1386_ = v___x_1382_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v___x_1297_);
lean_ctor_set(v_reuseFailAlloc_1393_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1393_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1393_, 3, v_r_1373_);
lean_ctor_set(v_reuseFailAlloc_1393_, 4, v_r_1373_);
v___x_1386_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
lean_object* v___x_1388_; 
lean_inc(v_r_1373_);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 3, v_r_1373_);
lean_ctor_set(v___x_1377_, 0, v___x_1297_);
v___x_1388_ = v___x_1377_;
goto v_reusejp_1387_;
}
else
{
lean_object* v_reuseFailAlloc_1392_; 
v_reuseFailAlloc_1392_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1392_, 0, v___x_1297_);
lean_ctor_set(v_reuseFailAlloc_1392_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1392_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1392_, 3, v_r_1373_);
lean_ctor_set(v_reuseFailAlloc_1392_, 4, v_r_1373_);
v___x_1388_ = v_reuseFailAlloc_1392_;
goto v_reusejp_1387_;
}
v_reusejp_1387_:
{
lean_object* v___x_1390_; 
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v___x_1388_);
lean_ctor_set(v___x_1162_, 3, v___x_1386_);
lean_ctor_set(v___x_1162_, 2, v_v_1380_);
lean_ctor_set(v___x_1162_, 1, v_k_1379_);
lean_ctor_set(v___x_1162_, 0, v___x_1384_);
v___x_1390_ = v___x_1162_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v___x_1384_);
lean_ctor_set(v_reuseFailAlloc_1391_, 1, v_k_1379_);
lean_ctor_set(v_reuseFailAlloc_1391_, 2, v_v_1380_);
lean_ctor_set(v_reuseFailAlloc_1391_, 3, v___x_1386_);
lean_ctor_set(v_reuseFailAlloc_1391_, 4, v___x_1388_);
v___x_1390_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
return v___x_1390_;
}
}
}
}
}
}
else
{
lean_object* v_r_1401_; 
v_r_1401_ = lean_ctor_get(v_impl_1296_, 4);
lean_inc(v_r_1401_);
if (!lean_is_scalar(v_r_1401_))
{
lean_object* v_k_1402_; lean_object* v_v_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1414_; 
v_k_1402_ = lean_ctor_get(v_impl_1296_, 1);
v_v_1403_ = lean_ctor_get(v_impl_1296_, 2);
v_isSharedCheck_1414_ = !lean_is_exclusive(v_impl_1296_);
if (v_isSharedCheck_1414_ == 0)
{
lean_object* v_unused_1415_; lean_object* v_unused_1416_; lean_object* v_unused_1417_; 
v_unused_1415_ = lean_ctor_get(v_impl_1296_, 4);
lean_dec(v_unused_1415_);
v_unused_1416_ = lean_ctor_get(v_impl_1296_, 3);
lean_dec(v_unused_1416_);
v_unused_1417_ = lean_ctor_get(v_impl_1296_, 0);
lean_dec(v_unused_1417_);
v___x_1405_ = v_impl_1296_;
v_isShared_1406_ = v_isSharedCheck_1414_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_v_1403_);
lean_inc(v_k_1402_);
lean_dec(v_impl_1296_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1414_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v___x_1407_; lean_object* v___x_1409_; 
v___x_1407_ = lean_unsigned_to_nat(3u);
if (v_isShared_1406_ == 0)
{
lean_ctor_set(v___x_1405_, 4, v_l_1372_);
lean_ctor_set(v___x_1405_, 2, v_v_1158_);
lean_ctor_set(v___x_1405_, 1, v_k_1157_);
lean_ctor_set(v___x_1405_, 0, v___x_1297_);
v___x_1409_ = v___x_1405_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v___x_1297_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1413_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1413_, 3, v_l_1372_);
lean_ctor_set(v_reuseFailAlloc_1413_, 4, v_l_1372_);
v___x_1409_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1411_; 
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v_r_1401_);
lean_ctor_set(v___x_1162_, 3, v___x_1409_);
lean_ctor_set(v___x_1162_, 2, v_v_1403_);
lean_ctor_set(v___x_1162_, 1, v_k_1402_);
lean_ctor_set(v___x_1162_, 0, v___x_1407_);
v___x_1411_ = v___x_1162_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v___x_1407_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_k_1402_);
lean_ctor_set(v_reuseFailAlloc_1412_, 2, v_v_1403_);
lean_ctor_set(v_reuseFailAlloc_1412_, 3, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1412_, 4, v_r_1401_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
return v___x_1411_;
}
}
}
}
else
{
lean_object* v___x_1418_; lean_object* v___x_1420_; 
v___x_1418_ = lean_unsigned_to_nat(2u);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 4, v_impl_1296_);
lean_ctor_set(v___x_1162_, 3, v_r_1401_);
lean_ctor_set(v___x_1162_, 0, v___x_1418_);
v___x_1420_ = v___x_1162_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v___x_1418_);
lean_ctor_set(v_reuseFailAlloc_1421_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1421_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1421_, 3, v_r_1401_);
lean_ctor_set(v_reuseFailAlloc_1421_, 4, v_impl_1296_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
return v___x_1420_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1423_ = lean_unsigned_to_nat(1u);
v___x_1424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
lean_ctor_set(v___x_1424_, 1, v_k_1153_);
lean_ctor_set(v___x_1424_, 2, v_v_1154_);
lean_ctor_set(v___x_1424_, 3, v_t_1155_);
lean_ctor_set(v___x_1424_, 4, v_t_1155_);
return v___x_1424_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4(lean_object* v_k_1425_, lean_object* v_x_1426_){
_start:
{
if (!lean_is_scalar(v_x_1426_))
{
lean_object* v_val_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v_val_1428_ = lean_ctor_get(v_x_1426_, 0);
lean_inc(v_val_1428_);
v___x_1429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1429_, 0, v_k_1425_);
lean_ctor_set(v___x_1429_, 1, v_val_1428_);
v___x_1430_ = lean_box(0);
v___x_1431_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1429_);
lean_ctor_set(v___x_1431_, 1, v___x_1430_);
return v___x_1431_;
}
else
{
lean_object* v___x_1427_; 
lean_dec_ref(v_k_1425_);
v___x_1427_ = lean_box(0);
return v___x_1427_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4___boxed(lean_object* v_k_1432_, lean_object* v_x_1433_){
_start:
{
lean_object* v_res_1434_; 
v_res_1434_ = l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4(v_k_1432_, v_x_1433_);
lean_dec(v_x_1433_);
return v_res_1434_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5_spec__9(size_t v_sz_1435_, size_t v_i_1436_, lean_object* v_bs_1437_){
_start:
{
uint8_t v___x_1438_; 
v___x_1438_ = lean_usize_dec_lt(v_i_1436_, v_sz_1435_);
if (v___x_1438_ == 0)
{
uint8_t v_tag_1439_; 
v_tag_1439_ = 1;
struct lean_results_1 _res = {v_bs_1437_, v_tag_1439_};
return _res;
}
else
{
lean_object* v_v_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
v_v_1440_ = lean_array_uget_borrowed(v_bs_1437_, v_i_1436_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonCallHierarchyIncomingCall_fromJson(v_v_1440_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
uint8_t v_tag_1443_; 
lean_dec_ref(v_bs_1437_);
v_tag_1443_ = 0;
struct lean_results_1 _res = {v___y_1441_, v_tag_1443_};
return _res;
}
else
{
lean_object* v___x_1444_; lean_object* v_bs_x27_1445_; size_t v___x_1446_; size_t v___x_1447_; lean_object* v___x_1448_; 
v___x_1444_ = lean_unsigned_to_nat(0u);
v_bs_x27_1445_ = lean_array_uset(v_bs_1437_, v_i_1436_, v___x_1444_);
v___x_1446_ = ((size_t)1ULL);
v___x_1447_ = lean_usize_add(v_i_1436_, v___x_1446_);
v___x_1448_ = lean_array_uset(v_bs_x27_1445_, v_i_1436_, v___y_1441_);
v_i_1436_ = v___x_1447_;
v_bs_1437_ = v___x_1448_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5_spec__9___boxed(lean_object* v_sz_1451_, lean_object* v_i_1452_, lean_object* v_bs_1453_){
_start:
{
size_t v_sz_boxed_1454_; size_t v_i_boxed_1455_; lean_object* v_res_1456_; 
v_sz_boxed_1454_ = lean_unbox_usize(v_sz_1451_);
lean_dec(v_sz_1451_);
v_i_boxed_1455_ = lean_unbox_usize(v_i_1452_);
lean_dec(v_i_1452_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5_spec__9(v_sz_boxed_1454_, v_i_boxed_1455_, v_bs_1453_);
v_res_1456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1456_, 0, _res.v0);
}
return v_res_1456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5(lean_object* v_x_1457_){
_start:
{
if (lean_obj_tag(v_x_1457_) == 4)
{
lean_object* v_elems_1458_; size_t v_sz_1459_; size_t v___x_1460_; 
v_elems_1458_ = lean_ctor_get(v_x_1457_, 0);
lean_inc_ref(v_elems_1458_);
lean_dec_ref_known(v_x_1457_, 1);
v_sz_1459_ = lean_array_size(v_elems_1458_);
v___x_1460_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5_spec__9(v_sz_1459_, v___x_1460_, v_elems_1458_);
}
else
{
lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; uint8_t v_tag_1469_; 
v___x_1463_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0));
v___x_1464_ = lean_unsigned_to_nat(80u);
v___x_1465_ = l_Lean_Json_pretty(v_x_1457_, v___x_1464_);
v___x_1466_ = lean_string_append(v___x_1463_, v___x_1465_);
lean_dec_ref(v___x_1465_);
v___x_1467_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_1468_ = lean_string_append(v___x_1466_, v___x_1467_);
v_tag_1469_ = 0;
struct lean_results_1 _res = {v___x_1468_, v_tag_1469_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5___boxed(lean_object* v_x_1470_){
_start:
{
lean_object* v_res_1471_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5(v_x_1470_);
v_res_1471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1471_, 0, _res.v0);
}
return v_res_1471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3(lean_object* v_x_1474_){
_start:
{
if (lean_obj_tag(v_x_1474_) == 0)
{
lean_object* v___x_1475_; 
v___x_1475_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1475_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1475_);
lean_dec_ref(v___x_1475_);
return _res;
}
else
{
lean_object* v___y_1476_; uint8_t v___y_1477_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3_spec__5(v_x_1474_);
v___y_1476_ = _res.v0;
v___y_1477_ = _res.v1;
}
if (v___y_1477_ == 0)
{
uint8_t v_tag_1478_; 
v_tag_1478_ = 0;
struct lean_results_1 _res = {v___y_1476_, v_tag_1478_};
return _res;
}
else
{
lean_object* v___x_1479_; uint8_t v_tag_1480_; 
v___x_1479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1479_, 0, v___y_1476_);
v_tag_1480_ = 1;
struct lean_results_1 _res = {v___x_1479_, v_tag_1480_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3___boxed(lean_object* v_x_1481_){
_start:
{
lean_object* v_res_1482_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3(v_x_1481_);
v_res_1482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1482_, 0, _res.v0);
}
return v_res_1482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2(lean_object* v_expectedID_1483_, lean_object* v_a_1484_){
_start:
{
lean_object* v___y_1486_; uint8_t v___y_1487_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_1484_);
v___y_1486_ = _res.v0;
v___y_1487_ = _res.v1;
}
if (v___y_1487_ == 0)
{
lean_object* v___y_1488_; uint8_t v___y_1489_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspMessage(v___y_1486_);
v___y_1488_ = _res.v0;
v___y_1489_ = _res.v1;
}
if (v___y_1489_ == 0)
{
lean_object* v___y_1491_; lean_object* v___y_1492_; 
switch(lean_obj_tag(v___y_1488_))
{
case 2:
{
lean_object* v_id_1496_; lean_object* v_result_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1536_; 
v_id_1496_ = lean_ctor_get(v___y_1488_, 0);
v_result_1497_ = lean_ctor_get(v___y_1488_, 1);
v_isSharedCheck_1536_ = !lean_is_exclusive(v___y_1488_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1499_ = v___y_1488_;
v_isShared_1500_ = v_isSharedCheck_1536_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_result_1497_);
lean_inc(v_id_1496_);
lean_dec(v___y_1488_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1536_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
uint8_t v___x_1501_; 
v___x_1501_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_1496_, v_expectedID_1483_);
if (v___x_1501_ == 0)
{
lean_object* v___x_1502_; lean_object* v___y_1504_; 
lean_del_object(v___x_1499_);
lean_dec(v_result_1497_);
v___x_1502_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4));
switch(lean_obj_tag(v_expectedID_1483_))
{
case 0:
{
lean_object* v_s_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
v_s_1515_ = lean_ctor_get(v_expectedID_1483_, 0);
lean_inc_ref(v_s_1515_);
lean_dec_ref_known(v_expectedID_1483_, 1);
v___x_1516_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_1517_ = lean_string_append(v___x_1516_, v_s_1515_);
lean_dec_ref(v_s_1515_);
v___x_1518_ = lean_string_append(v___x_1517_, v___x_1516_);
v___y_1504_ = v___x_1518_;
goto v___jp_1503_;
}
case 1:
{
lean_object* v_n_1519_; lean_object* v___x_1520_; 
v_n_1519_ = lean_ctor_get(v_expectedID_1483_, 0);
lean_inc_ref(v_n_1519_);
lean_dec_ref_known(v_expectedID_1483_, 1);
v___x_1520_ = l_Lean_JsonNumber_toString(v_n_1519_);
v___y_1504_ = v___x_1520_;
goto v___jp_1503_;
}
case 2:
{
lean_object* v___x_1521_; 
v___x_1521_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_1504_ = v___x_1521_;
goto v___jp_1503_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1503_:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1505_ = lean_string_append(v___x_1502_, v___y_1504_);
lean_dec_ref(v___y_1504_);
v___x_1506_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5));
v___x_1507_ = lean_string_append(v___x_1505_, v___x_1506_);
switch(lean_obj_tag(v_id_1496_))
{
case 0:
{
lean_object* v_s_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
v_s_1508_ = lean_ctor_get(v_id_1496_, 0);
lean_inc_ref(v_s_1508_);
lean_dec_ref_known(v_id_1496_, 1);
v___x_1509_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_1510_ = lean_string_append(v___x_1509_, v_s_1508_);
lean_dec_ref(v_s_1508_);
v___x_1511_ = lean_string_append(v___x_1510_, v___x_1509_);
v___y_1491_ = v___x_1507_;
v___y_1492_ = v___x_1511_;
goto v___jp_1490_;
}
case 1:
{
lean_object* v_n_1512_; lean_object* v___x_1513_; 
v_n_1512_ = lean_ctor_get(v_id_1496_, 0);
lean_inc_ref(v_n_1512_);
lean_dec_ref_known(v_id_1496_, 1);
v___x_1513_ = l_Lean_JsonNumber_toString(v_n_1512_);
v___y_1491_ = v___x_1507_;
v___y_1492_ = v___x_1513_;
goto v___jp_1490_;
}
case 2:
{
lean_object* v___x_1514_; 
v___x_1514_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_1491_ = v___x_1507_;
v___y_1492_ = v___x_1514_;
goto v___jp_1490_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___y_1522_; uint8_t v___y_1523_; 
lean_dec(v_id_1496_);
lean_inc(v_result_1497_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__3(v_result_1497_);
v___y_1522_ = _res.v0;
v___y_1523_ = _res.v1;
}
if (v___y_1523_ == 0)
{
lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; uint8_t v_tag_1531_; 
lean_del_object(v___x_1499_);
lean_dec(v_expectedID_1483_);
v___x_1524_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__0));
v___x_1525_ = l_Lean_Json_compress(v_result_1497_);
v___x_1526_ = lean_string_append(v___x_1524_, v___x_1525_);
lean_dec_ref(v___x_1525_);
v___x_1527_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__1));
v___x_1528_ = lean_string_append(v___x_1526_, v___x_1527_);
v___x_1529_ = lean_string_append(v___x_1528_, v___y_1522_);
lean_dec(v___y_1522_);
v___x_1530_ = lean_mk_io_user_error(v___x_1529_);
v_tag_1531_ = 1;
struct lean_results_1 _res = {v___x_1530_, v_tag_1531_};
return _res;
}
else
{
lean_object* v___x_1533_; 
lean_dec(v_result_1497_);
if (v_isShared_1500_ == 0)
{
lean_ctor_set_tag(v___x_1499_, 0);
lean_ctor_set(v___x_1499_, 1, v___y_1522_);
lean_ctor_set(v___x_1499_, 0, v_expectedID_1483_);
v___x_1533_ = v___x_1499_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v_expectedID_1483_);
lean_ctor_set(v_reuseFailAlloc_1535_, 1, v___y_1522_);
v___x_1533_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
uint8_t v_tag_1534_; 
v_tag_1534_ = 0;
struct lean_results_1 _res = {v___x_1533_, v_tag_1534_};
return _res;
}
}
}
}
}
case 3:
{
lean_object* v_id_1537_; uint8_t v_code_1538_; lean_object* v_message_1539_; lean_object* v_data_x3f_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___y_1544_; lean_object* v___y_1545_; lean_object* v___y_1546_; lean_object* v___y_1547_; lean_object* v___x_1570_; lean_object* v___y_1572_; 
lean_dec(v_expectedID_1483_);
v_id_1537_ = lean_ctor_get(v___y_1488_, 0);
lean_inc(v_id_1537_);
v_code_1538_ = lean_ctor_get_uint8(v___y_1488_, sizeof(void*)*3);
v_message_1539_ = lean_ctor_get(v___y_1488_, 1);
lean_inc_ref(v_message_1539_);
v_data_x3f_1540_ = lean_ctor_get(v___y_1488_, 2);
lean_inc(v_data_x3f_1540_);
lean_dec_ref_known(v___y_1488_, 3);
v___x_1541_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__2));
v___x_1542_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__7));
v___x_1570_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__11));
switch(lean_obj_tag(v_id_1537_))
{
case 0:
{
lean_object* v_s_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1595_; 
v_s_1588_ = lean_ctor_get(v_id_1537_, 0);
v_isSharedCheck_1595_ = !lean_is_exclusive(v_id_1537_);
if (v_isSharedCheck_1595_ == 0)
{
v___x_1590_ = v_id_1537_;
v_isShared_1591_ = v_isSharedCheck_1595_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_s_1588_);
lean_dec(v_id_1537_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1595_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v___x_1593_; 
if (v_isShared_1591_ == 0)
{
lean_ctor_set_tag(v___x_1590_, 3);
v___x_1593_ = v___x_1590_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v_s_1588_);
v___x_1593_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
v___y_1572_ = v___x_1593_;
goto v___jp_1571_;
}
}
}
case 1:
{
lean_object* v_n_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1603_; 
v_n_1596_ = lean_ctor_get(v_id_1537_, 0);
v_isSharedCheck_1603_ = !lean_is_exclusive(v_id_1537_);
if (v_isSharedCheck_1603_ == 0)
{
v___x_1598_ = v_id_1537_;
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_n_1596_);
lean_dec(v_id_1537_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1603_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___x_1601_; 
if (v_isShared_1599_ == 0)
{
lean_ctor_set_tag(v___x_1598_, 2);
v___x_1601_ = v___x_1598_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v_n_1596_);
v___x_1601_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
v___y_1572_ = v___x_1601_;
goto v___jp_1571_;
}
}
}
case 2:
{
lean_object* v___x_1604_; 
v___x_1604_ = lean_box(0);
v___y_1572_ = v___x_1604_;
goto v___jp_1571_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1543_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; uint8_t v_tag_1569_; 
lean_inc(v___y_1547_);
lean_inc_ref(v___y_1546_);
v___x_1548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___y_1546_);
lean_ctor_set(v___x_1548_, 1, v___y_1547_);
v___x_1549_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__8));
v___x_1550_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1550_, 0, v_message_1539_);
v___x_1551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1549_);
lean_ctor_set(v___x_1551_, 1, v___x_1550_);
v___x_1552_ = lean_box(0);
v___x_1553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1551_);
lean_ctor_set(v___x_1553_, 1, v___x_1552_);
v___x_1554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1548_);
lean_ctor_set(v___x_1554_, 1, v___x_1553_);
v___x_1555_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__9));
v___x_1556_ = l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4(v___x_1555_, v_data_x3f_1540_);
lean_dec(v_data_x3f_1540_);
v___x_1557_ = l_List_appendTR___redArg(v___x_1554_, v___x_1556_);
v___x_1558_ = l_Lean_Json_mkObj(v___x_1557_);
lean_dec(v___x_1557_);
lean_inc_ref(v___y_1545_);
v___x_1559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1559_, 0, v___y_1545_);
lean_ctor_set(v___x_1559_, 1, v___x_1558_);
v___x_1560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1560_, 0, v___x_1559_);
lean_ctor_set(v___x_1560_, 1, v___x_1552_);
v___x_1561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1561_, 0, v___y_1544_);
lean_ctor_set(v___x_1561_, 1, v___x_1560_);
v___x_1562_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1542_);
lean_ctor_set(v___x_1562_, 1, v___x_1561_);
v___x_1563_ = l_Lean_Json_mkObj(v___x_1562_);
lean_dec_ref_known(v___x_1562_, 2);
v___x_1564_ = l_Lean_Json_compress(v___x_1563_);
v___x_1565_ = lean_string_append(v___x_1541_, v___x_1564_);
lean_dec_ref(v___x_1564_);
v___x_1566_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_1567_ = lean_string_append(v___x_1565_, v___x_1566_);
v___x_1568_ = lean_mk_io_user_error(v___x_1567_);
v_tag_1569_ = 1;
struct lean_results_1 _res = {v___x_1568_, v_tag_1569_};
return _res;
}
v___jp_1571_:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1570_);
lean_ctor_set(v___x_1573_, 1, v___y_1572_);
v___x_1574_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__12));
v___x_1575_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__13));
switch(v_code_1538_)
{
case 0:
{
lean_object* v___x_1576_; 
v___x_1576_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1576_;
goto v___jp_1543_;
}
case 1:
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1577_;
goto v___jp_1543_;
}
case 2:
{
lean_object* v___x_1578_; 
v___x_1578_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1578_;
goto v___jp_1543_;
}
case 3:
{
lean_object* v___x_1579_; 
v___x_1579_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1579_;
goto v___jp_1543_;
}
case 4:
{
lean_object* v___x_1580_; 
v___x_1580_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1580_;
goto v___jp_1543_;
}
case 5:
{
lean_object* v___x_1581_; 
v___x_1581_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1581_;
goto v___jp_1543_;
}
case 6:
{
lean_object* v___x_1582_; 
v___x_1582_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1582_;
goto v___jp_1543_;
}
case 7:
{
lean_object* v___x_1583_; 
v___x_1583_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1583_;
goto v___jp_1543_;
}
case 8:
{
lean_object* v___x_1584_; 
v___x_1584_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1584_;
goto v___jp_1543_;
}
case 9:
{
lean_object* v___x_1585_; 
v___x_1585_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1585_;
goto v___jp_1543_;
}
case 10:
{
lean_object* v___x_1586_; 
v___x_1586_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1586_;
goto v___jp_1543_;
}
case 11:
{
lean_object* v___x_1587_; 
v___x_1587_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61);
v___y_1544_ = v___x_1573_;
v___y_1545_ = v___x_1574_;
v___y_1546_ = v___x_1575_;
v___y_1547_ = v___x_1587_;
goto v___jp_1543_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: 
{
lean_dec(v___y_1488_);
goto _start;
}
}
v___jp_1490_:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; uint8_t v_tag_1495_; 
v___x_1493_ = lean_string_append(v___y_1491_, v___y_1492_);
lean_dec_ref(v___y_1492_);
v___x_1494_ = lean_mk_io_user_error(v___x_1493_);
v_tag_1495_ = 1;
struct lean_results_1 _res = {v___x_1494_, v_tag_1495_};
return _res;
}
}
else
{
uint8_t v_tag_1607_; 
lean_dec(v_expectedID_1483_);
v_tag_1607_ = 1;
struct lean_results_1 _res = {v___y_1488_, v_tag_1607_};
return _res;
}
}
else
{
uint8_t v_tag_1608_; 
lean_dec(v_expectedID_1483_);
v_tag_1608_ = 1;
struct lean_results_1 _res = {v___y_1486_, v_tag_1608_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2___boxed(lean_object* v_expectedID_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_){
_start:
{
lean_object* v_res_1612_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2(v_expectedID_1609_, v_a_1610_);
v_res_1612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1612_, 0, _res.v0);
}
lean_dec_ref(v_a_1610_);
return v_res_1612_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1_spec__2(lean_object* v_v_1613_){
_start:
{
lean_object* v___x_1614_; 
v___x_1614_ = l_Lean_Lsp_instToJsonCallHierarchyIncomingCallsParams_toJson(v_v_1613_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_1614_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1_spec__2___boxed(lean_object* v_v_1617_){
_start:
{
lean_object* v_res_1618_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1_spec__2(v_v_1617_);
v_res_1618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1618_, 0, _res.v0);
}
return v_res_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1(lean_object* v_h_1619_, lean_object* v_r_1620_){
_start:
{
lean_object* v_id_1622_; lean_object* v_method_1623_; lean_object* v_param_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1639_; 
v_id_1622_ = lean_ctor_get(v_r_1620_, 0);
v_method_1623_ = lean_ctor_get(v_r_1620_, 1);
v_param_1624_ = lean_ctor_get(v_r_1620_, 2);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_r_1620_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1626_ = v_r_1620_;
v_isShared_1627_ = v_isSharedCheck_1639_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_param_1624_);
lean_inc(v_method_1623_);
lean_inc(v_id_1622_);
lean_dec(v_r_1620_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1639_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v___y_1629_; lean_object* v___y_1635_; uint8_t v___y_1636_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1_spec__2(v_param_1624_);
v___y_1635_ = _res.v0;
v___y_1636_ = _res.v1;
}
if (v___y_1636_ == 0)
{
lean_object* v___x_1637_; 
lean_dec(v___y_1635_);
v___x_1637_ = lean_box(0);
v___y_1629_ = v___x_1637_;
goto v___jp_1628_;
}
else
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1638_, 0, v___y_1635_);
v___y_1629_ = v___x_1638_;
goto v___jp_1628_;
}
v___jp_1628_:
{
lean_object* v___x_1631_; 
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 2, v___y_1629_);
v___x_1631_ = v___x_1626_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v_id_1622_);
lean_ctor_set(v_reuseFailAlloc_1634_, 1, v_method_1623_);
lean_ctor_set(v_reuseFailAlloc_1634_, 2, v___y_1629_);
v___x_1631_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_1619_, v___x_1631_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1___boxed(lean_object* v_h_1640_, lean_object* v_r_1641_, lean_object* v_a_1642_){
_start:
{
lean_object* v_res_1643_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1(v_h_1640_, v_r_1641_);
v_res_1643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1643_, 0, _res.v0);
}
return v_res_1643_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1(lean_object* v_r_1644_, lean_object* v_a_1645_){
_start:
{
lean_object* v___y_1647_; uint8_t v___y_1648_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_1645_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1_spec__1(v___y_1647_, v_r_1644_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1___boxed(lean_object* v_r_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_){
_start:
{
lean_object* v_res_1654_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1(v_r_1651_, v_a_1652_);
v_res_1654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1654_, 0, _res.v0);
}
lean_dec_ref(v_a_1652_);
return v_res_1654_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg(lean_object* v_k_1655_, lean_object* v_t_1656_){
_start:
{
if (!lean_is_scalar(v_t_1656_))
{
lean_object* v_k_1657_; lean_object* v_l_1658_; lean_object* v_r_1659_; uint8_t v___x_1660_; 
v_k_1657_ = lean_ctor_get(v_t_1656_, 1);
v_l_1658_ = lean_ctor_get(v_t_1656_, 3);
v_r_1659_ = lean_ctor_get(v_t_1656_, 4);
v___x_1660_ = lean_string_compare(v_k_1655_, v_k_1657_);
switch(v___x_1660_)
{
case 0:
{
v_t_1656_ = v_l_1658_;
goto _start;
}
case 1:
{
uint8_t v___x_1662_; 
v___x_1662_ = 1;
return v___x_1662_;
}
case 2:
{
v_t_1656_ = v_r_1659_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1664_; 
v___x_1664_ = 0;
return v___x_1664_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg___boxed(lean_object* v_k_1665_, lean_object* v_t_1666_){
_start:
{
uint8_t v_res_1667_; lean_object* v_r_1668_; 
v_res_1667_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg(v_k_1665_, v_t_1666_);
lean_dec(v_t_1666_);
lean_dec_ref(v_k_1665_);
v_r_1668_ = lean_box(v_res_1667_);
return v_r_1668_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go(lean_object* v_requestNo_1676_, lean_object* v_item_1677_, lean_object* v_fromRanges_1678_, lean_object* v_visited_1679_, lean_object* v_a_1680_){
_start:
{
lean_object* v_name_1682_; uint8_t v___x_1683_; 
v_name_1682_ = lean_ctor_get(v_item_1677_, 0);
v___x_1683_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg(v_name_1682_, v_visited_1679_);
if (v___x_1683_ == 0)
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___y_1688_; uint8_t v___y_1689_; 
lean_inc(v_requestNo_1676_);
v___x_1684_ = l_Lean_JsonNumber_fromNat(v_requestNo_1676_);
v___x_1685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
v___x_1686_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__0));
lean_inc_ref(v_item_1677_);
lean_inc_ref(v___x_1685_);
v___x_1687_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1685_);
lean_ctor_set(v___x_1687_, 1, v___x_1686_);
lean_ctor_set(v___x_1687_, 2, v_item_1677_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__1(v___x_1687_, v_a_1680_);
v___y_1688_ = _res.v0;
v___y_1689_ = _res.v1;
}
if (v___y_1689_ == 0)
{
lean_object* v___y_1690_; uint8_t v___y_1691_; 
lean_dec(v___y_1688_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2(v___x_1685_, v_a_1680_);
v___y_1690_ = _res.v0;
v___y_1691_ = _res.v1;
}
if (v___y_1691_ == 0)
{
lean_object* v_result_1692_; lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1724_; 
v_result_1692_ = lean_ctor_get(v___y_1690_, 1);
v_isSharedCheck_1724_ = !lean_is_exclusive(v___y_1690_);
if (v_isSharedCheck_1724_ == 0)
{
lean_object* v_unused_1725_; 
v_unused_1725_ = lean_ctor_get(v___y_1690_, 0);
lean_dec(v_unused_1725_);
v___x_1694_ = v___y_1690_;
v_isShared_1695_ = v_isSharedCheck_1724_;
goto v_resetjp_1693_;
}
else
{
lean_inc(v_result_1692_);
lean_dec(v___y_1690_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1724_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___y_1701_; 
v___x_1696_ = lean_box(0);
lean_inc_ref(v_name_1682_);
v___x_1697_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4___redArg(v_name_1682_, v___x_1696_, v_visited_1679_);
v___x_1698_ = lean_unsigned_to_nat(1u);
v___x_1699_ = lean_nat_add(v_requestNo_1676_, v___x_1698_);
lean_dec(v_requestNo_1676_);
if (!lean_is_scalar(v_result_1692_))
{
lean_object* v_val_1723_; 
v_val_1723_ = lean_ctor_get(v_result_1692_, 0);
lean_inc(v_val_1723_);
lean_dec_ref_known(v_result_1692_, 1);
v___y_1701_ = v_val_1723_;
goto v___jp_1700_;
}
else
{
lean_object* v___x_1722_; 
v___x_1722_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__2));
v___y_1701_ = v___x_1722_;
goto v___jp_1700_;
}
v___jp_1700_:
{
lean_object* v___x_1702_; lean_object* v___x_1704_; 
v___x_1702_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__1));
if (v_isShared_1695_ == 0)
{
lean_ctor_set(v___x_1694_, 1, v___x_1702_);
lean_ctor_set(v___x_1694_, 0, v___x_1699_);
v___x_1704_ = v___x_1694_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v___x_1699_);
lean_ctor_set(v_reuseFailAlloc_1721_, 1, v___x_1702_);
v___x_1704_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
size_t v_sz_1705_; size_t v___x_1706_; lean_object* v___y_1707_; uint8_t v___y_1708_; 
v_sz_1705_ = lean_array_size(v___y_1701_);
v___x_1706_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__3(v___x_1697_, v___y_1701_, v_sz_1705_, v___x_1706_, v___x_1704_, v_a_1680_);
v___y_1707_ = _res.v0;
v___y_1708_ = _res.v1;
}
lean_dec_ref(v___y_1701_);
if (v___y_1708_ == 0)
{
lean_object* v_fst_1709_; lean_object* v_snd_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1719_; 
v_fst_1709_ = lean_ctor_get(v___y_1707_, 0);
v_snd_1710_ = lean_ctor_get(v___y_1707_, 1);
v_isSharedCheck_1719_ = !lean_is_exclusive(v___y_1707_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1712_ = v___y_1707_;
v_isShared_1713_ = v_isSharedCheck_1719_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_snd_1710_);
lean_inc(v_fst_1709_);
lean_dec(v___y_1707_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1719_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v___x_1714_; lean_object* v___x_1716_; 
v___x_1714_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1714_, 0, v_item_1677_);
lean_ctor_set(v___x_1714_, 1, v_fromRanges_1678_);
lean_ctor_set(v___x_1714_, 2, v_snd_1710_);
if (v_isShared_1713_ == 0)
{
lean_ctor_set(v___x_1712_, 1, v_fst_1709_);
lean_ctor_set(v___x_1712_, 0, v___x_1714_);
v___x_1716_ = v___x_1712_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v___x_1714_);
lean_ctor_set(v_reuseFailAlloc_1718_, 1, v_fst_1709_);
v___x_1716_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
uint8_t v_tag_1717_; 
v_tag_1717_ = 0;
struct lean_results_1 _res = {v___x_1716_, v_tag_1717_};
return _res;
}
}
}
else
{
uint8_t v_tag_1720_; 
lean_dec_ref(v_fromRanges_1678_);
lean_dec_ref(v_item_1677_);
v_tag_1720_ = 1;
struct lean_results_1 _res = {v___y_1707_, v_tag_1720_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1726_; 
lean_dec(v_visited_1679_);
lean_dec_ref(v_fromRanges_1678_);
lean_dec_ref(v_item_1677_);
lean_dec(v_requestNo_1676_);
v_tag_1726_ = 1;
struct lean_results_1 _res = {v___y_1690_, v_tag_1726_};
return _res;
}
}
else
{
uint8_t v_tag_1727_; 
lean_dec_ref_known(v___x_1685_, 1);
lean_dec(v_visited_1679_);
lean_dec_ref(v_fromRanges_1678_);
lean_dec_ref(v_item_1677_);
lean_dec(v_requestNo_1676_);
v_tag_1727_ = 1;
struct lean_results_1 _res = {v___y_1688_, v_tag_1727_};
return _res;
}
}
else
{
lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; uint8_t v_tag_1731_; 
lean_dec(v_visited_1679_);
lean_dec_ref(v_fromRanges_1678_);
v___x_1728_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__3));
v___x_1729_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1729_, 0, v_item_1677_);
lean_ctor_set(v___x_1729_, 1, v___x_1728_);
lean_ctor_set(v___x_1729_, 2, v___x_1728_);
v___x_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1729_);
lean_ctor_set(v___x_1730_, 1, v_requestNo_1676_);
v_tag_1731_ = 0;
struct lean_results_1 _res = {v___x_1730_, v_tag_1731_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__3(lean_object* v___x_1732_, lean_object* v_as_1733_, size_t v_sz_1734_, size_t v_i_1735_, lean_object* v_b_1736_, lean_object* v___y_1737_){
_start:
{
uint8_t v___x_1739_; 
v___x_1739_ = lean_usize_dec_lt(v_i_1735_, v_sz_1734_);
if (v___x_1739_ == 0)
{
uint8_t v_tag_1740_; 
lean_dec(v___x_1732_);
v_tag_1740_ = 0;
struct lean_results_1 _res = {v_b_1736_, v_tag_1740_};
return _res;
}
else
{
lean_object* v_fst_1741_; lean_object* v_snd_1742_; lean_object* v_a_1743_; lean_object* v_from_1744_; lean_object* v_fromRanges_1745_; lean_object* v___y_1746_; uint8_t v___y_1747_; 
v_fst_1741_ = lean_ctor_get(v_b_1736_, 0);
lean_inc(v_fst_1741_);
v_snd_1742_ = lean_ctor_get(v_b_1736_, 1);
lean_inc(v_snd_1742_);
lean_dec_ref(v_b_1736_);
v_a_1743_ = lean_array_uget_borrowed(v_as_1733_, v_i_1735_);
v_from_1744_ = lean_ctor_get(v_a_1743_, 0);
v_fromRanges_1745_ = lean_ctor_get(v_a_1743_, 1);
lean_inc(v___x_1732_);
lean_inc_ref(v_fromRanges_1745_);
lean_inc_ref(v_from_1744_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go(v_fst_1741_, v_from_1744_, v_fromRanges_1745_, v___x_1732_, v___y_1737_);
v___y_1746_ = _res.v0;
v___y_1747_ = _res.v1;
}
if (v___y_1747_ == 0)
{
lean_object* v_fst_1748_; lean_object* v_snd_1749_; lean_object* v___x_1751_; uint8_t v_isShared_1752_; uint8_t v_isSharedCheck_1761_; 
v_fst_1748_ = lean_ctor_get(v___y_1746_, 0);
v_snd_1749_ = lean_ctor_get(v___y_1746_, 1);
v_isSharedCheck_1761_ = !lean_is_exclusive(v___y_1746_);
if (v_isSharedCheck_1761_ == 0)
{
v___x_1751_ = v___y_1746_;
v_isShared_1752_ = v_isSharedCheck_1761_;
goto v_resetjp_1750_;
}
else
{
lean_inc(v_snd_1749_);
lean_inc(v_fst_1748_);
lean_dec(v___y_1746_);
v___x_1751_ = lean_box(0);
v_isShared_1752_ = v_isSharedCheck_1761_;
goto v_resetjp_1750_;
}
v_resetjp_1750_:
{
lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1753_ = lean_array_push(v_snd_1742_, v_fst_1748_);
if (v_isShared_1752_ == 0)
{
lean_ctor_set(v___x_1751_, 1, v___x_1753_);
lean_ctor_set(v___x_1751_, 0, v_snd_1749_);
v___x_1755_ = v___x_1751_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v_snd_1749_);
lean_ctor_set(v_reuseFailAlloc_1760_, 1, v___x_1753_);
v___x_1755_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
size_t v___x_1756_; size_t v___x_1757_; 
v___x_1756_ = ((size_t)1ULL);
v___x_1757_ = lean_usize_add(v_i_1735_, v___x_1756_);
v_i_1735_ = v___x_1757_;
v_b_1736_ = v___x_1755_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1762_; 
lean_dec(v_snd_1742_);
lean_dec(v___x_1732_);
v_tag_1762_ = 1;
struct lean_results_1 _res = {v___y_1746_, v_tag_1762_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__3___boxed(lean_object* v___x_1763_, lean_object* v_as_1764_, lean_object* v_sz_1765_, lean_object* v_i_1766_, lean_object* v_b_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_){
_start:
{
size_t v_sz_boxed_1770_; size_t v_i_boxed_1771_; lean_object* v_res_1772_; 
v_sz_boxed_1770_ = lean_unbox_usize(v_sz_1765_);
lean_dec(v_sz_1765_);
v_i_boxed_1771_ = lean_unbox_usize(v_i_1766_);
lean_dec(v_i_1766_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__3(v___x_1763_, v_as_1764_, v_sz_boxed_1770_, v_i_boxed_1771_, v_b_1767_, v___y_1768_);
v_res_1772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1772_, 0, _res.v0);
}
lean_dec_ref(v___y_1768_);
lean_dec_ref(v_as_1764_);
return v_res_1772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___boxed(lean_object* v_requestNo_1773_, lean_object* v_item_1774_, lean_object* v_fromRanges_1775_, lean_object* v_visited_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_){
_start:
{
lean_object* v_res_1779_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go(v_requestNo_1773_, v_item_1774_, v_fromRanges_1775_, v_visited_1776_, v_a_1777_);
v_res_1779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1779_, 0, _res.v0);
}
lean_dec_ref(v_a_1777_);
return v_res_1779_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0(lean_object* v_00_u03b2_1780_, lean_object* v_k_1781_, lean_object* v_t_1782_){
_start:
{
uint8_t v___x_1783_; 
v___x_1783_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg(v_k_1781_, v_t_1782_);
return v___x_1783_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___boxed(lean_object* v_00_u03b2_1784_, lean_object* v_k_1785_, lean_object* v_t_1786_){
_start:
{
uint8_t v_res_1787_; lean_object* v_r_1788_; 
v_res_1787_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0(v_00_u03b2_1784_, v_k_1785_, v_t_1786_);
lean_dec(v_t_1786_);
lean_dec_ref(v_k_1785_);
v_r_1788_ = lean_box(v_res_1787_);
return v_r_1788_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4(lean_object* v_00_u03b2_1789_, lean_object* v_k_1790_, lean_object* v_v_1791_, lean_object* v_t_1792_, lean_object* v_hl_1793_){
_start:
{
lean_object* v___x_1794_; 
v___x_1794_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4___redArg(v_k_1790_, v_v_1791_, v_t_1792_);
return v___x_1794_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4_spec__6(size_t v_sz_1795_, size_t v_i_1796_, lean_object* v_bs_1797_){
_start:
{
uint8_t v___x_1798_; 
v___x_1798_ = lean_usize_dec_lt(v_i_1796_, v_sz_1795_);
if (v___x_1798_ == 0)
{
uint8_t v_tag_1799_; 
v_tag_1799_ = 1;
struct lean_results_1 _res = {v_bs_1797_, v_tag_1799_};
return _res;
}
else
{
lean_object* v_v_1800_; lean_object* v___y_1801_; uint8_t v___y_1802_; 
v_v_1800_ = lean_array_uget_borrowed(v_bs_1797_, v_i_1796_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonCallHierarchyItem_fromJson(v_v_1800_);
v___y_1801_ = _res.v0;
v___y_1802_ = _res.v1;
}
if (v___y_1802_ == 0)
{
uint8_t v_tag_1803_; 
lean_dec_ref(v_bs_1797_);
v_tag_1803_ = 0;
struct lean_results_1 _res = {v___y_1801_, v_tag_1803_};
return _res;
}
else
{
lean_object* v___x_1804_; lean_object* v_bs_x27_1805_; size_t v___x_1806_; size_t v___x_1807_; lean_object* v___x_1808_; 
v___x_1804_ = lean_unsigned_to_nat(0u);
v_bs_x27_1805_ = lean_array_uset(v_bs_1797_, v_i_1796_, v___x_1804_);
v___x_1806_ = ((size_t)1ULL);
v___x_1807_ = lean_usize_add(v_i_1796_, v___x_1806_);
v___x_1808_ = lean_array_uset(v_bs_x27_1805_, v_i_1796_, v___y_1801_);
v_i_1796_ = v___x_1807_;
v_bs_1797_ = v___x_1808_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v_sz_1811_, lean_object* v_i_1812_, lean_object* v_bs_1813_){
_start:
{
size_t v_sz_boxed_1814_; size_t v_i_boxed_1815_; lean_object* v_res_1816_; 
v_sz_boxed_1814_ = lean_unbox_usize(v_sz_1811_);
lean_dec(v_sz_1811_);
v_i_boxed_1815_ = lean_unbox_usize(v_i_1812_);
lean_dec(v_i_1812_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4_spec__6(v_sz_boxed_1814_, v_i_boxed_1815_, v_bs_1813_);
v_res_1816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1816_, 0, _res.v0);
}
return v_res_1816_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4(lean_object* v_x_1817_){
_start:
{
if (lean_obj_tag(v_x_1817_) == 4)
{
lean_object* v_elems_1818_; size_t v_sz_1819_; size_t v___x_1820_; 
v_elems_1818_ = lean_ctor_get(v_x_1817_, 0);
lean_inc_ref(v_elems_1818_);
lean_dec_ref_known(v_x_1817_, 1);
v_sz_1819_ = lean_array_size(v_elems_1818_);
v___x_1820_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4_spec__6(v_sz_1819_, v___x_1820_, v_elems_1818_);
}
else
{
lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; uint8_t v_tag_1829_; 
v___x_1823_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0));
v___x_1824_ = lean_unsigned_to_nat(80u);
v___x_1825_ = l_Lean_Json_pretty(v_x_1817_, v___x_1824_);
v___x_1826_ = lean_string_append(v___x_1823_, v___x_1825_);
lean_dec_ref(v___x_1825_);
v___x_1827_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_1828_ = lean_string_append(v___x_1826_, v___x_1827_);
v_tag_1829_ = 0;
struct lean_results_1 _res = {v___x_1828_, v_tag_1829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4___boxed(lean_object* v_x_1830_){
_start:
{
lean_object* v_res_1831_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4(v_x_1830_);
v_res_1831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1831_, 0, _res.v0);
}
return v_res_1831_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2(lean_object* v_x_1834_){
_start:
{
if (lean_obj_tag(v_x_1834_) == 0)
{
lean_object* v___x_1835_; 
v___x_1835_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1835_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1835_);
lean_dec_ref(v___x_1835_);
return _res;
}
else
{
lean_object* v___y_1836_; uint8_t v___y_1837_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2_spec__4(v_x_1834_);
v___y_1836_ = _res.v0;
v___y_1837_ = _res.v1;
}
if (v___y_1837_ == 0)
{
uint8_t v_tag_1838_; 
v_tag_1838_ = 0;
struct lean_results_1 _res = {v___y_1836_, v_tag_1838_};
return _res;
}
else
{
lean_object* v___x_1839_; uint8_t v_tag_1840_; 
v___x_1839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1839_, 0, v___y_1836_);
v_tag_1840_ = 1;
struct lean_results_1 _res = {v___x_1839_, v_tag_1840_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2___boxed(lean_object* v_x_1841_){
_start:
{
lean_object* v_res_1842_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2(v_x_1841_);
v_res_1842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1842_, 0, _res.v0);
}
return v_res_1842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1(lean_object* v_expectedID_1843_, lean_object* v_a_1844_){
_start:
{
lean_object* v___y_1846_; uint8_t v___y_1847_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_1844_);
v___y_1846_ = _res.v0;
v___y_1847_ = _res.v1;
}
if (v___y_1847_ == 0)
{
lean_object* v___y_1848_; uint8_t v___y_1849_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspMessage(v___y_1846_);
v___y_1848_ = _res.v0;
v___y_1849_ = _res.v1;
}
if (v___y_1849_ == 0)
{
lean_object* v___y_1851_; lean_object* v___y_1852_; 
switch(lean_obj_tag(v___y_1848_))
{
case 2:
{
lean_object* v_id_1856_; lean_object* v_result_1857_; lean_object* v___x_1859_; uint8_t v_isShared_1860_; uint8_t v_isSharedCheck_1896_; 
v_id_1856_ = lean_ctor_get(v___y_1848_, 0);
v_result_1857_ = lean_ctor_get(v___y_1848_, 1);
v_isSharedCheck_1896_ = !lean_is_exclusive(v___y_1848_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1859_ = v___y_1848_;
v_isShared_1860_ = v_isSharedCheck_1896_;
goto v_resetjp_1858_;
}
else
{
lean_inc(v_result_1857_);
lean_inc(v_id_1856_);
lean_dec(v___y_1848_);
v___x_1859_ = lean_box(0);
v_isShared_1860_ = v_isSharedCheck_1896_;
goto v_resetjp_1858_;
}
v_resetjp_1858_:
{
uint8_t v___x_1861_; 
v___x_1861_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_1856_, v_expectedID_1843_);
if (v___x_1861_ == 0)
{
lean_object* v___x_1862_; lean_object* v___y_1864_; 
lean_del_object(v___x_1859_);
lean_dec(v_result_1857_);
v___x_1862_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4));
switch(lean_obj_tag(v_expectedID_1843_))
{
case 0:
{
lean_object* v_s_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v_s_1875_ = lean_ctor_get(v_expectedID_1843_, 0);
lean_inc_ref(v_s_1875_);
lean_dec_ref_known(v_expectedID_1843_, 1);
v___x_1876_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_1877_ = lean_string_append(v___x_1876_, v_s_1875_);
lean_dec_ref(v_s_1875_);
v___x_1878_ = lean_string_append(v___x_1877_, v___x_1876_);
v___y_1864_ = v___x_1878_;
goto v___jp_1863_;
}
case 1:
{
lean_object* v_n_1879_; lean_object* v___x_1880_; 
v_n_1879_ = lean_ctor_get(v_expectedID_1843_, 0);
lean_inc_ref(v_n_1879_);
lean_dec_ref_known(v_expectedID_1843_, 1);
v___x_1880_ = l_Lean_JsonNumber_toString(v_n_1879_);
v___y_1864_ = v___x_1880_;
goto v___jp_1863_;
}
case 2:
{
lean_object* v___x_1881_; 
v___x_1881_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_1864_ = v___x_1881_;
goto v___jp_1863_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1863_:
{
lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; 
v___x_1865_ = lean_string_append(v___x_1862_, v___y_1864_);
lean_dec_ref(v___y_1864_);
v___x_1866_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5));
v___x_1867_ = lean_string_append(v___x_1865_, v___x_1866_);
switch(lean_obj_tag(v_id_1856_))
{
case 0:
{
lean_object* v_s_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; 
v_s_1868_ = lean_ctor_get(v_id_1856_, 0);
lean_inc_ref(v_s_1868_);
lean_dec_ref_known(v_id_1856_, 1);
v___x_1869_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_1870_ = lean_string_append(v___x_1869_, v_s_1868_);
lean_dec_ref(v_s_1868_);
v___x_1871_ = lean_string_append(v___x_1870_, v___x_1869_);
v___y_1851_ = v___x_1867_;
v___y_1852_ = v___x_1871_;
goto v___jp_1850_;
}
case 1:
{
lean_object* v_n_1872_; lean_object* v___x_1873_; 
v_n_1872_ = lean_ctor_get(v_id_1856_, 0);
lean_inc_ref(v_n_1872_);
lean_dec_ref_known(v_id_1856_, 1);
v___x_1873_ = l_Lean_JsonNumber_toString(v_n_1872_);
v___y_1851_ = v___x_1867_;
v___y_1852_ = v___x_1873_;
goto v___jp_1850_;
}
case 2:
{
lean_object* v___x_1874_; 
v___x_1874_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_1851_ = v___x_1867_;
v___y_1852_ = v___x_1874_;
goto v___jp_1850_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___y_1882_; uint8_t v___y_1883_; 
lean_dec(v_id_1856_);
lean_inc(v_result_1857_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1_spec__2(v_result_1857_);
v___y_1882_ = _res.v0;
v___y_1883_ = _res.v1;
}
if (v___y_1883_ == 0)
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; uint8_t v_tag_1891_; 
lean_del_object(v___x_1859_);
lean_dec(v_expectedID_1843_);
v___x_1884_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__0));
v___x_1885_ = l_Lean_Json_compress(v_result_1857_);
v___x_1886_ = lean_string_append(v___x_1884_, v___x_1885_);
lean_dec_ref(v___x_1885_);
v___x_1887_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__1));
v___x_1888_ = lean_string_append(v___x_1886_, v___x_1887_);
v___x_1889_ = lean_string_append(v___x_1888_, v___y_1882_);
lean_dec(v___y_1882_);
v___x_1890_ = lean_mk_io_user_error(v___x_1889_);
v_tag_1891_ = 1;
struct lean_results_1 _res = {v___x_1890_, v_tag_1891_};
return _res;
}
else
{
lean_object* v___x_1893_; 
lean_dec(v_result_1857_);
if (v_isShared_1860_ == 0)
{
lean_ctor_set_tag(v___x_1859_, 0);
lean_ctor_set(v___x_1859_, 1, v___y_1882_);
lean_ctor_set(v___x_1859_, 0, v_expectedID_1843_);
v___x_1893_ = v___x_1859_;
goto v_reusejp_1892_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v_expectedID_1843_);
lean_ctor_set(v_reuseFailAlloc_1895_, 1, v___y_1882_);
v___x_1893_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1892_;
}
v_reusejp_1892_:
{
uint8_t v_tag_1894_; 
v_tag_1894_ = 0;
struct lean_results_1 _res = {v___x_1893_, v_tag_1894_};
return _res;
}
}
}
}
}
case 3:
{
lean_object* v_id_1897_; uint8_t v_code_1898_; lean_object* v_message_1899_; lean_object* v_data_x3f_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___y_1904_; lean_object* v___y_1905_; lean_object* v___y_1906_; lean_object* v___y_1907_; lean_object* v___x_1930_; lean_object* v___y_1932_; 
lean_dec(v_expectedID_1843_);
v_id_1897_ = lean_ctor_get(v___y_1848_, 0);
lean_inc(v_id_1897_);
v_code_1898_ = lean_ctor_get_uint8(v___y_1848_, sizeof(void*)*3);
v_message_1899_ = lean_ctor_get(v___y_1848_, 1);
lean_inc_ref(v_message_1899_);
v_data_x3f_1900_ = lean_ctor_get(v___y_1848_, 2);
lean_inc(v_data_x3f_1900_);
lean_dec_ref_known(v___y_1848_, 3);
v___x_1901_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__2));
v___x_1902_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__7));
v___x_1930_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__11));
switch(lean_obj_tag(v_id_1897_))
{
case 0:
{
lean_object* v_s_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_1955_; 
v_s_1948_ = lean_ctor_get(v_id_1897_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v_id_1897_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1950_ = v_id_1897_;
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_s_1948_);
lean_dec(v_id_1897_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_1955_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
lean_object* v___x_1953_; 
if (v_isShared_1951_ == 0)
{
lean_ctor_set_tag(v___x_1950_, 3);
v___x_1953_ = v___x_1950_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_s_1948_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
v___y_1932_ = v___x_1953_;
goto v___jp_1931_;
}
}
}
case 1:
{
lean_object* v_n_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1963_; 
v_n_1956_ = lean_ctor_get(v_id_1897_, 0);
v_isSharedCheck_1963_ = !lean_is_exclusive(v_id_1897_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1958_ = v_id_1897_;
v_isShared_1959_ = v_isSharedCheck_1963_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_n_1956_);
lean_dec(v_id_1897_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1963_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1961_; 
if (v_isShared_1959_ == 0)
{
lean_ctor_set_tag(v___x_1958_, 2);
v___x_1961_ = v___x_1958_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v_n_1956_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
v___y_1932_ = v___x_1961_;
goto v___jp_1931_;
}
}
}
case 2:
{
lean_object* v___x_1964_; 
v___x_1964_ = lean_box(0);
v___y_1932_ = v___x_1964_;
goto v___jp_1931_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1903_:
{
lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; uint8_t v_tag_1929_; 
lean_inc(v___y_1907_);
lean_inc_ref(v___y_1905_);
v___x_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1908_, 0, v___y_1905_);
lean_ctor_set(v___x_1908_, 1, v___y_1907_);
v___x_1909_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__8));
v___x_1910_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1910_, 0, v_message_1899_);
v___x_1911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1911_, 0, v___x_1909_);
lean_ctor_set(v___x_1911_, 1, v___x_1910_);
v___x_1912_ = lean_box(0);
v___x_1913_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1911_);
lean_ctor_set(v___x_1913_, 1, v___x_1912_);
v___x_1914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1908_);
lean_ctor_set(v___x_1914_, 1, v___x_1913_);
v___x_1915_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__9));
v___x_1916_ = l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4(v___x_1915_, v_data_x3f_1900_);
lean_dec(v_data_x3f_1900_);
v___x_1917_ = l_List_appendTR___redArg(v___x_1914_, v___x_1916_);
v___x_1918_ = l_Lean_Json_mkObj(v___x_1917_);
lean_dec(v___x_1917_);
lean_inc_ref(v___y_1904_);
v___x_1919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1919_, 0, v___y_1904_);
lean_ctor_set(v___x_1919_, 1, v___x_1918_);
v___x_1920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
lean_ctor_set(v___x_1920_, 1, v___x_1912_);
v___x_1921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1921_, 0, v___y_1906_);
lean_ctor_set(v___x_1921_, 1, v___x_1920_);
v___x_1922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1922_, 0, v___x_1902_);
lean_ctor_set(v___x_1922_, 1, v___x_1921_);
v___x_1923_ = l_Lean_Json_mkObj(v___x_1922_);
lean_dec_ref_known(v___x_1922_, 2);
v___x_1924_ = l_Lean_Json_compress(v___x_1923_);
v___x_1925_ = lean_string_append(v___x_1901_, v___x_1924_);
lean_dec_ref(v___x_1924_);
v___x_1926_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_1927_ = lean_string_append(v___x_1925_, v___x_1926_);
v___x_1928_ = lean_mk_io_user_error(v___x_1927_);
v_tag_1929_ = 1;
struct lean_results_1 _res = {v___x_1928_, v_tag_1929_};
return _res;
}
v___jp_1931_:
{
lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; 
v___x_1933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1930_);
lean_ctor_set(v___x_1933_, 1, v___y_1932_);
v___x_1934_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__12));
v___x_1935_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__13));
switch(v_code_1898_)
{
case 0:
{
lean_object* v___x_1936_; 
v___x_1936_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1936_;
goto v___jp_1903_;
}
case 1:
{
lean_object* v___x_1937_; 
v___x_1937_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1937_;
goto v___jp_1903_;
}
case 2:
{
lean_object* v___x_1938_; 
v___x_1938_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1938_;
goto v___jp_1903_;
}
case 3:
{
lean_object* v___x_1939_; 
v___x_1939_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1939_;
goto v___jp_1903_;
}
case 4:
{
lean_object* v___x_1940_; 
v___x_1940_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1940_;
goto v___jp_1903_;
}
case 5:
{
lean_object* v___x_1941_; 
v___x_1941_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1941_;
goto v___jp_1903_;
}
case 6:
{
lean_object* v___x_1942_; 
v___x_1942_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1942_;
goto v___jp_1903_;
}
case 7:
{
lean_object* v___x_1943_; 
v___x_1943_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1943_;
goto v___jp_1903_;
}
case 8:
{
lean_object* v___x_1944_; 
v___x_1944_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1944_;
goto v___jp_1903_;
}
case 9:
{
lean_object* v___x_1945_; 
v___x_1945_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1945_;
goto v___jp_1903_;
}
case 10:
{
lean_object* v___x_1946_; 
v___x_1946_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1946_;
goto v___jp_1903_;
}
case 11:
{
lean_object* v___x_1947_; 
v___x_1947_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61);
v___y_1904_ = v___x_1934_;
v___y_1905_ = v___x_1935_;
v___y_1906_ = v___x_1933_;
v___y_1907_ = v___x_1947_;
goto v___jp_1903_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: 
{
lean_dec(v___y_1848_);
goto _start;
}
}
v___jp_1850_:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; uint8_t v_tag_1855_; 
v___x_1853_ = lean_string_append(v___y_1851_, v___y_1852_);
lean_dec_ref(v___y_1852_);
v___x_1854_ = lean_mk_io_user_error(v___x_1853_);
v_tag_1855_ = 1;
struct lean_results_1 _res = {v___x_1854_, v_tag_1855_};
return _res;
}
}
else
{
uint8_t v_tag_1967_; 
lean_dec(v_expectedID_1843_);
v_tag_1967_ = 1;
struct lean_results_1 _res = {v___y_1848_, v_tag_1967_};
return _res;
}
}
else
{
uint8_t v_tag_1968_; 
lean_dec(v_expectedID_1843_);
v_tag_1968_ = 1;
struct lean_results_1 _res = {v___y_1846_, v_tag_1968_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1___boxed(lean_object* v_expectedID_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_){
_start:
{
lean_object* v_res_1972_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1(v_expectedID_1969_, v_a_1970_);
v_res_1972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1972_, 0, _res.v0);
}
lean_dec_ref(v_a_1970_);
return v_res_1972_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__2(lean_object* v_as_1973_, size_t v_sz_1974_, size_t v_i_1975_, lean_object* v_b_1976_, lean_object* v___y_1977_){
_start:
{
uint8_t v___x_1979_; 
v___x_1979_ = lean_usize_dec_lt(v_i_1975_, v_sz_1974_);
if (v___x_1979_ == 0)
{
uint8_t v_tag_1980_; 
v_tag_1980_ = 0;
struct lean_results_1 _res = {v_b_1976_, v_tag_1980_};
return _res;
}
else
{
lean_object* v_fst_1981_; lean_object* v_snd_1982_; lean_object* v_a_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___y_1986_; uint8_t v___y_1987_; 
v_fst_1981_ = lean_ctor_get(v_b_1976_, 0);
lean_inc(v_fst_1981_);
v_snd_1982_ = lean_ctor_get(v_b_1976_, 1);
lean_inc(v_snd_1982_);
lean_dec_ref(v_b_1976_);
v_a_1983_ = lean_array_uget_borrowed(v_as_1973_, v_i_1975_);
v___x_1984_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__3));
v___x_1985_ = lean_box(1);
lean_inc(v_a_1983_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go(v_fst_1981_, v_a_1983_, v___x_1984_, v___x_1985_, v___y_1977_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
if (v___y_1987_ == 0)
{
lean_object* v_fst_1988_; lean_object* v_snd_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_2001_; 
v_fst_1988_ = lean_ctor_get(v___y_1986_, 0);
v_snd_1989_ = lean_ctor_get(v___y_1986_, 1);
v_isSharedCheck_2001_ = !lean_is_exclusive(v___y_1986_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1991_ = v___y_1986_;
v_isShared_1992_ = v_isSharedCheck_2001_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_snd_1989_);
lean_inc(v_fst_1988_);
lean_dec(v___y_1986_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_2001_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
lean_object* v___x_1993_; lean_object* v___x_1995_; 
v___x_1993_ = lean_array_push(v_snd_1982_, v_fst_1988_);
if (v_isShared_1992_ == 0)
{
lean_ctor_set(v___x_1991_, 1, v___x_1993_);
lean_ctor_set(v___x_1991_, 0, v_snd_1989_);
v___x_1995_ = v___x_1991_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v_snd_1989_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v___x_1993_);
v___x_1995_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
size_t v___x_1996_; size_t v___x_1997_; 
v___x_1996_ = ((size_t)1ULL);
v___x_1997_ = lean_usize_add(v_i_1975_, v___x_1996_);
v_i_1975_ = v___x_1997_;
v_b_1976_ = v___x_1995_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2002_; 
lean_dec(v_snd_1982_);
v_tag_2002_ = 1;
struct lean_results_1 _res = {v___y_1986_, v_tag_2002_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__2___boxed(lean_object* v_as_2003_, lean_object* v_sz_2004_, lean_object* v_i_2005_, lean_object* v_b_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
size_t v_sz_boxed_2009_; size_t v_i_boxed_2010_; lean_object* v_res_2011_; 
v_sz_boxed_2009_ = lean_unbox_usize(v_sz_2004_);
lean_dec(v_sz_2004_);
v_i_boxed_2010_ = lean_unbox_usize(v_i_2005_);
lean_dec(v_i_2005_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__2(v_as_2003_, v_sz_boxed_2009_, v_i_boxed_2010_, v_b_2006_, v___y_2007_);
v_res_2011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2011_, 0, _res.v0);
}
lean_dec_ref(v___y_2007_);
lean_dec_ref(v_as_2003_);
return v_res_2011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0_spec__1(lean_object* v_v_2012_){
_start:
{
lean_object* v___x_2013_; 
v___x_2013_ = l_Lean_Lsp_instToJsonCallHierarchyPrepareParams_toJson(v_v_2012_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_2013_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0_spec__1___boxed(lean_object* v_v_2016_){
_start:
{
lean_object* v_res_2017_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0_spec__1(v_v_2016_);
v_res_2017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2017_, 0, _res.v0);
}
return v_res_2017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0(lean_object* v_h_2018_, lean_object* v_r_2019_){
_start:
{
lean_object* v_id_2021_; lean_object* v_method_2022_; lean_object* v_param_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2038_; 
v_id_2021_ = lean_ctor_get(v_r_2019_, 0);
v_method_2022_ = lean_ctor_get(v_r_2019_, 1);
v_param_2023_ = lean_ctor_get(v_r_2019_, 2);
v_isSharedCheck_2038_ = !lean_is_exclusive(v_r_2019_);
if (v_isSharedCheck_2038_ == 0)
{
v___x_2025_ = v_r_2019_;
v_isShared_2026_ = v_isSharedCheck_2038_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_param_2023_);
lean_inc(v_method_2022_);
lean_inc(v_id_2021_);
lean_dec(v_r_2019_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2038_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v___y_2028_; lean_object* v___y_2034_; uint8_t v___y_2035_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0_spec__1(v_param_2023_);
v___y_2034_ = _res.v0;
v___y_2035_ = _res.v1;
}
if (v___y_2035_ == 0)
{
lean_object* v___x_2036_; 
lean_dec(v___y_2034_);
v___x_2036_ = lean_box(0);
v___y_2028_ = v___x_2036_;
goto v___jp_2027_;
}
else
{
lean_object* v___x_2037_; 
v___x_2037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2037_, 0, v___y_2034_);
v___y_2028_ = v___x_2037_;
goto v___jp_2027_;
}
v___jp_2027_:
{
lean_object* v___x_2030_; 
if (v_isShared_2026_ == 0)
{
lean_ctor_set(v___x_2025_, 2, v___y_2028_);
v___x_2030_ = v___x_2025_;
goto v_reusejp_2029_;
}
else
{
lean_object* v_reuseFailAlloc_2033_; 
v_reuseFailAlloc_2033_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2033_, 0, v_id_2021_);
lean_ctor_set(v_reuseFailAlloc_2033_, 1, v_method_2022_);
lean_ctor_set(v_reuseFailAlloc_2033_, 2, v___y_2028_);
v___x_2030_ = v_reuseFailAlloc_2033_;
goto v_reusejp_2029_;
}
v_reusejp_2029_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_2018_, v___x_2030_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0___boxed(lean_object* v_h_2039_, lean_object* v_r_2040_, lean_object* v_a_2041_){
_start:
{
lean_object* v_res_2042_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0(v_h_2039_, v_r_2040_);
v_res_2042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2042_, 0, _res.v0);
}
return v_res_2042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0(lean_object* v_r_2043_, lean_object* v_a_2044_){
_start:
{
lean_object* v___y_2046_; uint8_t v___y_2047_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_2044_);
v___y_2046_ = _res.v0;
v___y_2047_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0_spec__0(v___y_2046_, v_r_2043_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0___boxed(lean_object* v_r_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_){
_start:
{
lean_object* v_res_2053_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0(v_r_2050_, v_a_2051_);
v_res_2053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2053_, 0, _res.v0);
}
lean_dec_ref(v_a_2051_);
return v_res_2053_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_expandIncomingCallHierarchy(lean_object* v_requestNo_2057_, lean_object* v_uri_2058_, lean_object* v_pos_2059_, lean_object* v_a_2060_){
_start:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___y_2067_; uint8_t v___y_2068_; 
lean_inc(v_requestNo_2057_);
v___x_2062_ = l_Lean_JsonNumber_fromNat(v_requestNo_2057_);
v___x_2063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2063_, 0, v___x_2062_);
v___x_2064_ = ((lean_object*)(l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__0));
v___x_2065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2065_, 0, v_uri_2058_);
lean_ctor_set(v___x_2065_, 1, v_pos_2059_);
lean_inc_ref(v___x_2063_);
v___x_2066_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2063_);
lean_ctor_set(v___x_2066_, 1, v___x_2064_);
lean_ctor_set(v___x_2066_, 2, v___x_2065_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0(v___x_2066_, v_a_2060_);
v___y_2067_ = _res.v0;
v___y_2068_ = _res.v1;
}
if (v___y_2068_ == 0)
{
lean_object* v___y_2069_; uint8_t v___y_2070_; 
lean_dec(v___y_2067_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1(v___x_2063_, v_a_2060_);
v___y_2069_ = _res.v0;
v___y_2070_ = _res.v1;
}
if (v___y_2070_ == 0)
{
lean_object* v_result_2071_; lean_object* v___x_2073_; uint8_t v_isShared_2074_; uint8_t v_isSharedCheck_2100_; 
v_result_2071_ = lean_ctor_get(v___y_2069_, 1);
v_isSharedCheck_2100_ = !lean_is_exclusive(v___y_2069_);
if (v_isSharedCheck_2100_ == 0)
{
lean_object* v_unused_2101_; 
v_unused_2101_ = lean_ctor_get(v___y_2069_, 0);
lean_dec(v_unused_2101_);
v___x_2073_ = v___y_2069_;
v_isShared_2074_ = v_isSharedCheck_2100_;
goto v_resetjp_2072_;
}
else
{
lean_inc(v_result_2071_);
lean_dec(v___y_2069_);
v___x_2073_ = lean_box(0);
v_isShared_2074_ = v_isSharedCheck_2100_;
goto v_resetjp_2072_;
}
v_resetjp_2072_:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___y_2078_; 
v___x_2075_ = lean_unsigned_to_nat(1u);
v___x_2076_ = lean_nat_add(v_requestNo_2057_, v___x_2075_);
lean_dec(v_requestNo_2057_);
if (!lean_is_scalar(v_result_2071_))
{
lean_object* v_val_2099_; 
v_val_2099_ = lean_ctor_get(v_result_2071_, 0);
lean_inc(v_val_2099_);
lean_dec_ref_known(v_result_2071_, 1);
v___y_2078_ = v_val_2099_;
goto v___jp_2077_;
}
else
{
lean_object* v___x_2098_; 
v___x_2098_ = ((lean_object*)(l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__1));
v___y_2078_ = v___x_2098_;
goto v___jp_2077_;
}
v___jp_2077_:
{
lean_object* v___x_2079_; lean_object* v___x_2081_; 
v___x_2079_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__1));
if (v_isShared_2074_ == 0)
{
lean_ctor_set(v___x_2073_, 1, v___x_2079_);
lean_ctor_set(v___x_2073_, 0, v___x_2076_);
v___x_2081_ = v___x_2073_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2076_);
lean_ctor_set(v_reuseFailAlloc_2097_, 1, v___x_2079_);
v___x_2081_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
size_t v_sz_2082_; size_t v___x_2083_; lean_object* v___y_2084_; uint8_t v___y_2085_; 
v_sz_2082_ = lean_array_size(v___y_2078_);
v___x_2083_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__2(v___y_2078_, v_sz_2082_, v___x_2083_, v___x_2081_, v_a_2060_);
v___y_2084_ = _res.v0;
v___y_2085_ = _res.v1;
}
lean_dec_ref(v___y_2078_);
if (v___y_2085_ == 0)
{
lean_object* v_fst_2086_; lean_object* v_snd_2087_; lean_object* v___x_2089_; uint8_t v_isShared_2090_; uint8_t v_isSharedCheck_2095_; 
v_fst_2086_ = lean_ctor_get(v___y_2084_, 0);
v_snd_2087_ = lean_ctor_get(v___y_2084_, 1);
v_isSharedCheck_2095_ = !lean_is_exclusive(v___y_2084_);
if (v_isSharedCheck_2095_ == 0)
{
v___x_2089_ = v___y_2084_;
v_isShared_2090_ = v_isSharedCheck_2095_;
goto v_resetjp_2088_;
}
else
{
lean_inc(v_snd_2087_);
lean_inc(v_fst_2086_);
lean_dec(v___y_2084_);
v___x_2089_ = lean_box(0);
v_isShared_2090_ = v_isSharedCheck_2095_;
goto v_resetjp_2088_;
}
v_resetjp_2088_:
{
lean_object* v___x_2092_; 
if (v_isShared_2090_ == 0)
{
lean_ctor_set(v___x_2089_, 1, v_fst_2086_);
lean_ctor_set(v___x_2089_, 0, v_snd_2087_);
v___x_2092_ = v___x_2089_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v_snd_2087_);
lean_ctor_set(v_reuseFailAlloc_2094_, 1, v_fst_2086_);
v___x_2092_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
uint8_t v_tag_2093_; 
v_tag_2093_ = 0;
struct lean_results_1 _res = {v___x_2092_, v_tag_2093_};
return _res;
}
}
}
else
{
uint8_t v_tag_2096_; 
v_tag_2096_ = 1;
struct lean_results_1 _res = {v___y_2084_, v_tag_2096_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2102_; 
lean_dec(v_requestNo_2057_);
v_tag_2102_ = 1;
struct lean_results_1 _res = {v___y_2069_, v_tag_2102_};
return _res;
}
}
else
{
uint8_t v_tag_2103_; 
lean_dec_ref_known(v___x_2063_, 1);
lean_dec(v_requestNo_2057_);
v_tag_2103_ = 1;
struct lean_results_1 _res = {v___y_2067_, v_tag_2103_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___boxed(lean_object* v_requestNo_2104_, lean_object* v_uri_2105_, lean_object* v_pos_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_){
_start:
{
lean_object* v_res_2109_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_expandIncomingCallHierarchy(v_requestNo_2104_, v_uri_2105_, v_pos_2106_, v_a_2107_);
v_res_2109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2109_, 0, _res.v0);
}
lean_dec_ref(v_a_2107_);
return v_res_2109_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4_spec__6(size_t v_sz_2110_, size_t v_i_2111_, lean_object* v_bs_2112_){
_start:
{
uint8_t v___x_2113_; 
v___x_2113_ = lean_usize_dec_lt(v_i_2111_, v_sz_2110_);
if (v___x_2113_ == 0)
{
uint8_t v_tag_2114_; 
v_tag_2114_ = 1;
struct lean_results_1 _res = {v_bs_2112_, v_tag_2114_};
return _res;
}
else
{
lean_object* v_v_2115_; lean_object* v___y_2116_; uint8_t v___y_2117_; 
v_v_2115_ = lean_array_uget_borrowed(v_bs_2112_, v_i_2111_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonCallHierarchyOutgoingCall_fromJson(v_v_2115_);
v___y_2116_ = _res.v0;
v___y_2117_ = _res.v1;
}
if (v___y_2117_ == 0)
{
uint8_t v_tag_2118_; 
lean_dec_ref(v_bs_2112_);
v_tag_2118_ = 0;
struct lean_results_1 _res = {v___y_2116_, v_tag_2118_};
return _res;
}
else
{
lean_object* v___x_2119_; lean_object* v_bs_x27_2120_; size_t v___x_2121_; size_t v___x_2122_; lean_object* v___x_2123_; 
v___x_2119_ = lean_unsigned_to_nat(0u);
v_bs_x27_2120_ = lean_array_uset(v_bs_2112_, v_i_2111_, v___x_2119_);
v___x_2121_ = ((size_t)1ULL);
v___x_2122_ = lean_usize_add(v_i_2111_, v___x_2121_);
v___x_2123_ = lean_array_uset(v_bs_x27_2120_, v_i_2111_, v___y_2116_);
v_i_2111_ = v___x_2122_;
v_bs_2112_ = v___x_2123_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v_sz_2126_, lean_object* v_i_2127_, lean_object* v_bs_2128_){
_start:
{
size_t v_sz_boxed_2129_; size_t v_i_boxed_2130_; lean_object* v_res_2131_; 
v_sz_boxed_2129_ = lean_unbox_usize(v_sz_2126_);
lean_dec(v_sz_2126_);
v_i_boxed_2130_ = lean_unbox_usize(v_i_2127_);
lean_dec(v_i_2127_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4_spec__6(v_sz_boxed_2129_, v_i_boxed_2130_, v_bs_2128_);
v_res_2131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2131_, 0, _res.v0);
}
return v_res_2131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4(lean_object* v_x_2132_){
_start:
{
if (lean_obj_tag(v_x_2132_) == 4)
{
lean_object* v_elems_2133_; size_t v_sz_2134_; size_t v___x_2135_; 
v_elems_2133_ = lean_ctor_get(v_x_2132_, 0);
lean_inc_ref(v_elems_2133_);
lean_dec_ref_known(v_x_2132_, 1);
v_sz_2134_ = lean_array_size(v_elems_2133_);
v___x_2135_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4_spec__6(v_sz_2134_, v___x_2135_, v_elems_2133_);
}
else
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; uint8_t v_tag_2144_; 
v___x_2138_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0));
v___x_2139_ = lean_unsigned_to_nat(80u);
v___x_2140_ = l_Lean_Json_pretty(v_x_2132_, v___x_2139_);
v___x_2141_ = lean_string_append(v___x_2138_, v___x_2140_);
lean_dec_ref(v___x_2140_);
v___x_2142_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_2143_ = lean_string_append(v___x_2141_, v___x_2142_);
v_tag_2144_ = 0;
struct lean_results_1 _res = {v___x_2143_, v_tag_2144_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4___boxed(lean_object* v_x_2145_){
_start:
{
lean_object* v_res_2146_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4(v_x_2145_);
v_res_2146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2146_, 0, _res.v0);
}
return v_res_2146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2(lean_object* v_x_2149_){
_start:
{
if (lean_obj_tag(v_x_2149_) == 0)
{
lean_object* v___x_2150_; 
v___x_2150_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2150_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2150_);
lean_dec_ref(v___x_2150_);
return _res;
}
else
{
lean_object* v___y_2151_; uint8_t v___y_2152_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2_spec__4(v_x_2149_);
v___y_2151_ = _res.v0;
v___y_2152_ = _res.v1;
}
if (v___y_2152_ == 0)
{
uint8_t v_tag_2153_; 
v_tag_2153_ = 0;
struct lean_results_1 _res = {v___y_2151_, v_tag_2153_};
return _res;
}
else
{
lean_object* v___x_2154_; uint8_t v_tag_2155_; 
v___x_2154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2154_, 0, v___y_2151_);
v_tag_2155_ = 1;
struct lean_results_1 _res = {v___x_2154_, v_tag_2155_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2___boxed(lean_object* v_x_2156_){
_start:
{
lean_object* v_res_2157_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2(v_x_2156_);
v_res_2157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2157_, 0, _res.v0);
}
return v_res_2157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1(lean_object* v_expectedID_2158_, lean_object* v_a_2159_){
_start:
{
lean_object* v___y_2161_; uint8_t v___y_2162_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_2159_);
v___y_2161_ = _res.v0;
v___y_2162_ = _res.v1;
}
if (v___y_2162_ == 0)
{
lean_object* v___y_2163_; uint8_t v___y_2164_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspMessage(v___y_2161_);
v___y_2163_ = _res.v0;
v___y_2164_ = _res.v1;
}
if (v___y_2164_ == 0)
{
lean_object* v___y_2166_; lean_object* v___y_2167_; 
switch(lean_obj_tag(v___y_2163_))
{
case 2:
{
lean_object* v_id_2171_; lean_object* v_result_2172_; lean_object* v___x_2174_; uint8_t v_isShared_2175_; uint8_t v_isSharedCheck_2211_; 
v_id_2171_ = lean_ctor_get(v___y_2163_, 0);
v_result_2172_ = lean_ctor_get(v___y_2163_, 1);
v_isSharedCheck_2211_ = !lean_is_exclusive(v___y_2163_);
if (v_isSharedCheck_2211_ == 0)
{
v___x_2174_ = v___y_2163_;
v_isShared_2175_ = v_isSharedCheck_2211_;
goto v_resetjp_2173_;
}
else
{
lean_inc(v_result_2172_);
lean_inc(v_id_2171_);
lean_dec(v___y_2163_);
v___x_2174_ = lean_box(0);
v_isShared_2175_ = v_isSharedCheck_2211_;
goto v_resetjp_2173_;
}
v_resetjp_2173_:
{
uint8_t v___x_2176_; 
v___x_2176_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_2171_, v_expectedID_2158_);
if (v___x_2176_ == 0)
{
lean_object* v___x_2177_; lean_object* v___y_2179_; 
lean_del_object(v___x_2174_);
lean_dec(v_result_2172_);
v___x_2177_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4));
switch(lean_obj_tag(v_expectedID_2158_))
{
case 0:
{
lean_object* v_s_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v_s_2190_ = lean_ctor_get(v_expectedID_2158_, 0);
lean_inc_ref(v_s_2190_);
lean_dec_ref_known(v_expectedID_2158_, 1);
v___x_2191_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_2192_ = lean_string_append(v___x_2191_, v_s_2190_);
lean_dec_ref(v_s_2190_);
v___x_2193_ = lean_string_append(v___x_2192_, v___x_2191_);
v___y_2179_ = v___x_2193_;
goto v___jp_2178_;
}
case 1:
{
lean_object* v_n_2194_; lean_object* v___x_2195_; 
v_n_2194_ = lean_ctor_get(v_expectedID_2158_, 0);
lean_inc_ref(v_n_2194_);
lean_dec_ref_known(v_expectedID_2158_, 1);
v___x_2195_ = l_Lean_JsonNumber_toString(v_n_2194_);
v___y_2179_ = v___x_2195_;
goto v___jp_2178_;
}
case 2:
{
lean_object* v___x_2196_; 
v___x_2196_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_2179_ = v___x_2196_;
goto v___jp_2178_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2178_:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2180_ = lean_string_append(v___x_2177_, v___y_2179_);
lean_dec_ref(v___y_2179_);
v___x_2181_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5));
v___x_2182_ = lean_string_append(v___x_2180_, v___x_2181_);
switch(lean_obj_tag(v_id_2171_))
{
case 0:
{
lean_object* v_s_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; 
v_s_2183_ = lean_ctor_get(v_id_2171_, 0);
lean_inc_ref(v_s_2183_);
lean_dec_ref_known(v_id_2171_, 1);
v___x_2184_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_2185_ = lean_string_append(v___x_2184_, v_s_2183_);
lean_dec_ref(v_s_2183_);
v___x_2186_ = lean_string_append(v___x_2185_, v___x_2184_);
v___y_2166_ = v___x_2182_;
v___y_2167_ = v___x_2186_;
goto v___jp_2165_;
}
case 1:
{
lean_object* v_n_2187_; lean_object* v___x_2188_; 
v_n_2187_ = lean_ctor_get(v_id_2171_, 0);
lean_inc_ref(v_n_2187_);
lean_dec_ref_known(v_id_2171_, 1);
v___x_2188_ = l_Lean_JsonNumber_toString(v_n_2187_);
v___y_2166_ = v___x_2182_;
v___y_2167_ = v___x_2188_;
goto v___jp_2165_;
}
case 2:
{
lean_object* v___x_2189_; 
v___x_2189_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_2166_ = v___x_2182_;
v___y_2167_ = v___x_2189_;
goto v___jp_2165_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___y_2197_; uint8_t v___y_2198_; 
lean_dec(v_id_2171_);
lean_inc(v_result_2172_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1_spec__2(v_result_2172_);
v___y_2197_ = _res.v0;
v___y_2198_ = _res.v1;
}
if (v___y_2198_ == 0)
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; uint8_t v_tag_2206_; 
lean_del_object(v___x_2174_);
lean_dec(v_expectedID_2158_);
v___x_2199_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__0));
v___x_2200_ = l_Lean_Json_compress(v_result_2172_);
v___x_2201_ = lean_string_append(v___x_2199_, v___x_2200_);
lean_dec_ref(v___x_2200_);
v___x_2202_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__1));
v___x_2203_ = lean_string_append(v___x_2201_, v___x_2202_);
v___x_2204_ = lean_string_append(v___x_2203_, v___y_2197_);
lean_dec(v___y_2197_);
v___x_2205_ = lean_mk_io_user_error(v___x_2204_);
v_tag_2206_ = 1;
struct lean_results_1 _res = {v___x_2205_, v_tag_2206_};
return _res;
}
else
{
lean_object* v___x_2208_; 
lean_dec(v_result_2172_);
if (v_isShared_2175_ == 0)
{
lean_ctor_set_tag(v___x_2174_, 0);
lean_ctor_set(v___x_2174_, 1, v___y_2197_);
lean_ctor_set(v___x_2174_, 0, v_expectedID_2158_);
v___x_2208_ = v___x_2174_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v_expectedID_2158_);
lean_ctor_set(v_reuseFailAlloc_2210_, 1, v___y_2197_);
v___x_2208_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
uint8_t v_tag_2209_; 
v_tag_2209_ = 0;
struct lean_results_1 _res = {v___x_2208_, v_tag_2209_};
return _res;
}
}
}
}
}
case 3:
{
lean_object* v_id_2212_; uint8_t v_code_2213_; lean_object* v_message_2214_; lean_object* v_data_x3f_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___y_2219_; lean_object* v___y_2220_; lean_object* v___y_2221_; lean_object* v___y_2222_; lean_object* v___x_2245_; lean_object* v___y_2247_; 
lean_dec(v_expectedID_2158_);
v_id_2212_ = lean_ctor_get(v___y_2163_, 0);
lean_inc(v_id_2212_);
v_code_2213_ = lean_ctor_get_uint8(v___y_2163_, sizeof(void*)*3);
v_message_2214_ = lean_ctor_get(v___y_2163_, 1);
lean_inc_ref(v_message_2214_);
v_data_x3f_2215_ = lean_ctor_get(v___y_2163_, 2);
lean_inc(v_data_x3f_2215_);
lean_dec_ref_known(v___y_2163_, 3);
v___x_2216_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__2));
v___x_2217_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__7));
v___x_2245_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__11));
switch(lean_obj_tag(v_id_2212_))
{
case 0:
{
lean_object* v_s_2263_; lean_object* v___x_2265_; uint8_t v_isShared_2266_; uint8_t v_isSharedCheck_2270_; 
v_s_2263_ = lean_ctor_get(v_id_2212_, 0);
v_isSharedCheck_2270_ = !lean_is_exclusive(v_id_2212_);
if (v_isSharedCheck_2270_ == 0)
{
v___x_2265_ = v_id_2212_;
v_isShared_2266_ = v_isSharedCheck_2270_;
goto v_resetjp_2264_;
}
else
{
lean_inc(v_s_2263_);
lean_dec(v_id_2212_);
v___x_2265_ = lean_box(0);
v_isShared_2266_ = v_isSharedCheck_2270_;
goto v_resetjp_2264_;
}
v_resetjp_2264_:
{
lean_object* v___x_2268_; 
if (v_isShared_2266_ == 0)
{
lean_ctor_set_tag(v___x_2265_, 3);
v___x_2268_ = v___x_2265_;
goto v_reusejp_2267_;
}
else
{
lean_object* v_reuseFailAlloc_2269_; 
v_reuseFailAlloc_2269_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2269_, 0, v_s_2263_);
v___x_2268_ = v_reuseFailAlloc_2269_;
goto v_reusejp_2267_;
}
v_reusejp_2267_:
{
v___y_2247_ = v___x_2268_;
goto v___jp_2246_;
}
}
}
case 1:
{
lean_object* v_n_2271_; lean_object* v___x_2273_; uint8_t v_isShared_2274_; uint8_t v_isSharedCheck_2278_; 
v_n_2271_ = lean_ctor_get(v_id_2212_, 0);
v_isSharedCheck_2278_ = !lean_is_exclusive(v_id_2212_);
if (v_isSharedCheck_2278_ == 0)
{
v___x_2273_ = v_id_2212_;
v_isShared_2274_ = v_isSharedCheck_2278_;
goto v_resetjp_2272_;
}
else
{
lean_inc(v_n_2271_);
lean_dec(v_id_2212_);
v___x_2273_ = lean_box(0);
v_isShared_2274_ = v_isSharedCheck_2278_;
goto v_resetjp_2272_;
}
v_resetjp_2272_:
{
lean_object* v___x_2276_; 
if (v_isShared_2274_ == 0)
{
lean_ctor_set_tag(v___x_2273_, 2);
v___x_2276_ = v___x_2273_;
goto v_reusejp_2275_;
}
else
{
lean_object* v_reuseFailAlloc_2277_; 
v_reuseFailAlloc_2277_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2277_, 0, v_n_2271_);
v___x_2276_ = v_reuseFailAlloc_2277_;
goto v_reusejp_2275_;
}
v_reusejp_2275_:
{
v___y_2247_ = v___x_2276_;
goto v___jp_2246_;
}
}
}
case 2:
{
lean_object* v___x_2279_; 
v___x_2279_ = lean_box(0);
v___y_2247_ = v___x_2279_;
goto v___jp_2246_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2218_:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; uint8_t v_tag_2244_; 
lean_inc(v___y_2222_);
lean_inc_ref(v___y_2220_);
v___x_2223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2223_, 0, v___y_2220_);
lean_ctor_set(v___x_2223_, 1, v___y_2222_);
v___x_2224_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__8));
v___x_2225_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2225_, 0, v_message_2214_);
v___x_2226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2226_, 0, v___x_2224_);
lean_ctor_set(v___x_2226_, 1, v___x_2225_);
v___x_2227_ = lean_box(0);
v___x_2228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2226_);
lean_ctor_set(v___x_2228_, 1, v___x_2227_);
v___x_2229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2229_, 0, v___x_2223_);
lean_ctor_set(v___x_2229_, 1, v___x_2228_);
v___x_2230_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__9));
v___x_2231_ = l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4(v___x_2230_, v_data_x3f_2215_);
lean_dec(v_data_x3f_2215_);
v___x_2232_ = l_List_appendTR___redArg(v___x_2229_, v___x_2231_);
v___x_2233_ = l_Lean_Json_mkObj(v___x_2232_);
lean_dec(v___x_2232_);
lean_inc_ref(v___y_2219_);
v___x_2234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2234_, 0, v___y_2219_);
lean_ctor_set(v___x_2234_, 1, v___x_2233_);
v___x_2235_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2235_, 0, v___x_2234_);
lean_ctor_set(v___x_2235_, 1, v___x_2227_);
v___x_2236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___y_2221_);
lean_ctor_set(v___x_2236_, 1, v___x_2235_);
v___x_2237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2237_, 0, v___x_2217_);
lean_ctor_set(v___x_2237_, 1, v___x_2236_);
v___x_2238_ = l_Lean_Json_mkObj(v___x_2237_);
lean_dec_ref_known(v___x_2237_, 2);
v___x_2239_ = l_Lean_Json_compress(v___x_2238_);
v___x_2240_ = lean_string_append(v___x_2216_, v___x_2239_);
lean_dec_ref(v___x_2239_);
v___x_2241_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_2242_ = lean_string_append(v___x_2240_, v___x_2241_);
v___x_2243_ = lean_mk_io_user_error(v___x_2242_);
v_tag_2244_ = 1;
struct lean_results_1 _res = {v___x_2243_, v_tag_2244_};
return _res;
}
v___jp_2246_:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; 
v___x_2248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2248_, 0, v___x_2245_);
lean_ctor_set(v___x_2248_, 1, v___y_2247_);
v___x_2249_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__12));
v___x_2250_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__13));
switch(v_code_2213_)
{
case 0:
{
lean_object* v___x_2251_; 
v___x_2251_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2251_;
goto v___jp_2218_;
}
case 1:
{
lean_object* v___x_2252_; 
v___x_2252_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2252_;
goto v___jp_2218_;
}
case 2:
{
lean_object* v___x_2253_; 
v___x_2253_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2253_;
goto v___jp_2218_;
}
case 3:
{
lean_object* v___x_2254_; 
v___x_2254_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2254_;
goto v___jp_2218_;
}
case 4:
{
lean_object* v___x_2255_; 
v___x_2255_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2255_;
goto v___jp_2218_;
}
case 5:
{
lean_object* v___x_2256_; 
v___x_2256_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2256_;
goto v___jp_2218_;
}
case 6:
{
lean_object* v___x_2257_; 
v___x_2257_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2257_;
goto v___jp_2218_;
}
case 7:
{
lean_object* v___x_2258_; 
v___x_2258_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2258_;
goto v___jp_2218_;
}
case 8:
{
lean_object* v___x_2259_; 
v___x_2259_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2259_;
goto v___jp_2218_;
}
case 9:
{
lean_object* v___x_2260_; 
v___x_2260_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2260_;
goto v___jp_2218_;
}
case 10:
{
lean_object* v___x_2261_; 
v___x_2261_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2261_;
goto v___jp_2218_;
}
case 11:
{
lean_object* v___x_2262_; 
v___x_2262_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61);
v___y_2219_ = v___x_2249_;
v___y_2220_ = v___x_2250_;
v___y_2221_ = v___x_2248_;
v___y_2222_ = v___x_2262_;
goto v___jp_2218_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: 
{
lean_dec(v___y_2163_);
goto _start;
}
}
v___jp_2165_:
{
lean_object* v___x_2168_; lean_object* v___x_2169_; uint8_t v_tag_2170_; 
v___x_2168_ = lean_string_append(v___y_2166_, v___y_2167_);
lean_dec_ref(v___y_2167_);
v___x_2169_ = lean_mk_io_user_error(v___x_2168_);
v_tag_2170_ = 1;
struct lean_results_1 _res = {v___x_2169_, v_tag_2170_};
return _res;
}
}
else
{
uint8_t v_tag_2282_; 
lean_dec(v_expectedID_2158_);
v_tag_2282_ = 1;
struct lean_results_1 _res = {v___y_2163_, v_tag_2282_};
return _res;
}
}
else
{
uint8_t v_tag_2283_; 
lean_dec(v_expectedID_2158_);
v_tag_2283_ = 1;
struct lean_results_1 _res = {v___y_2161_, v_tag_2283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1___boxed(lean_object* v_expectedID_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_){
_start:
{
lean_object* v_res_2287_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1(v_expectedID_2284_, v_a_2285_);
v_res_2287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2287_, 0, _res.v0);
}
lean_dec_ref(v_a_2285_);
return v_res_2287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0_spec__1(lean_object* v_v_2288_){
_start:
{
lean_object* v___x_2289_; 
v___x_2289_ = l_Lean_Lsp_instToJsonCallHierarchyOutgoingCallsParams_toJson(v_v_2288_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_2289_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0_spec__1___boxed(lean_object* v_v_2292_){
_start:
{
lean_object* v_res_2293_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0_spec__1(v_v_2292_);
v_res_2293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2293_, 0, _res.v0);
}
return v_res_2293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0(lean_object* v_h_2294_, lean_object* v_r_2295_){
_start:
{
lean_object* v_id_2297_; lean_object* v_method_2298_; lean_object* v_param_2299_; lean_object* v___x_2301_; uint8_t v_isShared_2302_; uint8_t v_isSharedCheck_2314_; 
v_id_2297_ = lean_ctor_get(v_r_2295_, 0);
v_method_2298_ = lean_ctor_get(v_r_2295_, 1);
v_param_2299_ = lean_ctor_get(v_r_2295_, 2);
v_isSharedCheck_2314_ = !lean_is_exclusive(v_r_2295_);
if (v_isSharedCheck_2314_ == 0)
{
v___x_2301_ = v_r_2295_;
v_isShared_2302_ = v_isSharedCheck_2314_;
goto v_resetjp_2300_;
}
else
{
lean_inc(v_param_2299_);
lean_inc(v_method_2298_);
lean_inc(v_id_2297_);
lean_dec(v_r_2295_);
v___x_2301_ = lean_box(0);
v_isShared_2302_ = v_isSharedCheck_2314_;
goto v_resetjp_2300_;
}
v_resetjp_2300_:
{
lean_object* v___y_2304_; lean_object* v___y_2310_; uint8_t v___y_2311_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0_spec__1(v_param_2299_);
v___y_2310_ = _res.v0;
v___y_2311_ = _res.v1;
}
if (v___y_2311_ == 0)
{
lean_object* v___x_2312_; 
lean_dec(v___y_2310_);
v___x_2312_ = lean_box(0);
v___y_2304_ = v___x_2312_;
goto v___jp_2303_;
}
else
{
lean_object* v___x_2313_; 
v___x_2313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2313_, 0, v___y_2310_);
v___y_2304_ = v___x_2313_;
goto v___jp_2303_;
}
v___jp_2303_:
{
lean_object* v___x_2306_; 
if (v_isShared_2302_ == 0)
{
lean_ctor_set(v___x_2301_, 2, v___y_2304_);
v___x_2306_ = v___x_2301_;
goto v_reusejp_2305_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_id_2297_);
lean_ctor_set(v_reuseFailAlloc_2309_, 1, v_method_2298_);
lean_ctor_set(v_reuseFailAlloc_2309_, 2, v___y_2304_);
v___x_2306_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2305_;
}
v_reusejp_2305_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_2294_, v___x_2306_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0___boxed(lean_object* v_h_2315_, lean_object* v_r_2316_, lean_object* v_a_2317_){
_start:
{
lean_object* v_res_2318_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0(v_h_2315_, v_r_2316_);
v_res_2318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2318_, 0, _res.v0);
}
return v_res_2318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0(lean_object* v_r_2319_, lean_object* v_a_2320_){
_start:
{
lean_object* v___y_2322_; uint8_t v___y_2323_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_2320_);
v___y_2322_ = _res.v0;
v___y_2323_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0_spec__0(v___y_2322_, v_r_2319_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0___boxed(lean_object* v_r_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_){
_start:
{
lean_object* v_res_2329_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0(v_r_2326_, v_a_2327_);
v_res_2329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2329_, 0, _res.v0);
}
lean_dec_ref(v_a_2327_);
return v_res_2329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go(lean_object* v_requestNo_2333_, lean_object* v_item_2334_, lean_object* v_fromRanges_2335_, lean_object* v_visited_2336_, lean_object* v_a_2337_){
_start:
{
lean_object* v_name_2339_; uint8_t v___x_2340_; 
v_name_2339_ = lean_ctor_get(v_item_2334_, 0);
v___x_2340_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg(v_name_2339_, v_visited_2336_);
if (v___x_2340_ == 0)
{
lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___y_2345_; uint8_t v___y_2346_; 
lean_inc(v_requestNo_2333_);
v___x_2341_ = l_Lean_JsonNumber_fromNat(v_requestNo_2333_);
v___x_2342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2341_);
v___x_2343_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___closed__0));
lean_inc_ref(v_item_2334_);
lean_inc_ref(v___x_2342_);
v___x_2344_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2342_);
lean_ctor_set(v___x_2344_, 1, v___x_2343_);
lean_ctor_set(v___x_2344_, 2, v_item_2334_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__0(v___x_2344_, v_a_2337_);
v___y_2345_ = _res.v0;
v___y_2346_ = _res.v1;
}
if (v___y_2346_ == 0)
{
lean_object* v___y_2347_; uint8_t v___y_2348_; 
lean_dec(v___y_2345_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__1(v___x_2342_, v_a_2337_);
v___y_2347_ = _res.v0;
v___y_2348_ = _res.v1;
}
if (v___y_2348_ == 0)
{
lean_object* v_result_2349_; lean_object* v___x_2351_; uint8_t v_isShared_2352_; uint8_t v_isSharedCheck_2381_; 
v_result_2349_ = lean_ctor_get(v___y_2347_, 1);
v_isSharedCheck_2381_ = !lean_is_exclusive(v___y_2347_);
if (v_isSharedCheck_2381_ == 0)
{
lean_object* v_unused_2382_; 
v_unused_2382_ = lean_ctor_get(v___y_2347_, 0);
lean_dec(v_unused_2382_);
v___x_2351_ = v___y_2347_;
v_isShared_2352_ = v_isSharedCheck_2381_;
goto v_resetjp_2350_;
}
else
{
lean_inc(v_result_2349_);
lean_dec(v___y_2347_);
v___x_2351_ = lean_box(0);
v_isShared_2352_ = v_isSharedCheck_2381_;
goto v_resetjp_2350_;
}
v_resetjp_2350_:
{
lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___y_2358_; 
v___x_2353_ = lean_box(0);
lean_inc_ref(v_name_2339_);
v___x_2354_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4___redArg(v_name_2339_, v___x_2353_, v_visited_2336_);
v___x_2355_ = lean_unsigned_to_nat(1u);
v___x_2356_ = lean_nat_add(v_requestNo_2333_, v___x_2355_);
lean_dec(v_requestNo_2333_);
if (!lean_is_scalar(v_result_2349_))
{
lean_object* v_val_2380_; 
v_val_2380_ = lean_ctor_get(v_result_2349_, 0);
lean_inc(v_val_2380_);
lean_dec_ref_known(v_result_2349_, 1);
v___y_2358_ = v_val_2380_;
goto v___jp_2357_;
}
else
{
lean_object* v___x_2379_; 
v___x_2379_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___closed__1));
v___y_2358_ = v___x_2379_;
goto v___jp_2357_;
}
v___jp_2357_:
{
lean_object* v___x_2359_; lean_object* v___x_2361_; 
v___x_2359_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__1));
if (v_isShared_2352_ == 0)
{
lean_ctor_set(v___x_2351_, 1, v___x_2359_);
lean_ctor_set(v___x_2351_, 0, v___x_2356_);
v___x_2361_ = v___x_2351_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v___x_2356_);
lean_ctor_set(v_reuseFailAlloc_2378_, 1, v___x_2359_);
v___x_2361_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
size_t v_sz_2362_; size_t v___x_2363_; lean_object* v___y_2364_; uint8_t v___y_2365_; 
v_sz_2362_ = lean_array_size(v___y_2358_);
v___x_2363_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__2(v___x_2354_, v___y_2358_, v_sz_2362_, v___x_2363_, v___x_2361_, v_a_2337_);
v___y_2364_ = _res.v0;
v___y_2365_ = _res.v1;
}
lean_dec_ref(v___y_2358_);
if (v___y_2365_ == 0)
{
lean_object* v_fst_2366_; lean_object* v_snd_2367_; lean_object* v___x_2369_; uint8_t v_isShared_2370_; uint8_t v_isSharedCheck_2376_; 
v_fst_2366_ = lean_ctor_get(v___y_2364_, 0);
v_snd_2367_ = lean_ctor_get(v___y_2364_, 1);
v_isSharedCheck_2376_ = !lean_is_exclusive(v___y_2364_);
if (v_isSharedCheck_2376_ == 0)
{
v___x_2369_ = v___y_2364_;
v_isShared_2370_ = v_isSharedCheck_2376_;
goto v_resetjp_2368_;
}
else
{
lean_inc(v_snd_2367_);
lean_inc(v_fst_2366_);
lean_dec(v___y_2364_);
v___x_2369_ = lean_box(0);
v_isShared_2370_ = v_isSharedCheck_2376_;
goto v_resetjp_2368_;
}
v_resetjp_2368_:
{
lean_object* v___x_2371_; lean_object* v___x_2373_; 
v___x_2371_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2371_, 0, v_item_2334_);
lean_ctor_set(v___x_2371_, 1, v_fromRanges_2335_);
lean_ctor_set(v___x_2371_, 2, v_snd_2367_);
if (v_isShared_2370_ == 0)
{
lean_ctor_set(v___x_2369_, 1, v_fst_2366_);
lean_ctor_set(v___x_2369_, 0, v___x_2371_);
v___x_2373_ = v___x_2369_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2375_; 
v_reuseFailAlloc_2375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2375_, 0, v___x_2371_);
lean_ctor_set(v_reuseFailAlloc_2375_, 1, v_fst_2366_);
v___x_2373_ = v_reuseFailAlloc_2375_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
uint8_t v_tag_2374_; 
v_tag_2374_ = 0;
struct lean_results_1 _res = {v___x_2373_, v_tag_2374_};
return _res;
}
}
}
else
{
uint8_t v_tag_2377_; 
lean_dec_ref(v_fromRanges_2335_);
lean_dec_ref(v_item_2334_);
v_tag_2377_ = 1;
struct lean_results_1 _res = {v___y_2364_, v_tag_2377_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2383_; 
lean_dec(v_visited_2336_);
lean_dec_ref(v_fromRanges_2335_);
lean_dec_ref(v_item_2334_);
lean_dec(v_requestNo_2333_);
v_tag_2383_ = 1;
struct lean_results_1 _res = {v___y_2347_, v_tag_2383_};
return _res;
}
}
else
{
uint8_t v_tag_2384_; 
lean_dec_ref_known(v___x_2342_, 1);
lean_dec(v_visited_2336_);
lean_dec_ref(v_fromRanges_2335_);
lean_dec_ref(v_item_2334_);
lean_dec(v_requestNo_2333_);
v_tag_2384_ = 1;
struct lean_results_1 _res = {v___y_2345_, v_tag_2384_};
return _res;
}
}
else
{
lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; uint8_t v_tag_2388_; 
lean_dec(v_visited_2336_);
lean_dec_ref(v_fromRanges_2335_);
v___x_2385_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__3));
v___x_2386_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2386_, 0, v_item_2334_);
lean_ctor_set(v___x_2386_, 1, v___x_2385_);
lean_ctor_set(v___x_2386_, 2, v___x_2385_);
v___x_2387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2387_, 0, v___x_2386_);
lean_ctor_set(v___x_2387_, 1, v_requestNo_2333_);
v_tag_2388_ = 0;
struct lean_results_1 _res = {v___x_2387_, v_tag_2388_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__2(lean_object* v___x_2389_, lean_object* v_as_2390_, size_t v_sz_2391_, size_t v_i_2392_, lean_object* v_b_2393_, lean_object* v___y_2394_){
_start:
{
uint8_t v___x_2396_; 
v___x_2396_ = lean_usize_dec_lt(v_i_2392_, v_sz_2391_);
if (v___x_2396_ == 0)
{
uint8_t v_tag_2397_; 
lean_dec(v___x_2389_);
v_tag_2397_ = 0;
struct lean_results_1 _res = {v_b_2393_, v_tag_2397_};
return _res;
}
else
{
lean_object* v_fst_2398_; lean_object* v_snd_2399_; lean_object* v_a_2400_; lean_object* v_to_2401_; lean_object* v_fromRanges_2402_; lean_object* v___y_2403_; uint8_t v___y_2404_; 
v_fst_2398_ = lean_ctor_get(v_b_2393_, 0);
lean_inc(v_fst_2398_);
v_snd_2399_ = lean_ctor_get(v_b_2393_, 1);
lean_inc(v_snd_2399_);
lean_dec_ref(v_b_2393_);
v_a_2400_ = lean_array_uget_borrowed(v_as_2390_, v_i_2392_);
v_to_2401_ = lean_ctor_get(v_a_2400_, 0);
v_fromRanges_2402_ = lean_ctor_get(v_a_2400_, 1);
lean_inc(v___x_2389_);
lean_inc_ref(v_fromRanges_2402_);
lean_inc_ref(v_to_2401_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go(v_fst_2398_, v_to_2401_, v_fromRanges_2402_, v___x_2389_, v___y_2394_);
v___y_2403_ = _res.v0;
v___y_2404_ = _res.v1;
}
if (v___y_2404_ == 0)
{
lean_object* v_fst_2405_; lean_object* v_snd_2406_; lean_object* v___x_2408_; uint8_t v_isShared_2409_; uint8_t v_isSharedCheck_2418_; 
v_fst_2405_ = lean_ctor_get(v___y_2403_, 0);
v_snd_2406_ = lean_ctor_get(v___y_2403_, 1);
v_isSharedCheck_2418_ = !lean_is_exclusive(v___y_2403_);
if (v_isSharedCheck_2418_ == 0)
{
v___x_2408_ = v___y_2403_;
v_isShared_2409_ = v_isSharedCheck_2418_;
goto v_resetjp_2407_;
}
else
{
lean_inc(v_snd_2406_);
lean_inc(v_fst_2405_);
lean_dec(v___y_2403_);
v___x_2408_ = lean_box(0);
v_isShared_2409_ = v_isSharedCheck_2418_;
goto v_resetjp_2407_;
}
v_resetjp_2407_:
{
lean_object* v___x_2410_; lean_object* v___x_2412_; 
v___x_2410_ = lean_array_push(v_snd_2399_, v_fst_2405_);
if (v_isShared_2409_ == 0)
{
lean_ctor_set(v___x_2408_, 1, v___x_2410_);
lean_ctor_set(v___x_2408_, 0, v_snd_2406_);
v___x_2412_ = v___x_2408_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v_snd_2406_);
lean_ctor_set(v_reuseFailAlloc_2417_, 1, v___x_2410_);
v___x_2412_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
size_t v___x_2413_; size_t v___x_2414_; 
v___x_2413_ = ((size_t)1ULL);
v___x_2414_ = lean_usize_add(v_i_2392_, v___x_2413_);
v_i_2392_ = v___x_2414_;
v_b_2393_ = v___x_2412_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2419_; 
lean_dec(v_snd_2399_);
lean_dec(v___x_2389_);
v_tag_2419_ = 1;
struct lean_results_1 _res = {v___y_2403_, v_tag_2419_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__2___boxed(lean_object* v___x_2420_, lean_object* v_as_2421_, lean_object* v_sz_2422_, lean_object* v_i_2423_, lean_object* v_b_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_){
_start:
{
size_t v_sz_boxed_2427_; size_t v_i_boxed_2428_; lean_object* v_res_2429_; 
v_sz_boxed_2427_ = lean_unbox_usize(v_sz_2422_);
lean_dec(v_sz_2422_);
v_i_boxed_2428_ = lean_unbox_usize(v_i_2423_);
lean_dec(v_i_2423_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go_spec__2(v___x_2420_, v_as_2421_, v_sz_boxed_2427_, v_i_boxed_2428_, v_b_2424_, v___y_2425_);
v_res_2429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2429_, 0, _res.v0);
}
lean_dec_ref(v___y_2425_);
lean_dec_ref(v_as_2421_);
return v_res_2429_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go___boxed(lean_object* v_requestNo_2430_, lean_object* v_item_2431_, lean_object* v_fromRanges_2432_, lean_object* v_visited_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_){
_start:
{
lean_object* v_res_2436_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go(v_requestNo_2430_, v_item_2431_, v_fromRanges_2432_, v_visited_2433_, v_a_2434_);
v_res_2436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2436_, 0, _res.v0);
}
lean_dec_ref(v_a_2434_);
return v_res_2436_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandOutgoingCallHierarchy_spec__0(lean_object* v_as_2437_, size_t v_sz_2438_, size_t v_i_2439_, lean_object* v_b_2440_, lean_object* v___y_2441_){
_start:
{
uint8_t v___x_2443_; 
v___x_2443_ = lean_usize_dec_lt(v_i_2439_, v_sz_2438_);
if (v___x_2443_ == 0)
{
uint8_t v_tag_2444_; 
v_tag_2444_ = 0;
struct lean_results_1 _res = {v_b_2440_, v_tag_2444_};
return _res;
}
else
{
lean_object* v_fst_2445_; lean_object* v_snd_2446_; lean_object* v_a_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___y_2450_; uint8_t v___y_2451_; 
v_fst_2445_ = lean_ctor_get(v_b_2440_, 0);
lean_inc(v_fst_2445_);
v_snd_2446_ = lean_ctor_get(v_b_2440_, 1);
lean_inc(v_snd_2446_);
lean_dec_ref(v_b_2440_);
v_a_2447_ = lean_array_uget_borrowed(v_as_2437_, v_i_2439_);
v___x_2448_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__3));
v___x_2449_ = lean_box(1);
lean_inc(v_a_2447_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandOutgoingCallHierarchy_go(v_fst_2445_, v_a_2447_, v___x_2448_, v___x_2449_, v___y_2441_);
v___y_2450_ = _res.v0;
v___y_2451_ = _res.v1;
}
if (v___y_2451_ == 0)
{
lean_object* v_fst_2452_; lean_object* v_snd_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2465_; 
v_fst_2452_ = lean_ctor_get(v___y_2450_, 0);
v_snd_2453_ = lean_ctor_get(v___y_2450_, 1);
v_isSharedCheck_2465_ = !lean_is_exclusive(v___y_2450_);
if (v_isSharedCheck_2465_ == 0)
{
v___x_2455_ = v___y_2450_;
v_isShared_2456_ = v_isSharedCheck_2465_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_snd_2453_);
lean_inc(v_fst_2452_);
lean_dec(v___y_2450_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2465_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
lean_object* v___x_2457_; lean_object* v___x_2459_; 
v___x_2457_ = lean_array_push(v_snd_2446_, v_fst_2452_);
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 1, v___x_2457_);
lean_ctor_set(v___x_2455_, 0, v_snd_2453_);
v___x_2459_ = v___x_2455_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2464_; 
v_reuseFailAlloc_2464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2464_, 0, v_snd_2453_);
lean_ctor_set(v_reuseFailAlloc_2464_, 1, v___x_2457_);
v___x_2459_ = v_reuseFailAlloc_2464_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
size_t v___x_2460_; size_t v___x_2461_; 
v___x_2460_ = ((size_t)1ULL);
v___x_2461_ = lean_usize_add(v_i_2439_, v___x_2460_);
v_i_2439_ = v___x_2461_;
v_b_2440_ = v___x_2459_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2466_; 
lean_dec(v_snd_2446_);
v_tag_2466_ = 1;
struct lean_results_1 _res = {v___y_2450_, v_tag_2466_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandOutgoingCallHierarchy_spec__0___boxed(lean_object* v_as_2467_, lean_object* v_sz_2468_, lean_object* v_i_2469_, lean_object* v_b_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_){
_start:
{
size_t v_sz_boxed_2473_; size_t v_i_boxed_2474_; lean_object* v_res_2475_; 
v_sz_boxed_2473_ = lean_unbox_usize(v_sz_2468_);
lean_dec(v_sz_2468_);
v_i_boxed_2474_ = lean_unbox_usize(v_i_2469_);
lean_dec(v_i_2469_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandOutgoingCallHierarchy_spec__0(v_as_2467_, v_sz_boxed_2473_, v_i_boxed_2474_, v_b_2470_, v___y_2471_);
v_res_2475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2475_, 0, _res.v0);
}
lean_dec_ref(v___y_2471_);
lean_dec_ref(v_as_2467_);
return v_res_2475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_expandOutgoingCallHierarchy(lean_object* v_requestNo_2476_, lean_object* v_uri_2477_, lean_object* v_pos_2478_, lean_object* v_a_2479_){
_start:
{
lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___y_2486_; uint8_t v___y_2487_; 
lean_inc(v_requestNo_2476_);
v___x_2481_ = l_Lean_JsonNumber_fromNat(v_requestNo_2476_);
v___x_2482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2481_);
v___x_2483_ = ((lean_object*)(l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__0));
v___x_2484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2484_, 0, v_uri_2477_);
lean_ctor_set(v___x_2484_, 1, v_pos_2478_);
lean_inc_ref(v___x_2482_);
v___x_2485_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2485_, 0, v___x_2482_);
lean_ctor_set(v___x_2485_, 1, v___x_2483_);
lean_ctor_set(v___x_2485_, 2, v___x_2484_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__0(v___x_2485_, v_a_2479_);
v___y_2486_ = _res.v0;
v___y_2487_ = _res.v1;
}
if (v___y_2487_ == 0)
{
lean_object* v___y_2488_; uint8_t v___y_2489_; 
lean_dec(v___y_2486_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandIncomingCallHierarchy_spec__1(v___x_2482_, v_a_2479_);
v___y_2488_ = _res.v0;
v___y_2489_ = _res.v1;
}
if (v___y_2489_ == 0)
{
lean_object* v_result_2490_; lean_object* v___x_2492_; uint8_t v_isShared_2493_; uint8_t v_isSharedCheck_2519_; 
v_result_2490_ = lean_ctor_get(v___y_2488_, 1);
v_isSharedCheck_2519_ = !lean_is_exclusive(v___y_2488_);
if (v_isSharedCheck_2519_ == 0)
{
lean_object* v_unused_2520_; 
v_unused_2520_ = lean_ctor_get(v___y_2488_, 0);
lean_dec(v_unused_2520_);
v___x_2492_ = v___y_2488_;
v_isShared_2493_ = v_isSharedCheck_2519_;
goto v_resetjp_2491_;
}
else
{
lean_inc(v_result_2490_);
lean_dec(v___y_2488_);
v___x_2492_ = lean_box(0);
v_isShared_2493_ = v_isSharedCheck_2519_;
goto v_resetjp_2491_;
}
v_resetjp_2491_:
{
lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___y_2497_; 
v___x_2494_ = lean_unsigned_to_nat(1u);
v___x_2495_ = lean_nat_add(v_requestNo_2476_, v___x_2494_);
lean_dec(v_requestNo_2476_);
if (!lean_is_scalar(v_result_2490_))
{
lean_object* v_val_2518_; 
v_val_2518_ = lean_ctor_get(v_result_2490_, 0);
lean_inc(v_val_2518_);
lean_dec_ref_known(v_result_2490_, 1);
v___y_2497_ = v_val_2518_;
goto v___jp_2496_;
}
else
{
lean_object* v___x_2517_; 
v___x_2517_ = ((lean_object*)(l_Lean_Lsp_Ipc_expandIncomingCallHierarchy___closed__1));
v___y_2497_ = v___x_2517_;
goto v___jp_2496_;
}
v___jp_2496_:
{
lean_object* v___x_2498_; lean_object* v___x_2500_; 
v___x_2498_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go___closed__1));
if (v_isShared_2493_ == 0)
{
lean_ctor_set(v___x_2492_, 1, v___x_2498_);
lean_ctor_set(v___x_2492_, 0, v___x_2495_);
v___x_2500_ = v___x_2492_;
goto v_reusejp_2499_;
}
else
{
lean_object* v_reuseFailAlloc_2516_; 
v_reuseFailAlloc_2516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2516_, 0, v___x_2495_);
lean_ctor_set(v_reuseFailAlloc_2516_, 1, v___x_2498_);
v___x_2500_ = v_reuseFailAlloc_2516_;
goto v_reusejp_2499_;
}
v_reusejp_2499_:
{
size_t v_sz_2501_; size_t v___x_2502_; lean_object* v___y_2503_; uint8_t v___y_2504_; 
v_sz_2501_ = lean_array_size(v___y_2497_);
v___x_2502_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_Ipc_expandOutgoingCallHierarchy_spec__0(v___y_2497_, v_sz_2501_, v___x_2502_, v___x_2500_, v_a_2479_);
v___y_2503_ = _res.v0;
v___y_2504_ = _res.v1;
}
lean_dec_ref(v___y_2497_);
if (v___y_2504_ == 0)
{
lean_object* v_fst_2505_; lean_object* v_snd_2506_; lean_object* v___x_2508_; uint8_t v_isShared_2509_; uint8_t v_isSharedCheck_2514_; 
v_fst_2505_ = lean_ctor_get(v___y_2503_, 0);
v_snd_2506_ = lean_ctor_get(v___y_2503_, 1);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___y_2503_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2508_ = v___y_2503_;
v_isShared_2509_ = v_isSharedCheck_2514_;
goto v_resetjp_2507_;
}
else
{
lean_inc(v_snd_2506_);
lean_inc(v_fst_2505_);
lean_dec(v___y_2503_);
v___x_2508_ = lean_box(0);
v_isShared_2509_ = v_isSharedCheck_2514_;
goto v_resetjp_2507_;
}
v_resetjp_2507_:
{
lean_object* v___x_2511_; 
if (v_isShared_2509_ == 0)
{
lean_ctor_set(v___x_2508_, 1, v_fst_2505_);
lean_ctor_set(v___x_2508_, 0, v_snd_2506_);
v___x_2511_ = v___x_2508_;
goto v_reusejp_2510_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_snd_2506_);
lean_ctor_set(v_reuseFailAlloc_2513_, 1, v_fst_2505_);
v___x_2511_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2510_;
}
v_reusejp_2510_:
{
uint8_t v_tag_2512_; 
v_tag_2512_ = 0;
struct lean_results_1 _res = {v___x_2511_, v_tag_2512_};
return _res;
}
}
}
else
{
uint8_t v_tag_2515_; 
v_tag_2515_ = 1;
struct lean_results_1 _res = {v___y_2503_, v_tag_2515_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2521_; 
lean_dec(v_requestNo_2476_);
v_tag_2521_ = 1;
struct lean_results_1 _res = {v___y_2488_, v_tag_2521_};
return _res;
}
}
else
{
uint8_t v_tag_2522_; 
lean_dec_ref_known(v___x_2482_, 1);
lean_dec(v_requestNo_2476_);
v_tag_2522_ = 1;
struct lean_results_1 _res = {v___y_2486_, v_tag_2522_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_expandOutgoingCallHierarchy___boxed(lean_object* v_requestNo_2523_, lean_object* v_uri_2524_, lean_object* v_pos_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_){
_start:
{
lean_object* v_res_2528_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_expandOutgoingCallHierarchy(v_requestNo_2523_, v_uri_2524_, v_pos_2525_, v_a_2526_);
v_res_2528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2528_, 0, _res.v0);
}
lean_dec_ref(v_a_2526_);
return v_res_2528_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__0(lean_object* v_j_2529_, lean_object* v_k_2530_){
_start:
{
lean_object* v___x_2531_; lean_object* v___y_2532_; uint8_t v___y_2533_; 
v___x_2531_ = l_Lean_Json_getObjValD(v_j_2529_, v_k_2530_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanImport_fromJson(v___x_2531_);
v___y_2532_ = _res.v0;
v___y_2533_ = _res.v1;
}
lean_dec(v___x_2531_);
struct lean_results_1 _res = {v___y_2532_, v___y_2533_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__0___boxed(lean_object* v_j_2534_, lean_object* v_k_2535_){
_start:
{
lean_object* v_res_2536_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__0(v_j_2534_, v_k_2535_);
v_res_2536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2536_, 0, _res.v0);
}
lean_dec_ref(v_k_2535_);
lean_dec(v_j_2534_);
return v_res_2536_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__2(void){
_start:
{
uint8_t v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; 
v___x_2543_ = 1;
v___x_2544_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__1));
v___x_2545_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2544_, v___x_2543_);
return v___x_2545_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__3(void){
_start:
{
lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2546_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__7));
v___x_2547_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__2, &l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__2_once, _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__2);
v___x_2548_ = lean_string_append(v___x_2547_, v___x_2546_);
return v___x_2548_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2549_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__10, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__10_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__10);
v___x_2550_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__3, &l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__3_once, _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__3);
v___x_2551_ = lean_string_append(v___x_2550_, v___x_2549_);
return v___x_2551_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__5(void){
_start:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; 
v___x_2552_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__12));
v___x_2553_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__4, &l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__4_once, _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__4);
v___x_2554_ = lean_string_append(v___x_2553_, v___x_2552_);
return v___x_2554_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__6(void){
_start:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; 
v___x_2555_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__21, &l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__21_once, _init_l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__21);
v___x_2556_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__3, &l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__3_once, _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__3);
v___x_2557_ = lean_string_append(v___x_2556_, v___x_2555_);
return v___x_2557_;
}
}
static lean_object* _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2558_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__12));
v___x_2559_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__6, &l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__6_once, _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__6);
v___x_2560_ = lean_string_append(v___x_2559_, v___x_2558_);
return v___x_2560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson(lean_object* v_json_2561_){
_start:
{
lean_object* v___x_2562_; lean_object* v___y_2563_; uint8_t v___y_2564_; 
v___x_2562_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__0(v_json_2561_, v___x_2562_);
v___y_2563_ = _res.v0;
v___y_2564_ = _res.v1;
}
if (v___y_2564_ == 0)
{
lean_object* v___x_2565_; lean_object* v___x_2566_; uint8_t v_tag_2567_; 
v___x_2565_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__5, &l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__5_once, _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__5);
v___x_2566_ = lean_string_append(v___x_2565_, v___y_2563_);
lean_dec(v___y_2563_);
v_tag_2567_ = 0;
struct lean_results_1 _res = {v___x_2566_, v_tag_2567_};
return _res;
}
else
{
lean_object* v___x_2568_; lean_object* v___y_2569_; uint8_t v___y_2570_; 
v___x_2568_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__19));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1(v_json_2561_, v___x_2568_);
v___y_2569_ = _res.v0;
v___y_2570_ = _res.v1;
}
if (v___y_2570_ == 0)
{
lean_object* v___x_2571_; lean_object* v___x_2572_; uint8_t v_tag_2573_; 
lean_dec(v___y_2563_);
v___x_2571_ = lean_obj_once(&l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__7, &l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__7_once, _init_l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___closed__7);
v___x_2572_ = lean_string_append(v___x_2571_, v___y_2569_);
lean_dec(v___y_2569_);
v_tag_2573_ = 0;
struct lean_results_1 _res = {v___x_2572_, v_tag_2573_};
return _res;
}
else
{
lean_object* v___x_2574_; uint8_t v_tag_2575_; 
v___x_2574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2574_, 0, v___y_2563_);
lean_ctor_set(v___x_2574_, 1, v___y_2569_);
v_tag_2575_ = 1;
struct lean_results_1 _res = {v___x_2574_, v_tag_2575_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1_spec__2(size_t v_sz_2576_, size_t v_i_2577_, lean_object* v_bs_2578_){
_start:
{
uint8_t v___x_2579_; 
v___x_2579_ = lean_usize_dec_lt(v_i_2577_, v_sz_2576_);
if (v___x_2579_ == 0)
{
uint8_t v_tag_2580_; 
v_tag_2580_ = 1;
struct lean_results_1 _res = {v_bs_2578_, v_tag_2580_};
return _res;
}
else
{
lean_object* v_v_2581_; lean_object* v___y_2582_; uint8_t v___y_2583_; 
v_v_2581_ = lean_array_uget_borrowed(v_bs_2578_, v_i_2577_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson(v_v_2581_);
v___y_2582_ = _res.v0;
v___y_2583_ = _res.v1;
}
if (v___y_2583_ == 0)
{
uint8_t v_tag_2584_; 
lean_dec_ref(v_bs_2578_);
v_tag_2584_ = 0;
struct lean_results_1 _res = {v___y_2582_, v_tag_2584_};
return _res;
}
else
{
lean_object* v___x_2585_; lean_object* v_bs_x27_2586_; size_t v___x_2587_; size_t v___x_2588_; lean_object* v___x_2589_; 
v___x_2585_ = lean_unsigned_to_nat(0u);
v_bs_x27_2586_ = lean_array_uset(v_bs_2578_, v_i_2577_, v___x_2585_);
v___x_2587_ = ((size_t)1ULL);
v___x_2588_ = lean_usize_add(v_i_2577_, v___x_2587_);
v___x_2589_ = lean_array_uset(v_bs_x27_2586_, v_i_2577_, v___y_2582_);
v_i_2577_ = v___x_2588_;
v_bs_2578_ = v___x_2589_;
goto _start;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1(lean_object* v_x_2592_){
_start:
{
if (lean_obj_tag(v_x_2592_) == 4)
{
lean_object* v_elems_2593_; size_t v_sz_2594_; size_t v___x_2595_; 
v_elems_2593_ = lean_ctor_get(v_x_2592_, 0);
lean_inc_ref(v_elems_2593_);
lean_dec_ref_known(v_x_2592_, 1);
v_sz_2594_ = lean_array_size(v_elems_2593_);
v___x_2595_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1_spec__2(v_sz_2594_, v___x_2595_, v_elems_2593_);
}
else
{
lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; uint8_t v_tag_2604_; 
v___x_2598_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0));
v___x_2599_ = lean_unsigned_to_nat(80u);
v___x_2600_ = l_Lean_Json_pretty(v_x_2592_, v___x_2599_);
v___x_2601_ = lean_string_append(v___x_2598_, v___x_2600_);
lean_dec_ref(v___x_2600_);
v___x_2602_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_2603_ = lean_string_append(v___x_2601_, v___x_2602_);
v_tag_2604_ = 0;
struct lean_results_1 _res = {v___x_2603_, v_tag_2604_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1(lean_object* v_j_2605_, lean_object* v_k_2606_){
_start:
{
lean_object* v___x_2607_; 
v___x_2607_ = l_Lean_Json_getObjValD(v_j_2605_, v_k_2606_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1(v___x_2607_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1___boxed(lean_object* v_j_2610_, lean_object* v_k_2611_){
_start:
{
lean_object* v_res_2612_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1(v_j_2610_, v_k_2611_);
v_res_2612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2612_, 0, _res.v0);
}
lean_dec_ref(v_k_2611_);
lean_dec(v_j_2610_);
return v_res_2612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1___boxed(lean_object* v_x_2613_){
_start:
{
lean_object* v_res_2614_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1(v_x_2613_);
v_res_2614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2614_, 0, _res.v0);
}
return v_res_2614_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_2615_, lean_object* v_i_2616_, lean_object* v_bs_2617_){
_start:
{
size_t v_sz_boxed_2618_; size_t v_i_boxed_2619_; lean_object* v_res_2620_; 
v_sz_boxed_2618_ = lean_unbox_usize(v_sz_2615_);
lean_dec(v_sz_2615_);
v_i_boxed_2619_ = lean_unbox_usize(v_i_2616_);
lean_dec(v_i_2616_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson_spec__1_spec__1_spec__2(v_sz_boxed_2618_, v_i_boxed_2619_, v_bs_2617_);
v_res_2620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2620_, 0, _res.v0);
}
return v_res_2620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson___boxed(lean_object* v_json_2621_){
_start:
{
lean_object* v_res_2622_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_instFromJsonModuleHierarchy_fromJson(v_json_2621_);
v_res_2622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2622_, 0, _res.v0);
}
lean_dec(v_json_2621_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson(lean_object* v_x_2625_){
_start:
{
lean_object* v_item_2626_; lean_object* v_children_2627_; lean_object* v___x_2629_; uint8_t v_isShared_2630_; uint8_t v_isSharedCheck_2647_; 
v_item_2626_ = lean_ctor_get(v_x_2625_, 0);
v_children_2627_ = lean_ctor_get(v_x_2625_, 1);
v_isSharedCheck_2647_ = !lean_is_exclusive(v_x_2625_);
if (v_isSharedCheck_2647_ == 0)
{
v___x_2629_ = v_x_2625_;
v_isShared_2630_ = v_isSharedCheck_2647_;
goto v_resetjp_2628_;
}
else
{
lean_inc(v_children_2627_);
lean_inc(v_item_2626_);
lean_dec(v_x_2625_);
v___x_2629_ = lean_box(0);
v_isShared_2630_ = v_isSharedCheck_2647_;
goto v_resetjp_2628_;
}
v_resetjp_2628_:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2634_; 
v___x_2631_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__0));
v___x_2632_ = l_Lean_Lsp_instToJsonLeanImport_toJson(v_item_2626_);
if (v_isShared_2630_ == 0)
{
lean_ctor_set(v___x_2629_, 1, v___x_2632_);
lean_ctor_set(v___x_2629_, 0, v___x_2631_);
v___x_2634_ = v___x_2629_;
goto v_reusejp_2633_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v___x_2631_);
lean_ctor_set(v_reuseFailAlloc_2646_, 1, v___x_2632_);
v___x_2634_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2633_;
}
v_reusejp_2633_:
{
lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v___x_2635_ = lean_box(0);
v___x_2636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2636_, 0, v___x_2634_);
lean_ctor_set(v___x_2636_, 1, v___x_2635_);
v___x_2637_ = ((lean_object*)(l_Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson___closed__19));
v___x_2638_ = l_Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson_spec__0(v_children_2627_);
v___x_2639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2637_);
lean_ctor_set(v___x_2639_, 1, v___x_2638_);
v___x_2640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2639_);
lean_ctor_set(v___x_2640_, 1, v___x_2635_);
v___x_2641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2641_, 0, v___x_2640_);
lean_ctor_set(v___x_2641_, 1, v___x_2635_);
v___x_2642_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2636_);
lean_ctor_set(v___x_2642_, 1, v___x_2641_);
v___x_2643_ = ((lean_object*)(l_Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson___closed__0));
v___x_2644_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_Ipc_instToJsonCallHierarchy_toJson_spec__2(v___x_2642_, v___x_2643_);
v___x_2645_ = l_Lean_Json_mkObj(v___x_2644_);
lean_dec(v___x_2644_);
return v___x_2645_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson_spec__0_spec__0(size_t v_sz_2648_, size_t v_i_2649_, lean_object* v_bs_2650_){
_start:
{
uint8_t v___x_2651_; 
v___x_2651_ = lean_usize_dec_lt(v_i_2649_, v_sz_2648_);
if (v___x_2651_ == 0)
{
return v_bs_2650_;
}
else
{
lean_object* v_v_2652_; lean_object* v___x_2653_; lean_object* v_bs_x27_2654_; lean_object* v___x_2655_; size_t v___x_2656_; size_t v___x_2657_; lean_object* v___x_2658_; 
v_v_2652_ = lean_array_uget(v_bs_2650_, v_i_2649_);
v___x_2653_ = lean_unsigned_to_nat(0u);
v_bs_x27_2654_ = lean_array_uset(v_bs_2650_, v_i_2649_, v___x_2653_);
v___x_2655_ = l_Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson(v_v_2652_);
v___x_2656_ = ((size_t)1ULL);
v___x_2657_ = lean_usize_add(v_i_2649_, v___x_2656_);
v___x_2658_ = lean_array_uset(v_bs_x27_2654_, v_i_2649_, v___x_2655_);
v_i_2649_ = v___x_2657_;
v_bs_2650_ = v___x_2658_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson_spec__0(lean_object* v_a_2660_){
_start:
{
size_t v_sz_2661_; size_t v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; 
v_sz_2661_ = lean_array_size(v_a_2660_);
v___x_2662_ = ((size_t)0ULL);
v___x_2663_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson_spec__0_spec__0(v_sz_2661_, v___x_2662_, v_a_2660_);
v___x_2664_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2663_);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson_spec__0_spec__0___boxed(lean_object* v_sz_2665_, lean_object* v_i_2666_, lean_object* v_bs_2667_){
_start:
{
size_t v_sz_boxed_2668_; size_t v_i_boxed_2669_; lean_object* v_res_2670_; 
v_sz_boxed_2668_ = lean_unbox_usize(v_sz_2665_);
lean_dec(v_sz_2665_);
v_i_boxed_2669_ = lean_unbox_usize(v_i_2666_);
lean_dec(v_i_2666_);
v_res_2670_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Lsp_Ipc_instToJsonModuleHierarchy_toJson_spec__0_spec__0(v_sz_boxed_2668_, v_i_boxed_2669_, v_bs_2667_);
return v_res_2670_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2_spec__4(size_t v_sz_2673_, size_t v_i_2674_, lean_object* v_bs_2675_){
_start:
{
uint8_t v___x_2676_; 
v___x_2676_ = lean_usize_dec_lt(v_i_2674_, v_sz_2673_);
if (v___x_2676_ == 0)
{
uint8_t v_tag_2677_; 
v_tag_2677_ = 1;
struct lean_results_1 _res = {v_bs_2675_, v_tag_2677_};
return _res;
}
else
{
lean_object* v_v_2678_; lean_object* v___y_2679_; uint8_t v___y_2680_; 
v_v_2678_ = lean_array_uget_borrowed(v_bs_2675_, v_i_2674_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanImport_fromJson(v_v_2678_);
v___y_2679_ = _res.v0;
v___y_2680_ = _res.v1;
}
if (v___y_2680_ == 0)
{
uint8_t v_tag_2681_; 
lean_dec_ref(v_bs_2675_);
v_tag_2681_ = 0;
struct lean_results_1 _res = {v___y_2679_, v_tag_2681_};
return _res;
}
else
{
lean_object* v___x_2682_; lean_object* v_bs_x27_2683_; size_t v___x_2684_; size_t v___x_2685_; lean_object* v___x_2686_; 
v___x_2682_ = lean_unsigned_to_nat(0u);
v_bs_x27_2683_ = lean_array_uset(v_bs_2675_, v_i_2674_, v___x_2682_);
v___x_2684_ = ((size_t)1ULL);
v___x_2685_ = lean_usize_add(v_i_2674_, v___x_2684_);
v___x_2686_ = lean_array_uset(v_bs_x27_2683_, v_i_2674_, v___y_2679_);
v_i_2674_ = v___x_2685_;
v_bs_2675_ = v___x_2686_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2_spec__4___boxed(lean_object* v_sz_2689_, lean_object* v_i_2690_, lean_object* v_bs_2691_){
_start:
{
size_t v_sz_boxed_2692_; size_t v_i_boxed_2693_; lean_object* v_res_2694_; 
v_sz_boxed_2692_ = lean_unbox_usize(v_sz_2689_);
lean_dec(v_sz_2689_);
v_i_boxed_2693_ = lean_unbox_usize(v_i_2690_);
lean_dec(v_i_2690_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2_spec__4(v_sz_boxed_2692_, v_i_boxed_2693_, v_bs_2691_);
v_res_2694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2694_, 0, _res.v0);
}
return v_res_2694_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2(lean_object* v_x_2695_){
_start:
{
if (lean_obj_tag(v_x_2695_) == 4)
{
lean_object* v_elems_2696_; size_t v_sz_2697_; size_t v___x_2698_; 
v_elems_2696_ = lean_ctor_get(v_x_2695_, 0);
lean_inc_ref(v_elems_2696_);
lean_dec_ref_known(v_x_2695_, 1);
v_sz_2697_ = lean_array_size(v_elems_2696_);
v___x_2698_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2_spec__4(v_sz_2697_, v___x_2698_, v_elems_2696_);
}
else
{
lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; uint8_t v_tag_2707_; 
v___x_2701_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_Ipc_instFromJsonCallHierarchy_fromJson_spec__1_spec__1___closed__0));
v___x_2702_ = lean_unsigned_to_nat(80u);
v___x_2703_ = l_Lean_Json_pretty(v_x_2695_, v___x_2702_);
v___x_2704_ = lean_string_append(v___x_2701_, v___x_2703_);
lean_dec_ref(v___x_2703_);
v___x_2705_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_2706_ = lean_string_append(v___x_2704_, v___x_2705_);
v_tag_2707_ = 0;
struct lean_results_1 _res = {v___x_2706_, v_tag_2707_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2___boxed(lean_object* v_x_2708_){
_start:
{
lean_object* v_res_2709_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2(v_x_2708_);
v_res_2709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2709_, 0, _res.v0);
}
return v_res_2709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1(lean_object* v_expectedID_2710_, lean_object* v_a_2711_){
_start:
{
lean_object* v___y_2713_; uint8_t v___y_2714_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_2711_);
v___y_2713_ = _res.v0;
v___y_2714_ = _res.v1;
}
if (v___y_2714_ == 0)
{
lean_object* v___y_2715_; uint8_t v___y_2716_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspMessage(v___y_2713_);
v___y_2715_ = _res.v0;
v___y_2716_ = _res.v1;
}
if (v___y_2716_ == 0)
{
lean_object* v___y_2718_; lean_object* v___y_2719_; 
switch(lean_obj_tag(v___y_2715_))
{
case 2:
{
lean_object* v_id_2723_; lean_object* v_result_2724_; lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2763_; 
v_id_2723_ = lean_ctor_get(v___y_2715_, 0);
v_result_2724_ = lean_ctor_get(v___y_2715_, 1);
v_isSharedCheck_2763_ = !lean_is_exclusive(v___y_2715_);
if (v_isSharedCheck_2763_ == 0)
{
v___x_2726_ = v___y_2715_;
v_isShared_2727_ = v_isSharedCheck_2763_;
goto v_resetjp_2725_;
}
else
{
lean_inc(v_result_2724_);
lean_inc(v_id_2723_);
lean_dec(v___y_2715_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2763_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
uint8_t v___x_2728_; 
v___x_2728_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_2723_, v_expectedID_2710_);
if (v___x_2728_ == 0)
{
lean_object* v___x_2729_; lean_object* v___y_2731_; 
lean_del_object(v___x_2726_);
lean_dec(v_result_2724_);
v___x_2729_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4));
switch(lean_obj_tag(v_expectedID_2710_))
{
case 0:
{
lean_object* v_s_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; 
v_s_2742_ = lean_ctor_get(v_expectedID_2710_, 0);
lean_inc_ref(v_s_2742_);
lean_dec_ref_known(v_expectedID_2710_, 1);
v___x_2743_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_2744_ = lean_string_append(v___x_2743_, v_s_2742_);
lean_dec_ref(v_s_2742_);
v___x_2745_ = lean_string_append(v___x_2744_, v___x_2743_);
v___y_2731_ = v___x_2745_;
goto v___jp_2730_;
}
case 1:
{
lean_object* v_n_2746_; lean_object* v___x_2747_; 
v_n_2746_ = lean_ctor_get(v_expectedID_2710_, 0);
lean_inc_ref(v_n_2746_);
lean_dec_ref_known(v_expectedID_2710_, 1);
v___x_2747_ = l_Lean_JsonNumber_toString(v_n_2746_);
v___y_2731_ = v___x_2747_;
goto v___jp_2730_;
}
case 2:
{
lean_object* v___x_2748_; 
v___x_2748_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_2731_ = v___x_2748_;
goto v___jp_2730_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2730_:
{
lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___x_2732_ = lean_string_append(v___x_2729_, v___y_2731_);
lean_dec_ref(v___y_2731_);
v___x_2733_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5));
v___x_2734_ = lean_string_append(v___x_2732_, v___x_2733_);
switch(lean_obj_tag(v_id_2723_))
{
case 0:
{
lean_object* v_s_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; 
v_s_2735_ = lean_ctor_get(v_id_2723_, 0);
lean_inc_ref(v_s_2735_);
lean_dec_ref_known(v_id_2723_, 1);
v___x_2736_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_2737_ = lean_string_append(v___x_2736_, v_s_2735_);
lean_dec_ref(v_s_2735_);
v___x_2738_ = lean_string_append(v___x_2737_, v___x_2736_);
v___y_2718_ = v___x_2734_;
v___y_2719_ = v___x_2738_;
goto v___jp_2717_;
}
case 1:
{
lean_object* v_n_2739_; lean_object* v___x_2740_; 
v_n_2739_ = lean_ctor_get(v_id_2723_, 0);
lean_inc_ref(v_n_2739_);
lean_dec_ref_known(v_id_2723_, 1);
v___x_2740_ = l_Lean_JsonNumber_toString(v_n_2739_);
v___y_2718_ = v___x_2734_;
v___y_2719_ = v___x_2740_;
goto v___jp_2717_;
}
case 2:
{
lean_object* v___x_2741_; 
v___x_2741_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_2718_ = v___x_2734_;
v___y_2719_ = v___x_2741_;
goto v___jp_2717_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___y_2749_; uint8_t v___y_2750_; 
lean_dec(v_id_2723_);
lean_inc(v_result_2724_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1_spec__2(v_result_2724_);
v___y_2749_ = _res.v0;
v___y_2750_ = _res.v1;
}
if (v___y_2750_ == 0)
{
lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; uint8_t v_tag_2758_; 
lean_del_object(v___x_2726_);
lean_dec(v_expectedID_2710_);
v___x_2751_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__0));
v___x_2752_ = l_Lean_Json_compress(v_result_2724_);
v___x_2753_ = lean_string_append(v___x_2751_, v___x_2752_);
lean_dec_ref(v___x_2752_);
v___x_2754_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__1));
v___x_2755_ = lean_string_append(v___x_2753_, v___x_2754_);
v___x_2756_ = lean_string_append(v___x_2755_, v___y_2749_);
lean_dec(v___y_2749_);
v___x_2757_ = lean_mk_io_user_error(v___x_2756_);
v_tag_2758_ = 1;
struct lean_results_1 _res = {v___x_2757_, v_tag_2758_};
return _res;
}
else
{
lean_object* v___x_2760_; 
lean_dec(v_result_2724_);
if (v_isShared_2727_ == 0)
{
lean_ctor_set_tag(v___x_2726_, 0);
lean_ctor_set(v___x_2726_, 1, v___y_2749_);
lean_ctor_set(v___x_2726_, 0, v_expectedID_2710_);
v___x_2760_ = v___x_2726_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2762_; 
v_reuseFailAlloc_2762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2762_, 0, v_expectedID_2710_);
lean_ctor_set(v_reuseFailAlloc_2762_, 1, v___y_2749_);
v___x_2760_ = v_reuseFailAlloc_2762_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
uint8_t v_tag_2761_; 
v_tag_2761_ = 0;
struct lean_results_1 _res = {v___x_2760_, v_tag_2761_};
return _res;
}
}
}
}
}
case 3:
{
lean_object* v_id_2764_; uint8_t v_code_2765_; lean_object* v_message_2766_; lean_object* v_data_x3f_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v___y_2774_; lean_object* v___x_2797_; lean_object* v___y_2799_; 
lean_dec(v_expectedID_2710_);
v_id_2764_ = lean_ctor_get(v___y_2715_, 0);
lean_inc(v_id_2764_);
v_code_2765_ = lean_ctor_get_uint8(v___y_2715_, sizeof(void*)*3);
v_message_2766_ = lean_ctor_get(v___y_2715_, 1);
lean_inc_ref(v_message_2766_);
v_data_x3f_2767_ = lean_ctor_get(v___y_2715_, 2);
lean_inc(v_data_x3f_2767_);
lean_dec_ref_known(v___y_2715_, 3);
v___x_2768_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__2));
v___x_2769_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__7));
v___x_2797_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__11));
switch(lean_obj_tag(v_id_2764_))
{
case 0:
{
lean_object* v_s_2815_; lean_object* v___x_2817_; uint8_t v_isShared_2818_; uint8_t v_isSharedCheck_2822_; 
v_s_2815_ = lean_ctor_get(v_id_2764_, 0);
v_isSharedCheck_2822_ = !lean_is_exclusive(v_id_2764_);
if (v_isSharedCheck_2822_ == 0)
{
v___x_2817_ = v_id_2764_;
v_isShared_2818_ = v_isSharedCheck_2822_;
goto v_resetjp_2816_;
}
else
{
lean_inc(v_s_2815_);
lean_dec(v_id_2764_);
v___x_2817_ = lean_box(0);
v_isShared_2818_ = v_isSharedCheck_2822_;
goto v_resetjp_2816_;
}
v_resetjp_2816_:
{
lean_object* v___x_2820_; 
if (v_isShared_2818_ == 0)
{
lean_ctor_set_tag(v___x_2817_, 3);
v___x_2820_ = v___x_2817_;
goto v_reusejp_2819_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v_s_2815_);
v___x_2820_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2819_;
}
v_reusejp_2819_:
{
v___y_2799_ = v___x_2820_;
goto v___jp_2798_;
}
}
}
case 1:
{
lean_object* v_n_2823_; lean_object* v___x_2825_; uint8_t v_isShared_2826_; uint8_t v_isSharedCheck_2830_; 
v_n_2823_ = lean_ctor_get(v_id_2764_, 0);
v_isSharedCheck_2830_ = !lean_is_exclusive(v_id_2764_);
if (v_isSharedCheck_2830_ == 0)
{
v___x_2825_ = v_id_2764_;
v_isShared_2826_ = v_isSharedCheck_2830_;
goto v_resetjp_2824_;
}
else
{
lean_inc(v_n_2823_);
lean_dec(v_id_2764_);
v___x_2825_ = lean_box(0);
v_isShared_2826_ = v_isSharedCheck_2830_;
goto v_resetjp_2824_;
}
v_resetjp_2824_:
{
lean_object* v___x_2828_; 
if (v_isShared_2826_ == 0)
{
lean_ctor_set_tag(v___x_2825_, 2);
v___x_2828_ = v___x_2825_;
goto v_reusejp_2827_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v_n_2823_);
v___x_2828_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2827_;
}
v_reusejp_2827_:
{
v___y_2799_ = v___x_2828_;
goto v___jp_2798_;
}
}
}
case 2:
{
lean_object* v___x_2831_; 
v___x_2831_ = lean_box(0);
v___y_2799_ = v___x_2831_;
goto v___jp_2798_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2770_:
{
lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; uint8_t v_tag_2796_; 
lean_inc(v___y_2774_);
lean_inc_ref(v___y_2773_);
v___x_2775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2775_, 0, v___y_2773_);
lean_ctor_set(v___x_2775_, 1, v___y_2774_);
v___x_2776_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__8));
v___x_2777_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2777_, 0, v_message_2766_);
v___x_2778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___x_2776_);
lean_ctor_set(v___x_2778_, 1, v___x_2777_);
v___x_2779_ = lean_box(0);
v___x_2780_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2778_);
lean_ctor_set(v___x_2780_, 1, v___x_2779_);
v___x_2781_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2781_, 0, v___x_2775_);
lean_ctor_set(v___x_2781_, 1, v___x_2780_);
v___x_2782_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__9));
v___x_2783_ = l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4(v___x_2782_, v_data_x3f_2767_);
lean_dec(v_data_x3f_2767_);
v___x_2784_ = l_List_appendTR___redArg(v___x_2781_, v___x_2783_);
v___x_2785_ = l_Lean_Json_mkObj(v___x_2784_);
lean_dec(v___x_2784_);
lean_inc_ref(v___y_2772_);
v___x_2786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2786_, 0, v___y_2772_);
lean_ctor_set(v___x_2786_, 1, v___x_2785_);
v___x_2787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2786_);
lean_ctor_set(v___x_2787_, 1, v___x_2779_);
v___x_2788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2788_, 0, v___y_2771_);
lean_ctor_set(v___x_2788_, 1, v___x_2787_);
v___x_2789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2789_, 0, v___x_2769_);
lean_ctor_set(v___x_2789_, 1, v___x_2788_);
v___x_2790_ = l_Lean_Json_mkObj(v___x_2789_);
lean_dec_ref_known(v___x_2789_, 2);
v___x_2791_ = l_Lean_Json_compress(v___x_2790_);
v___x_2792_ = lean_string_append(v___x_2768_, v___x_2791_);
lean_dec_ref(v___x_2791_);
v___x_2793_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_2794_ = lean_string_append(v___x_2792_, v___x_2793_);
v___x_2795_ = lean_mk_io_user_error(v___x_2794_);
v_tag_2796_ = 1;
struct lean_results_1 _res = {v___x_2795_, v_tag_2796_};
return _res;
}
v___jp_2798_:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; 
v___x_2800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2800_, 0, v___x_2797_);
lean_ctor_set(v___x_2800_, 1, v___y_2799_);
v___x_2801_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__12));
v___x_2802_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__13));
switch(v_code_2765_)
{
case 0:
{
lean_object* v___x_2803_; 
v___x_2803_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2803_;
goto v___jp_2770_;
}
case 1:
{
lean_object* v___x_2804_; 
v___x_2804_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2804_;
goto v___jp_2770_;
}
case 2:
{
lean_object* v___x_2805_; 
v___x_2805_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2805_;
goto v___jp_2770_;
}
case 3:
{
lean_object* v___x_2806_; 
v___x_2806_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2806_;
goto v___jp_2770_;
}
case 4:
{
lean_object* v___x_2807_; 
v___x_2807_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2807_;
goto v___jp_2770_;
}
case 5:
{
lean_object* v___x_2808_; 
v___x_2808_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2808_;
goto v___jp_2770_;
}
case 6:
{
lean_object* v___x_2809_; 
v___x_2809_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2809_;
goto v___jp_2770_;
}
case 7:
{
lean_object* v___x_2810_; 
v___x_2810_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2810_;
goto v___jp_2770_;
}
case 8:
{
lean_object* v___x_2811_; 
v___x_2811_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2811_;
goto v___jp_2770_;
}
case 9:
{
lean_object* v___x_2812_; 
v___x_2812_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2812_;
goto v___jp_2770_;
}
case 10:
{
lean_object* v___x_2813_; 
v___x_2813_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2813_;
goto v___jp_2770_;
}
case 11:
{
lean_object* v___x_2814_; 
v___x_2814_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61);
v___y_2771_ = v___x_2800_;
v___y_2772_ = v___x_2801_;
v___y_2773_ = v___x_2802_;
v___y_2774_ = v___x_2814_;
goto v___jp_2770_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: 
{
lean_dec(v___y_2715_);
goto _start;
}
}
v___jp_2717_:
{
lean_object* v___x_2720_; lean_object* v___x_2721_; uint8_t v_tag_2722_; 
v___x_2720_ = lean_string_append(v___y_2718_, v___y_2719_);
lean_dec_ref(v___y_2719_);
v___x_2721_ = lean_mk_io_user_error(v___x_2720_);
v_tag_2722_ = 1;
struct lean_results_1 _res = {v___x_2721_, v_tag_2722_};
return _res;
}
}
else
{
uint8_t v_tag_2834_; 
lean_dec(v_expectedID_2710_);
v_tag_2834_ = 1;
struct lean_results_1 _res = {v___y_2715_, v_tag_2834_};
return _res;
}
}
else
{
uint8_t v_tag_2835_; 
lean_dec(v_expectedID_2710_);
v_tag_2835_ = 1;
struct lean_results_1 _res = {v___y_2713_, v_tag_2835_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1___boxed(lean_object* v_expectedID_2836_, lean_object* v_a_2837_, lean_object* v_a_2838_){
_start:
{
lean_object* v_res_2839_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1(v_expectedID_2836_, v_a_2837_);
v_res_2839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2839_, 0, _res.v0);
}
lean_dec_ref(v_a_2837_);
return v_res_2839_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0_spec__1(lean_object* v_v_2840_){
_start:
{
lean_object* v___x_2841_; 
v___x_2841_ = l_Lean_Lsp_instToJsonLeanModuleHierarchyImportsParams_toJson(v_v_2840_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_2841_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0_spec__1___boxed(lean_object* v_v_2844_){
_start:
{
lean_object* v_res_2845_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0_spec__1(v_v_2844_);
v_res_2845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2845_, 0, _res.v0);
}
lean_dec_ref(v_v_2844_);
return v_res_2845_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0(lean_object* v_h_2846_, lean_object* v_r_2847_){
_start:
{
lean_object* v_id_2849_; lean_object* v_method_2850_; lean_object* v_param_2851_; lean_object* v___x_2853_; uint8_t v_isShared_2854_; uint8_t v_isSharedCheck_2866_; 
v_id_2849_ = lean_ctor_get(v_r_2847_, 0);
v_method_2850_ = lean_ctor_get(v_r_2847_, 1);
v_param_2851_ = lean_ctor_get(v_r_2847_, 2);
v_isSharedCheck_2866_ = !lean_is_exclusive(v_r_2847_);
if (v_isSharedCheck_2866_ == 0)
{
v___x_2853_ = v_r_2847_;
v_isShared_2854_ = v_isSharedCheck_2866_;
goto v_resetjp_2852_;
}
else
{
lean_inc(v_param_2851_);
lean_inc(v_method_2850_);
lean_inc(v_id_2849_);
lean_dec(v_r_2847_);
v___x_2853_ = lean_box(0);
v_isShared_2854_ = v_isSharedCheck_2866_;
goto v_resetjp_2852_;
}
v_resetjp_2852_:
{
lean_object* v___y_2856_; lean_object* v___y_2862_; uint8_t v___y_2863_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0_spec__1(v_param_2851_);
v___y_2862_ = _res.v0;
v___y_2863_ = _res.v1;
}
lean_dec(v_param_2851_);
if (v___y_2863_ == 0)
{
lean_object* v___x_2864_; 
lean_dec(v___y_2862_);
v___x_2864_ = lean_box(0);
v___y_2856_ = v___x_2864_;
goto v___jp_2855_;
}
else
{
lean_object* v___x_2865_; 
v___x_2865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2865_, 0, v___y_2862_);
v___y_2856_ = v___x_2865_;
goto v___jp_2855_;
}
v___jp_2855_:
{
lean_object* v___x_2858_; 
if (v_isShared_2854_ == 0)
{
lean_ctor_set(v___x_2853_, 2, v___y_2856_);
v___x_2858_ = v___x_2853_;
goto v_reusejp_2857_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v_id_2849_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v_method_2850_);
lean_ctor_set(v_reuseFailAlloc_2861_, 2, v___y_2856_);
v___x_2858_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2857_;
}
v_reusejp_2857_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_2846_, v___x_2858_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0___boxed(lean_object* v_h_2867_, lean_object* v_r_2868_, lean_object* v_a_2869_){
_start:
{
lean_object* v_res_2870_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0(v_h_2867_, v_r_2868_);
v_res_2870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2870_, 0, _res.v0);
}
return v_res_2870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0(lean_object* v_r_2871_, lean_object* v_a_2872_){
_start:
{
lean_object* v___y_2874_; uint8_t v___y_2875_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_2872_);
v___y_2874_ = _res.v0;
v___y_2875_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0_spec__0(v___y_2874_, v_r_2871_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0___boxed(lean_object* v_r_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_){
_start:
{
lean_object* v_res_2881_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0(v_r_2878_, v_a_2879_);
v_res_2881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2881_, 0, _res.v0);
}
lean_dec_ref(v_a_2879_);
return v_res_2881_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go(lean_object* v_requestNo_2885_, lean_object* v_item_2886_, lean_object* v_visited_2887_, lean_object* v_a_2888_){
_start:
{
lean_object* v_module_2890_; lean_object* v_name_2891_; uint8_t v___x_2892_; 
v_module_2890_ = lean_ctor_get(v_item_2886_, 0);
v_name_2891_ = lean_ctor_get(v_module_2890_, 0);
v___x_2892_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg(v_name_2891_, v_visited_2887_);
if (v___x_2892_ == 0)
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___y_2897_; uint8_t v___y_2898_; 
lean_inc(v_requestNo_2885_);
v___x_2893_ = l_Lean_JsonNumber_fromNat(v_requestNo_2885_);
v___x_2894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2894_, 0, v___x_2893_);
v___x_2895_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__0));
lean_inc_ref(v_module_2890_);
lean_inc_ref(v___x_2894_);
v___x_2896_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2896_, 0, v___x_2894_);
lean_ctor_set(v___x_2896_, 1, v___x_2895_);
lean_ctor_set(v___x_2896_, 2, v_module_2890_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__0(v___x_2896_, v_a_2888_);
v___y_2897_ = _res.v0;
v___y_2898_ = _res.v1;
}
if (v___y_2898_ == 0)
{
lean_object* v___y_2899_; uint8_t v___y_2900_; 
lean_dec(v___y_2897_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1(v___x_2894_, v_a_2888_);
v___y_2899_ = _res.v0;
v___y_2900_ = _res.v1;
}
if (v___y_2900_ == 0)
{
lean_object* v_result_2901_; lean_object* v___x_2903_; uint8_t v_isShared_2904_; uint8_t v_isSharedCheck_2929_; 
v_result_2901_ = lean_ctor_get(v___y_2899_, 1);
v_isSharedCheck_2929_ = !lean_is_exclusive(v___y_2899_);
if (v_isSharedCheck_2929_ == 0)
{
lean_object* v_unused_2930_; 
v_unused_2930_ = lean_ctor_get(v___y_2899_, 0);
lean_dec(v_unused_2930_);
v___x_2903_ = v___y_2899_;
v_isShared_2904_ = v_isSharedCheck_2929_;
goto v_resetjp_2902_;
}
else
{
lean_inc(v_result_2901_);
lean_dec(v___y_2899_);
v___x_2903_ = lean_box(0);
v_isShared_2904_ = v_isSharedCheck_2929_;
goto v_resetjp_2902_;
}
v_resetjp_2902_:
{
lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2911_; 
v___x_2905_ = lean_box(0);
lean_inc_ref(v_name_2891_);
v___x_2906_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4___redArg(v_name_2891_, v___x_2905_, v_visited_2887_);
v___x_2907_ = lean_unsigned_to_nat(1u);
v___x_2908_ = lean_nat_add(v_requestNo_2885_, v___x_2907_);
lean_dec(v_requestNo_2885_);
v___x_2909_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__1));
if (v_isShared_2904_ == 0)
{
lean_ctor_set(v___x_2903_, 1, v___x_2909_);
lean_ctor_set(v___x_2903_, 0, v___x_2908_);
v___x_2911_ = v___x_2903_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v___x_2908_);
lean_ctor_set(v_reuseFailAlloc_2928_, 1, v___x_2909_);
v___x_2911_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
size_t v_sz_2912_; size_t v___x_2913_; lean_object* v___y_2914_; uint8_t v___y_2915_; 
v_sz_2912_ = lean_array_size(v_result_2901_);
v___x_2913_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__2(v___x_2906_, v_result_2901_, v_sz_2912_, v___x_2913_, v___x_2911_, v_a_2888_);
v___y_2914_ = _res.v0;
v___y_2915_ = _res.v1;
}
lean_dec(v_result_2901_);
if (v___y_2915_ == 0)
{
lean_object* v_fst_2916_; lean_object* v_snd_2917_; lean_object* v___x_2919_; uint8_t v_isShared_2920_; uint8_t v_isSharedCheck_2926_; 
v_fst_2916_ = lean_ctor_get(v___y_2914_, 0);
v_snd_2917_ = lean_ctor_get(v___y_2914_, 1);
v_isSharedCheck_2926_ = !lean_is_exclusive(v___y_2914_);
if (v_isSharedCheck_2926_ == 0)
{
v___x_2919_ = v___y_2914_;
v_isShared_2920_ = v_isSharedCheck_2926_;
goto v_resetjp_2918_;
}
else
{
lean_inc(v_snd_2917_);
lean_inc(v_fst_2916_);
lean_dec(v___y_2914_);
v___x_2919_ = lean_box(0);
v_isShared_2920_ = v_isSharedCheck_2926_;
goto v_resetjp_2918_;
}
v_resetjp_2918_:
{
lean_object* v___x_2921_; lean_object* v___x_2923_; 
v___x_2921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2921_, 0, v_item_2886_);
lean_ctor_set(v___x_2921_, 1, v_snd_2917_);
if (v_isShared_2920_ == 0)
{
lean_ctor_set(v___x_2919_, 1, v_fst_2916_);
lean_ctor_set(v___x_2919_, 0, v___x_2921_);
v___x_2923_ = v___x_2919_;
goto v_reusejp_2922_;
}
else
{
lean_object* v_reuseFailAlloc_2925_; 
v_reuseFailAlloc_2925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2925_, 0, v___x_2921_);
lean_ctor_set(v_reuseFailAlloc_2925_, 1, v_fst_2916_);
v___x_2923_ = v_reuseFailAlloc_2925_;
goto v_reusejp_2922_;
}
v_reusejp_2922_:
{
uint8_t v_tag_2924_; 
v_tag_2924_ = 0;
struct lean_results_1 _res = {v___x_2923_, v_tag_2924_};
return _res;
}
}
}
else
{
uint8_t v_tag_2927_; 
lean_dec_ref(v_item_2886_);
v_tag_2927_ = 1;
struct lean_results_1 _res = {v___y_2914_, v_tag_2927_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2931_; 
lean_dec(v_visited_2887_);
lean_dec_ref(v_item_2886_);
lean_dec(v_requestNo_2885_);
v_tag_2931_ = 1;
struct lean_results_1 _res = {v___y_2899_, v_tag_2931_};
return _res;
}
}
else
{
uint8_t v_tag_2932_; 
lean_dec_ref_known(v___x_2894_, 1);
lean_dec(v_visited_2887_);
lean_dec_ref(v_item_2886_);
lean_dec(v_requestNo_2885_);
v_tag_2932_ = 1;
struct lean_results_1 _res = {v___y_2897_, v_tag_2932_};
return _res;
}
}
else
{
lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; uint8_t v_tag_2936_; 
lean_dec(v_visited_2887_);
v___x_2933_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__1));
v___x_2934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2934_, 0, v_item_2886_);
lean_ctor_set(v___x_2934_, 1, v___x_2933_);
v___x_2935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2934_);
lean_ctor_set(v___x_2935_, 1, v_requestNo_2885_);
v_tag_2936_ = 0;
struct lean_results_1 _res = {v___x_2935_, v_tag_2936_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__2(lean_object* v___x_2937_, lean_object* v_as_2938_, size_t v_sz_2939_, size_t v_i_2940_, lean_object* v_b_2941_, lean_object* v___y_2942_){
_start:
{
uint8_t v___x_2944_; 
v___x_2944_ = lean_usize_dec_lt(v_i_2940_, v_sz_2939_);
if (v___x_2944_ == 0)
{
uint8_t v_tag_2945_; 
lean_dec(v___x_2937_);
v_tag_2945_ = 0;
struct lean_results_1 _res = {v_b_2941_, v_tag_2945_};
return _res;
}
else
{
lean_object* v_fst_2946_; lean_object* v_snd_2947_; lean_object* v_a_2948_; lean_object* v___y_2949_; uint8_t v___y_2950_; 
v_fst_2946_ = lean_ctor_get(v_b_2941_, 0);
lean_inc(v_fst_2946_);
v_snd_2947_ = lean_ctor_get(v_b_2941_, 1);
lean_inc(v_snd_2947_);
lean_dec_ref(v_b_2941_);
v_a_2948_ = lean_array_uget_borrowed(v_as_2938_, v_i_2940_);
lean_inc(v___x_2937_);
lean_inc(v_a_2948_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go(v_fst_2946_, v_a_2948_, v___x_2937_, v___y_2942_);
v___y_2949_ = _res.v0;
v___y_2950_ = _res.v1;
}
if (v___y_2950_ == 0)
{
lean_object* v_fst_2951_; lean_object* v_snd_2952_; lean_object* v___x_2954_; uint8_t v_isShared_2955_; uint8_t v_isSharedCheck_2964_; 
v_fst_2951_ = lean_ctor_get(v___y_2949_, 0);
v_snd_2952_ = lean_ctor_get(v___y_2949_, 1);
v_isSharedCheck_2964_ = !lean_is_exclusive(v___y_2949_);
if (v_isSharedCheck_2964_ == 0)
{
v___x_2954_ = v___y_2949_;
v_isShared_2955_ = v_isSharedCheck_2964_;
goto v_resetjp_2953_;
}
else
{
lean_inc(v_snd_2952_);
lean_inc(v_fst_2951_);
lean_dec(v___y_2949_);
v___x_2954_ = lean_box(0);
v_isShared_2955_ = v_isSharedCheck_2964_;
goto v_resetjp_2953_;
}
v_resetjp_2953_:
{
lean_object* v___x_2956_; lean_object* v___x_2958_; 
v___x_2956_ = lean_array_push(v_snd_2947_, v_fst_2951_);
if (v_isShared_2955_ == 0)
{
lean_ctor_set(v___x_2954_, 1, v___x_2956_);
lean_ctor_set(v___x_2954_, 0, v_snd_2952_);
v___x_2958_ = v___x_2954_;
goto v_reusejp_2957_;
}
else
{
lean_object* v_reuseFailAlloc_2963_; 
v_reuseFailAlloc_2963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2963_, 0, v_snd_2952_);
lean_ctor_set(v_reuseFailAlloc_2963_, 1, v___x_2956_);
v___x_2958_ = v_reuseFailAlloc_2963_;
goto v_reusejp_2957_;
}
v_reusejp_2957_:
{
size_t v___x_2959_; size_t v___x_2960_; 
v___x_2959_ = ((size_t)1ULL);
v___x_2960_ = lean_usize_add(v_i_2940_, v___x_2959_);
v_i_2940_ = v___x_2960_;
v_b_2941_ = v___x_2958_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2965_; 
lean_dec(v_snd_2947_);
lean_dec(v___x_2937_);
v_tag_2965_ = 1;
struct lean_results_1 _res = {v___y_2949_, v_tag_2965_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__2___boxed(lean_object* v___x_2966_, lean_object* v_as_2967_, lean_object* v_sz_2968_, lean_object* v_i_2969_, lean_object* v_b_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_){
_start:
{
size_t v_sz_boxed_2973_; size_t v_i_boxed_2974_; lean_object* v_res_2975_; 
v_sz_boxed_2973_ = lean_unbox_usize(v_sz_2968_);
lean_dec(v_sz_2968_);
v_i_boxed_2974_ = lean_unbox_usize(v_i_2969_);
lean_dec(v_i_2969_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__2(v___x_2966_, v_as_2967_, v_sz_boxed_2973_, v_i_boxed_2974_, v_b_2970_, v___y_2971_);
v_res_2975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2975_, 0, _res.v0);
}
lean_dec_ref(v___y_2971_);
lean_dec_ref(v_as_2967_);
return v_res_2975_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___boxed(lean_object* v_requestNo_2976_, lean_object* v_item_2977_, lean_object* v_visited_2978_, lean_object* v_a_2979_, lean_object* v_a_2980_){
_start:
{
lean_object* v_res_2981_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go(v_requestNo_2976_, v_item_2977_, v_visited_2978_, v_a_2979_);
v_res_2981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2981_, 0, _res.v0);
}
lean_dec_ref(v_a_2979_);
return v_res_2981_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0_spec__1(lean_object* v_v_2982_){
_start:
{
lean_object* v___x_2983_; 
v___x_2983_ = l_Lean_Lsp_instToJsonLeanPrepareModuleHierarchyParams_toJson(v_v_2982_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_2983_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0_spec__1___boxed(lean_object* v_v_2986_){
_start:
{
lean_object* v_res_2987_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0_spec__1(v_v_2986_);
v_res_2987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2987_, 0, _res.v0);
}
return v_res_2987_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0(lean_object* v_h_2988_, lean_object* v_r_2989_){
_start:
{
lean_object* v_id_2991_; lean_object* v_method_2992_; lean_object* v_param_2993_; lean_object* v___x_2995_; uint8_t v_isShared_2996_; uint8_t v_isSharedCheck_3008_; 
v_id_2991_ = lean_ctor_get(v_r_2989_, 0);
v_method_2992_ = lean_ctor_get(v_r_2989_, 1);
v_param_2993_ = lean_ctor_get(v_r_2989_, 2);
v_isSharedCheck_3008_ = !lean_is_exclusive(v_r_2989_);
if (v_isSharedCheck_3008_ == 0)
{
v___x_2995_ = v_r_2989_;
v_isShared_2996_ = v_isSharedCheck_3008_;
goto v_resetjp_2994_;
}
else
{
lean_inc(v_param_2993_);
lean_inc(v_method_2992_);
lean_inc(v_id_2991_);
lean_dec(v_r_2989_);
v___x_2995_ = lean_box(0);
v_isShared_2996_ = v_isSharedCheck_3008_;
goto v_resetjp_2994_;
}
v_resetjp_2994_:
{
lean_object* v___y_2998_; lean_object* v___y_3004_; uint8_t v___y_3005_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0_spec__1(v_param_2993_);
v___y_3004_ = _res.v0;
v___y_3005_ = _res.v1;
}
if (v___y_3005_ == 0)
{
lean_object* v___x_3006_; 
lean_dec(v___y_3004_);
v___x_3006_ = lean_box(0);
v___y_2998_ = v___x_3006_;
goto v___jp_2997_;
}
else
{
lean_object* v___x_3007_; 
v___x_3007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3007_, 0, v___y_3004_);
v___y_2998_ = v___x_3007_;
goto v___jp_2997_;
}
v___jp_2997_:
{
lean_object* v___x_3000_; 
if (v_isShared_2996_ == 0)
{
lean_ctor_set(v___x_2995_, 2, v___y_2998_);
v___x_3000_ = v___x_2995_;
goto v_reusejp_2999_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v_id_2991_);
lean_ctor_set(v_reuseFailAlloc_3003_, 1, v_method_2992_);
lean_ctor_set(v_reuseFailAlloc_3003_, 2, v___y_2998_);
v___x_3000_ = v_reuseFailAlloc_3003_;
goto v_reusejp_2999_;
}
v_reusejp_2999_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_2988_, v___x_3000_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0___boxed(lean_object* v_h_3009_, lean_object* v_r_3010_, lean_object* v_a_3011_){
_start:
{
lean_object* v_res_3012_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0(v_h_3009_, v_r_3010_);
v_res_3012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3012_, 0, _res.v0);
}
return v_res_3012_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0(lean_object* v_r_3013_, lean_object* v_a_3014_){
_start:
{
lean_object* v___y_3016_; uint8_t v___y_3017_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_3014_);
v___y_3016_ = _res.v0;
v___y_3017_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0_spec__0(v___y_3016_, v_r_3013_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0___boxed(lean_object* v_r_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_){
_start:
{
lean_object* v_res_3023_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0(v_r_3020_, v_a_3021_);
v_res_3023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3023_, 0, _res.v0);
}
lean_dec_ref(v_a_3021_);
return v_res_3023_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2(lean_object* v_x_3026_){
_start:
{
if (lean_obj_tag(v_x_3026_) == 0)
{
lean_object* v___x_3027_; 
v___x_3027_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3027_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3027_);
lean_dec_ref(v___x_3027_);
return _res;
}
else
{
lean_object* v___y_3028_; uint8_t v___y_3029_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonLeanModule_fromJson(v_x_3026_);
v___y_3028_ = _res.v0;
v___y_3029_ = _res.v1;
}
if (v___y_3029_ == 0)
{
uint8_t v_tag_3030_; 
v_tag_3030_ = 0;
struct lean_results_1 _res = {v___y_3028_, v_tag_3030_};
return _res;
}
else
{
lean_object* v___x_3031_; uint8_t v_tag_3032_; 
v___x_3031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3031_, 0, v___y_3028_);
v_tag_3032_ = 1;
struct lean_results_1 _res = {v___x_3031_, v_tag_3032_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2___boxed(lean_object* v_x_3033_){
_start:
{
lean_object* v_res_3034_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2(v_x_3033_);
v_res_3034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3034_, 0, _res.v0);
}
lean_dec(v_x_3033_);
return v_res_3034_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1(lean_object* v_expectedID_3035_, lean_object* v_a_3036_){
_start:
{
lean_object* v___y_3038_; uint8_t v___y_3039_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdout(v_a_3036_);
v___y_3038_ = _res.v0;
v___y_3039_ = _res.v1;
}
if (v___y_3039_ == 0)
{
lean_object* v___y_3040_; uint8_t v___y_3041_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readLspMessage(v___y_3038_);
v___y_3040_ = _res.v0;
v___y_3041_ = _res.v1;
}
if (v___y_3041_ == 0)
{
lean_object* v___y_3043_; lean_object* v___y_3044_; 
switch(lean_obj_tag(v___y_3040_))
{
case 2:
{
lean_object* v_id_3048_; lean_object* v_result_3049_; lean_object* v___x_3051_; uint8_t v_isShared_3052_; uint8_t v_isSharedCheck_3088_; 
v_id_3048_ = lean_ctor_get(v___y_3040_, 0);
v_result_3049_ = lean_ctor_get(v___y_3040_, 1);
v_isSharedCheck_3088_ = !lean_is_exclusive(v___y_3040_);
if (v_isSharedCheck_3088_ == 0)
{
v___x_3051_ = v___y_3040_;
v_isShared_3052_ = v_isSharedCheck_3088_;
goto v_resetjp_3050_;
}
else
{
lean_inc(v_result_3049_);
lean_inc(v_id_3048_);
lean_dec(v___y_3040_);
v___x_3051_ = lean_box(0);
v_isShared_3052_ = v_isSharedCheck_3088_;
goto v_resetjp_3050_;
}
v_resetjp_3050_:
{
uint8_t v___x_3053_; 
v___x_3053_ = l_Lean_JsonRpc_instBEqRequestID_beq(v_id_3048_, v_expectedID_3035_);
if (v___x_3053_ == 0)
{
lean_object* v___x_3054_; lean_object* v___y_3056_; 
lean_del_object(v___x_3051_);
lean_dec(v_result_3049_);
v___x_3054_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__4));
switch(lean_obj_tag(v_expectedID_3035_))
{
case 0:
{
lean_object* v_s_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; 
v_s_3067_ = lean_ctor_get(v_expectedID_3035_, 0);
lean_inc_ref(v_s_3067_);
lean_dec_ref_known(v_expectedID_3035_, 1);
v___x_3068_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_3069_ = lean_string_append(v___x_3068_, v_s_3067_);
lean_dec_ref(v_s_3067_);
v___x_3070_ = lean_string_append(v___x_3069_, v___x_3068_);
v___y_3056_ = v___x_3070_;
goto v___jp_3055_;
}
case 1:
{
lean_object* v_n_3071_; lean_object* v___x_3072_; 
v_n_3071_ = lean_ctor_get(v_expectedID_3035_, 0);
lean_inc_ref(v_n_3071_);
lean_dec_ref_known(v_expectedID_3035_, 1);
v___x_3072_ = l_Lean_JsonNumber_toString(v_n_3071_);
v___y_3056_ = v___x_3072_;
goto v___jp_3055_;
}
case 2:
{
lean_object* v___x_3073_; 
v___x_3073_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_3056_ = v___x_3073_;
goto v___jp_3055_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3055_:
{
lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; 
v___x_3057_ = lean_string_append(v___x_3054_, v___y_3056_);
lean_dec_ref(v___y_3056_);
v___x_3058_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__5));
v___x_3059_ = lean_string_append(v___x_3057_, v___x_3058_);
switch(lean_obj_tag(v_id_3048_))
{
case 0:
{
lean_object* v_s_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; 
v_s_3060_ = lean_ctor_get(v_id_3048_, 0);
lean_inc_ref(v_s_3060_);
lean_dec_ref_known(v_id_3048_, 1);
v___x_3061_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__6));
v___x_3062_ = lean_string_append(v___x_3061_, v_s_3060_);
lean_dec_ref(v_s_3060_);
v___x_3063_ = lean_string_append(v___x_3062_, v___x_3061_);
v___y_3043_ = v___x_3059_;
v___y_3044_ = v___x_3063_;
goto v___jp_3042_;
}
case 1:
{
lean_object* v_n_3064_; lean_object* v___x_3065_; 
v_n_3064_ = lean_ctor_get(v_id_3048_, 0);
lean_inc_ref(v_n_3064_);
lean_dec_ref_known(v_id_3048_, 1);
v___x_3065_ = l_Lean_JsonNumber_toString(v_n_3064_);
v___y_3043_ = v___x_3059_;
v___y_3044_ = v___x_3065_;
goto v___jp_3042_;
}
case 2:
{
lean_object* v___x_3066_; 
v___x_3066_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Lsp_Ipc_shutdown_spec__3___redArg___closed__7));
v___y_3043_ = v___x_3059_;
v___y_3044_ = v___x_3066_;
goto v___jp_3042_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___y_3074_; uint8_t v___y_3075_; 
lean_dec(v_id_3048_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1_spec__2(v_result_3049_);
v___y_3074_ = _res.v0;
v___y_3075_ = _res.v1;
}
if (v___y_3075_ == 0)
{
lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; uint8_t v_tag_3083_; 
lean_del_object(v___x_3051_);
lean_dec(v_expectedID_3035_);
v___x_3076_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__0));
v___x_3077_ = l_Lean_Json_compress(v_result_3049_);
v___x_3078_ = lean_string_append(v___x_3076_, v___x_3077_);
lean_dec_ref(v___x_3077_);
v___x_3079_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__1));
v___x_3080_ = lean_string_append(v___x_3078_, v___x_3079_);
v___x_3081_ = lean_string_append(v___x_3080_, v___y_3074_);
lean_dec(v___y_3074_);
v___x_3082_ = lean_mk_io_user_error(v___x_3081_);
v_tag_3083_ = 1;
struct lean_results_1 _res = {v___x_3082_, v_tag_3083_};
return _res;
}
else
{
lean_object* v___x_3085_; 
lean_dec(v_result_3049_);
if (v_isShared_3052_ == 0)
{
lean_ctor_set_tag(v___x_3051_, 0);
lean_ctor_set(v___x_3051_, 1, v___y_3074_);
lean_ctor_set(v___x_3051_, 0, v_expectedID_3035_);
v___x_3085_ = v___x_3051_;
goto v_reusejp_3084_;
}
else
{
lean_object* v_reuseFailAlloc_3087_; 
v_reuseFailAlloc_3087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3087_, 0, v_expectedID_3035_);
lean_ctor_set(v_reuseFailAlloc_3087_, 1, v___y_3074_);
v___x_3085_ = v_reuseFailAlloc_3087_;
goto v_reusejp_3084_;
}
v_reusejp_3084_:
{
uint8_t v_tag_3086_; 
v_tag_3086_ = 0;
struct lean_results_1 _res = {v___x_3085_, v_tag_3086_};
return _res;
}
}
}
}
}
case 3:
{
lean_object* v_id_3089_; uint8_t v_code_3090_; lean_object* v_message_3091_; lean_object* v_data_x3f_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___y_3096_; lean_object* v___y_3097_; lean_object* v___y_3098_; lean_object* v___y_3099_; lean_object* v___x_3122_; lean_object* v___y_3124_; 
lean_dec(v_expectedID_3035_);
v_id_3089_ = lean_ctor_get(v___y_3040_, 0);
lean_inc(v_id_3089_);
v_code_3090_ = lean_ctor_get_uint8(v___y_3040_, sizeof(void*)*3);
v_message_3091_ = lean_ctor_get(v___y_3040_, 1);
lean_inc_ref(v_message_3091_);
v_data_x3f_3092_ = lean_ctor_get(v___y_3040_, 2);
lean_inc(v_data_x3f_3092_);
lean_dec_ref_known(v___y_3040_, 3);
v___x_3093_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__2));
v___x_3094_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__7));
v___x_3122_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__11));
switch(lean_obj_tag(v_id_3089_))
{
case 0:
{
lean_object* v_s_3140_; lean_object* v___x_3142_; uint8_t v_isShared_3143_; uint8_t v_isSharedCheck_3147_; 
v_s_3140_ = lean_ctor_get(v_id_3089_, 0);
v_isSharedCheck_3147_ = !lean_is_exclusive(v_id_3089_);
if (v_isSharedCheck_3147_ == 0)
{
v___x_3142_ = v_id_3089_;
v_isShared_3143_ = v_isSharedCheck_3147_;
goto v_resetjp_3141_;
}
else
{
lean_inc(v_s_3140_);
lean_dec(v_id_3089_);
v___x_3142_ = lean_box(0);
v_isShared_3143_ = v_isSharedCheck_3147_;
goto v_resetjp_3141_;
}
v_resetjp_3141_:
{
lean_object* v___x_3145_; 
if (v_isShared_3143_ == 0)
{
lean_ctor_set_tag(v___x_3142_, 3);
v___x_3145_ = v___x_3142_;
goto v_reusejp_3144_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v_s_3140_);
v___x_3145_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3144_;
}
v_reusejp_3144_:
{
v___y_3124_ = v___x_3145_;
goto v___jp_3123_;
}
}
}
case 1:
{
lean_object* v_n_3148_; lean_object* v___x_3150_; uint8_t v_isShared_3151_; uint8_t v_isSharedCheck_3155_; 
v_n_3148_ = lean_ctor_get(v_id_3089_, 0);
v_isSharedCheck_3155_ = !lean_is_exclusive(v_id_3089_);
if (v_isSharedCheck_3155_ == 0)
{
v___x_3150_ = v_id_3089_;
v_isShared_3151_ = v_isSharedCheck_3155_;
goto v_resetjp_3149_;
}
else
{
lean_inc(v_n_3148_);
lean_dec(v_id_3089_);
v___x_3150_ = lean_box(0);
v_isShared_3151_ = v_isSharedCheck_3155_;
goto v_resetjp_3149_;
}
v_resetjp_3149_:
{
lean_object* v___x_3153_; 
if (v_isShared_3151_ == 0)
{
lean_ctor_set_tag(v___x_3150_, 2);
v___x_3153_ = v___x_3150_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v_n_3148_);
v___x_3153_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
v___y_3124_ = v___x_3153_;
goto v___jp_3123_;
}
}
}
case 2:
{
lean_object* v___x_3156_; 
v___x_3156_ = lean_box(0);
v___y_3124_ = v___x_3156_;
goto v___jp_3123_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3095_:
{
lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; uint8_t v_tag_3121_; 
lean_inc(v___y_3099_);
lean_inc_ref(v___y_3096_);
v___x_3100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3100_, 0, v___y_3096_);
lean_ctor_set(v___x_3100_, 1, v___y_3099_);
v___x_3101_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__8));
v___x_3102_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3102_, 0, v_message_3091_);
v___x_3103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3103_, 0, v___x_3101_);
lean_ctor_set(v___x_3103_, 1, v___x_3102_);
v___x_3104_ = lean_box(0);
v___x_3105_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3105_, 0, v___x_3103_);
lean_ctor_set(v___x_3105_, 1, v___x_3104_);
v___x_3106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3106_, 0, v___x_3100_);
lean_ctor_set(v___x_3106_, 1, v___x_3105_);
v___x_3107_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__9));
v___x_3108_ = l_Lean_Json_opt___at___00Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__2_spec__4(v___x_3107_, v_data_x3f_3092_);
lean_dec(v_data_x3f_3092_);
v___x_3109_ = l_List_appendTR___redArg(v___x_3106_, v___x_3108_);
v___x_3110_ = l_Lean_Json_mkObj(v___x_3109_);
lean_dec(v___x_3109_);
lean_inc_ref(v___y_3098_);
v___x_3111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3111_, 0, v___y_3098_);
lean_ctor_set(v___x_3111_, 1, v___x_3110_);
v___x_3112_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3112_, 0, v___x_3111_);
lean_ctor_set(v___x_3112_, 1, v___x_3104_);
v___x_3113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3113_, 0, v___y_3097_);
lean_ctor_set(v___x_3113_, 1, v___x_3112_);
v___x_3114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3114_, 0, v___x_3094_);
lean_ctor_set(v___x_3114_, 1, v___x_3113_);
v___x_3115_ = l_Lean_Json_mkObj(v___x_3114_);
lean_dec_ref_known(v___x_3114_, 2);
v___x_3116_ = l_Lean_Json_compress(v___x_3115_);
v___x_3117_ = lean_string_append(v___x_3093_, v___x_3116_);
lean_dec_ref(v___x_3116_);
v___x_3118_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__10));
v___x_3119_ = lean_string_append(v___x_3117_, v___x_3118_);
v___x_3120_ = lean_mk_io_user_error(v___x_3119_);
v_tag_3121_ = 1;
struct lean_results_1 _res = {v___x_3120_, v_tag_3121_};
return _res;
}
v___jp_3123_:
{
lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
v___x_3125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3125_, 0, v___x_3122_);
lean_ctor_set(v___x_3125_, 1, v___y_3124_);
v___x_3126_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__12));
v___x_3127_ = ((lean_object*)(l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__13));
switch(v_code_3090_)
{
case 0:
{
lean_object* v___x_3128_; 
v___x_3128_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__17);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3128_;
goto v___jp_3095_;
}
case 1:
{
lean_object* v___x_3129_; 
v___x_3129_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__21);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3129_;
goto v___jp_3095_;
}
case 2:
{
lean_object* v___x_3130_; 
v___x_3130_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__25);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3130_;
goto v___jp_3095_;
}
case 3:
{
lean_object* v___x_3131_; 
v___x_3131_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__29);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3131_;
goto v___jp_3095_;
}
case 4:
{
lean_object* v___x_3132_; 
v___x_3132_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__33);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3132_;
goto v___jp_3095_;
}
case 5:
{
lean_object* v___x_3133_; 
v___x_3133_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__37);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3133_;
goto v___jp_3095_;
}
case 6:
{
lean_object* v___x_3134_; 
v___x_3134_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__41);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3134_;
goto v___jp_3095_;
}
case 7:
{
lean_object* v___x_3135_; 
v___x_3135_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__45);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3135_;
goto v___jp_3095_;
}
case 8:
{
lean_object* v___x_3136_; 
v___x_3136_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__49);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3136_;
goto v___jp_3095_;
}
case 9:
{
lean_object* v___x_3137_; 
v___x_3137_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__53);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3137_;
goto v___jp_3095_;
}
case 10:
{
lean_object* v___x_3138_; 
v___x_3138_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__57);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3138_;
goto v___jp_3095_;
}
case 11:
{
lean_object* v___x_3139_; 
v___x_3139_ = lean_obj_once(&l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61, &l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61_once, _init_l_Lean_Lsp_Ipc_readResponseAs___redArg___closed__61);
v___y_3096_ = v___x_3127_;
v___y_3097_ = v___x_3125_;
v___y_3098_ = v___x_3126_;
v___y_3099_ = v___x_3139_;
goto v___jp_3095_;
}
default: LEAN_UNREACHABLE();
}
}
}
default: 
{
lean_dec(v___y_3040_);
goto _start;
}
}
v___jp_3042_:
{
lean_object* v___x_3045_; lean_object* v___x_3046_; uint8_t v_tag_3047_; 
v___x_3045_ = lean_string_append(v___y_3043_, v___y_3044_);
lean_dec_ref(v___y_3044_);
v___x_3046_ = lean_mk_io_user_error(v___x_3045_);
v_tag_3047_ = 1;
struct lean_results_1 _res = {v___x_3046_, v_tag_3047_};
return _res;
}
}
else
{
uint8_t v_tag_3159_; 
lean_dec(v_expectedID_3035_);
v_tag_3159_ = 1;
struct lean_results_1 _res = {v___y_3040_, v_tag_3159_};
return _res;
}
}
else
{
uint8_t v_tag_3160_; 
lean_dec(v_expectedID_3035_);
v_tag_3160_ = 1;
struct lean_results_1 _res = {v___y_3038_, v_tag_3160_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1___boxed(lean_object* v_expectedID_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_){
_start:
{
lean_object* v_res_3164_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1(v_expectedID_3161_, v_a_3162_);
v_res_3164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3164_, 0, _res.v0);
}
lean_dec_ref(v_a_3162_);
return v_res_3164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_expandModuleHierarchyImports(lean_object* v_requestNo_3169_, lean_object* v_uri_3170_, lean_object* v_a_3171_){
_start:
{
lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___y_3177_; uint8_t v___y_3178_; 
lean_inc(v_requestNo_3169_);
v___x_3173_ = l_Lean_JsonNumber_fromNat(v_requestNo_3169_);
v___x_3174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3174_, 0, v___x_3173_);
v___x_3175_ = ((lean_object*)(l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__0));
lean_inc_ref(v___x_3174_);
v___x_3176_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3176_, 0, v___x_3174_);
lean_ctor_set(v___x_3176_, 1, v___x_3175_);
lean_ctor_set(v___x_3176_, 2, v_uri_3170_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0(v___x_3176_, v_a_3171_);
v___y_3177_ = _res.v0;
v___y_3178_ = _res.v1;
}
if (v___y_3178_ == 0)
{
lean_object* v___y_3179_; uint8_t v___y_3180_; 
lean_dec(v___y_3177_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1(v___x_3174_, v_a_3171_);
v___y_3179_ = _res.v0;
v___y_3180_ = _res.v1;
}
if (v___y_3180_ == 0)
{
lean_object* v_result_3181_; lean_object* v___x_3183_; uint8_t v_isShared_3184_; uint8_t v_isSharedCheck_3218_; 
v_result_3181_ = lean_ctor_get(v___y_3179_, 1);
v_isSharedCheck_3218_ = !lean_is_exclusive(v___y_3179_);
if (v_isSharedCheck_3218_ == 0)
{
lean_object* v_unused_3219_; 
v_unused_3219_ = lean_ctor_get(v___y_3179_, 0);
lean_dec(v_unused_3219_);
v___x_3183_ = v___y_3179_;
v_isShared_3184_ = v_isSharedCheck_3218_;
goto v_resetjp_3182_;
}
else
{
lean_inc(v_result_3181_);
lean_dec(v___y_3179_);
v___x_3183_ = lean_box(0);
v_isShared_3184_ = v_isSharedCheck_3218_;
goto v_resetjp_3182_;
}
v_resetjp_3182_:
{
lean_object* v___x_3185_; lean_object* v___x_3186_; 
v___x_3185_ = lean_unsigned_to_nat(1u);
v___x_3186_ = lean_nat_add(v_requestNo_3169_, v___x_3185_);
lean_dec(v_requestNo_3169_);
if (lean_obj_tag(v_result_3181_) == 1)
{
lean_object* v_val_3187_; lean_object* v___x_3189_; uint8_t v_isShared_3190_; uint8_t v_isSharedCheck_3212_; 
v_val_3187_ = lean_ctor_get(v_result_3181_, 0);
v_isSharedCheck_3212_ = !lean_is_exclusive(v_result_3181_);
if (v_isSharedCheck_3212_ == 0)
{
v___x_3189_ = v_result_3181_;
v_isShared_3190_ = v_isSharedCheck_3212_;
goto v_resetjp_3188_;
}
else
{
lean_inc(v_val_3187_);
lean_dec(v_result_3181_);
v___x_3189_ = lean_box(0);
v_isShared_3190_ = v_isSharedCheck_3212_;
goto v_resetjp_3188_;
}
v_resetjp_3188_:
{
lean_object* v___x_3191_; lean_object* v___x_3193_; 
v___x_3191_ = ((lean_object*)(l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__1));
if (v_isShared_3184_ == 0)
{
lean_ctor_set(v___x_3183_, 1, v___x_3191_);
lean_ctor_set(v___x_3183_, 0, v_val_3187_);
v___x_3193_ = v___x_3183_;
goto v_reusejp_3192_;
}
else
{
lean_object* v_reuseFailAlloc_3211_; 
v_reuseFailAlloc_3211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3211_, 0, v_val_3187_);
lean_ctor_set(v_reuseFailAlloc_3211_, 1, v___x_3191_);
v___x_3193_ = v_reuseFailAlloc_3211_;
goto v_reusejp_3192_;
}
v_reusejp_3192_:
{
lean_object* v___x_3194_; lean_object* v___y_3195_; uint8_t v___y_3196_; 
v___x_3194_ = lean_box(1);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go(v___x_3186_, v___x_3193_, v___x_3194_, v_a_3171_);
v___y_3195_ = _res.v0;
v___y_3196_ = _res.v1;
}
if (v___y_3196_ == 0)
{
lean_object* v_fst_3197_; lean_object* v_snd_3198_; lean_object* v___x_3200_; uint8_t v_isShared_3201_; uint8_t v_isSharedCheck_3209_; 
v_fst_3197_ = lean_ctor_get(v___y_3195_, 0);
v_snd_3198_ = lean_ctor_get(v___y_3195_, 1);
v_isSharedCheck_3209_ = !lean_is_exclusive(v___y_3195_);
if (v_isSharedCheck_3209_ == 0)
{
v___x_3200_ = v___y_3195_;
v_isShared_3201_ = v_isSharedCheck_3209_;
goto v_resetjp_3199_;
}
else
{
lean_inc(v_snd_3198_);
lean_inc(v_fst_3197_);
lean_dec(v___y_3195_);
v___x_3200_ = lean_box(0);
v_isShared_3201_ = v_isSharedCheck_3209_;
goto v_resetjp_3199_;
}
v_resetjp_3199_:
{
lean_object* v___x_3203_; 
if (v_isShared_3190_ == 0)
{
lean_ctor_set(v___x_3189_, 0, v_fst_3197_);
v___x_3203_ = v___x_3189_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v_fst_3197_);
v___x_3203_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
lean_object* v___x_3205_; 
if (v_isShared_3201_ == 0)
{
lean_ctor_set(v___x_3200_, 0, v___x_3203_);
v___x_3205_ = v___x_3200_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v___x_3203_);
lean_ctor_set(v_reuseFailAlloc_3207_, 1, v_snd_3198_);
v___x_3205_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
uint8_t v_tag_3206_; 
v_tag_3206_ = 0;
struct lean_results_1 _res = {v___x_3205_, v_tag_3206_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3210_; 
lean_del_object(v___x_3189_);
v_tag_3210_ = 1;
struct lean_results_1 _res = {v___y_3195_, v_tag_3210_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3213_; lean_object* v___x_3215_; 
lean_dec(v_result_3181_);
v___x_3213_ = lean_box(0);
if (v_isShared_3184_ == 0)
{
lean_ctor_set(v___x_3183_, 1, v___x_3186_);
lean_ctor_set(v___x_3183_, 0, v___x_3213_);
v___x_3215_ = v___x_3183_;
goto v_reusejp_3214_;
}
else
{
lean_object* v_reuseFailAlloc_3217_; 
v_reuseFailAlloc_3217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3217_, 0, v___x_3213_);
lean_ctor_set(v_reuseFailAlloc_3217_, 1, v___x_3186_);
v___x_3215_ = v_reuseFailAlloc_3217_;
goto v_reusejp_3214_;
}
v_reusejp_3214_:
{
uint8_t v_tag_3216_; 
v_tag_3216_ = 0;
struct lean_results_1 _res = {v___x_3215_, v_tag_3216_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3220_; 
lean_dec(v_requestNo_3169_);
v_tag_3220_ = 1;
struct lean_results_1 _res = {v___y_3179_, v_tag_3220_};
return _res;
}
}
else
{
uint8_t v_tag_3221_; 
lean_dec_ref_known(v___x_3174_, 1);
lean_dec(v_requestNo_3169_);
v_tag_3221_ = 1;
struct lean_results_1 _res = {v___y_3177_, v_tag_3221_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_expandModuleHierarchyImports___boxed(lean_object* v_requestNo_3222_, lean_object* v_uri_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_){
_start:
{
lean_object* v_res_3226_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_expandModuleHierarchyImports(v_requestNo_3222_, v_uri_3223_, v_a_3224_);
v_res_3226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3226_, 0, _res.v0);
}
lean_dec_ref(v_a_3224_);
return v_res_3226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0_spec__1(lean_object* v_v_3227_){
_start:
{
lean_object* v___x_3228_; 
v___x_3228_ = l_Lean_Lsp_instToJsonLeanModuleHierarchyImportedByParams_toJson(v_v_3227_);
return l_Lean_Json_Structured_fromJson_x3f(v___x_3228_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0_spec__1___boxed(lean_object* v_v_3231_){
_start:
{
lean_object* v_res_3232_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0_spec__1(v_v_3231_);
v_res_3232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3232_, 0, _res.v0);
}
lean_dec_ref(v_v_3231_);
return v_res_3232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0(lean_object* v_h_3233_, lean_object* v_r_3234_){
_start:
{
lean_object* v_id_3236_; lean_object* v_method_3237_; lean_object* v_param_3238_; lean_object* v___x_3240_; uint8_t v_isShared_3241_; uint8_t v_isSharedCheck_3253_; 
v_id_3236_ = lean_ctor_get(v_r_3234_, 0);
v_method_3237_ = lean_ctor_get(v_r_3234_, 1);
v_param_3238_ = lean_ctor_get(v_r_3234_, 2);
v_isSharedCheck_3253_ = !lean_is_exclusive(v_r_3234_);
if (v_isSharedCheck_3253_ == 0)
{
v___x_3240_ = v_r_3234_;
v_isShared_3241_ = v_isSharedCheck_3253_;
goto v_resetjp_3239_;
}
else
{
lean_inc(v_param_3238_);
lean_inc(v_method_3237_);
lean_inc(v_id_3236_);
lean_dec(v_r_3234_);
v___x_3240_ = lean_box(0);
v_isShared_3241_ = v_isSharedCheck_3253_;
goto v_resetjp_3239_;
}
v_resetjp_3239_:
{
lean_object* v___y_3243_; lean_object* v___y_3249_; uint8_t v___y_3250_; 
{
struct lean_results_1 _res = l_Lean_Json_toStructured_x3f___at___00Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0_spec__1(v_param_3238_);
v___y_3249_ = _res.v0;
v___y_3250_ = _res.v1;
}
lean_dec(v_param_3238_);
if (v___y_3250_ == 0)
{
lean_object* v___x_3251_; 
lean_dec(v___y_3249_);
v___x_3251_ = lean_box(0);
v___y_3243_ = v___x_3251_;
goto v___jp_3242_;
}
else
{
lean_object* v___x_3252_; 
v___x_3252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3252_, 0, v___y_3249_);
v___y_3243_ = v___x_3252_;
goto v___jp_3242_;
}
v___jp_3242_:
{
lean_object* v___x_3245_; 
if (v_isShared_3241_ == 0)
{
lean_ctor_set(v___x_3240_, 2, v___y_3243_);
v___x_3245_ = v___x_3240_;
goto v_reusejp_3244_;
}
else
{
lean_object* v_reuseFailAlloc_3248_; 
v_reuseFailAlloc_3248_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3248_, 0, v_id_3236_);
lean_ctor_set(v_reuseFailAlloc_3248_, 1, v_method_3237_);
lean_ctor_set(v_reuseFailAlloc_3248_, 2, v___y_3243_);
v___x_3245_ = v_reuseFailAlloc_3248_;
goto v_reusejp_3244_;
}
v_reusejp_3244_:
{
return l_Lean_IO_FS_Stream_writeLspMessage(v_h_3233_, v___x_3245_);
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0___boxed(lean_object* v_h_3254_, lean_object* v_r_3255_, lean_object* v_a_3256_){
_start:
{
lean_object* v_res_3257_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0(v_h_3254_, v_r_3255_);
v_res_3257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3257_, 0, _res.v0);
}
return v_res_3257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0(lean_object* v_r_3258_, lean_object* v_a_3259_){
_start:
{
lean_object* v___y_3261_; uint8_t v___y_3262_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_stdin(v_a_3259_);
v___y_3261_ = _res.v0;
v___y_3262_ = _res.v1;
}
return l_Lean_IO_FS_Stream_writeLspRequest___at___00Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0_spec__0(v___y_3261_, v_r_3258_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0___boxed(lean_object* v_r_3265_, lean_object* v_a_3266_, lean_object* v_a_3267_){
_start:
{
lean_object* v_res_3268_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0(v_r_3265_, v_a_3266_);
v_res_3268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3268_, 0, _res.v0);
}
lean_dec_ref(v_a_3266_);
return v_res_3268_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go(lean_object* v_requestNo_3270_, lean_object* v_item_3271_, lean_object* v_visited_3272_, lean_object* v_a_3273_){
_start:
{
lean_object* v_module_3275_; lean_object* v_name_3276_; uint8_t v___x_3277_; 
v_module_3275_ = lean_ctor_get(v_item_3271_, 0);
v_name_3276_ = lean_ctor_get(v_module_3275_, 0);
v___x_3277_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__0___redArg(v_name_3276_, v_visited_3272_);
if (v___x_3277_ == 0)
{
lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___y_3282_; uint8_t v___y_3283_; 
lean_inc(v_requestNo_3270_);
v___x_3278_ = l_Lean_JsonNumber_fromNat(v_requestNo_3270_);
v___x_3279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3279_, 0, v___x_3278_);
v___x_3280_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go___closed__0));
lean_inc_ref(v_module_3275_);
lean_inc_ref(v___x_3279_);
v___x_3281_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3281_, 0, v___x_3279_);
lean_ctor_set(v___x_3281_, 1, v___x_3280_);
lean_ctor_set(v___x_3281_, 2, v_module_3275_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__0(v___x_3281_, v_a_3273_);
v___y_3282_ = _res.v0;
v___y_3283_ = _res.v1;
}
if (v___y_3283_ == 0)
{
lean_object* v___y_3284_; uint8_t v___y_3285_; 
lean_dec(v___y_3282_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go_spec__1(v___x_3279_, v_a_3273_);
v___y_3284_ = _res.v0;
v___y_3285_ = _res.v1;
}
if (v___y_3285_ == 0)
{
lean_object* v_result_3286_; lean_object* v___x_3288_; uint8_t v_isShared_3289_; uint8_t v_isSharedCheck_3314_; 
v_result_3286_ = lean_ctor_get(v___y_3284_, 1);
v_isSharedCheck_3314_ = !lean_is_exclusive(v___y_3284_);
if (v_isSharedCheck_3314_ == 0)
{
lean_object* v_unused_3315_; 
v_unused_3315_ = lean_ctor_get(v___y_3284_, 0);
lean_dec(v_unused_3315_);
v___x_3288_ = v___y_3284_;
v_isShared_3289_ = v_isSharedCheck_3314_;
goto v_resetjp_3287_;
}
else
{
lean_inc(v_result_3286_);
lean_dec(v___y_3284_);
v___x_3288_ = lean_box(0);
v_isShared_3289_ = v_isSharedCheck_3314_;
goto v_resetjp_3287_;
}
v_resetjp_3287_:
{
lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3296_; 
v___x_3290_ = lean_box(0);
lean_inc_ref(v_name_3276_);
v___x_3291_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandIncomingCallHierarchy_go_spec__4___redArg(v_name_3276_, v___x_3290_, v_visited_3272_);
v___x_3292_ = lean_unsigned_to_nat(1u);
v___x_3293_ = lean_nat_add(v_requestNo_3270_, v___x_3292_);
lean_dec(v_requestNo_3270_);
v___x_3294_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__1));
if (v_isShared_3289_ == 0)
{
lean_ctor_set(v___x_3288_, 1, v___x_3294_);
lean_ctor_set(v___x_3288_, 0, v___x_3293_);
v___x_3296_ = v___x_3288_;
goto v_reusejp_3295_;
}
else
{
lean_object* v_reuseFailAlloc_3313_; 
v_reuseFailAlloc_3313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3313_, 0, v___x_3293_);
lean_ctor_set(v_reuseFailAlloc_3313_, 1, v___x_3294_);
v___x_3296_ = v_reuseFailAlloc_3313_;
goto v_reusejp_3295_;
}
v_reusejp_3295_:
{
size_t v_sz_3297_; size_t v___x_3298_; lean_object* v___y_3299_; uint8_t v___y_3300_; 
v_sz_3297_ = lean_array_size(v_result_3286_);
v___x_3298_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__1(v___x_3291_, v_result_3286_, v_sz_3297_, v___x_3298_, v___x_3296_, v_a_3273_);
v___y_3299_ = _res.v0;
v___y_3300_ = _res.v1;
}
lean_dec(v_result_3286_);
if (v___y_3300_ == 0)
{
lean_object* v_fst_3301_; lean_object* v_snd_3302_; lean_object* v___x_3304_; uint8_t v_isShared_3305_; uint8_t v_isSharedCheck_3311_; 
v_fst_3301_ = lean_ctor_get(v___y_3299_, 0);
v_snd_3302_ = lean_ctor_get(v___y_3299_, 1);
v_isSharedCheck_3311_ = !lean_is_exclusive(v___y_3299_);
if (v_isSharedCheck_3311_ == 0)
{
v___x_3304_ = v___y_3299_;
v_isShared_3305_ = v_isSharedCheck_3311_;
goto v_resetjp_3303_;
}
else
{
lean_inc(v_snd_3302_);
lean_inc(v_fst_3301_);
lean_dec(v___y_3299_);
v___x_3304_ = lean_box(0);
v_isShared_3305_ = v_isSharedCheck_3311_;
goto v_resetjp_3303_;
}
v_resetjp_3303_:
{
lean_object* v___x_3306_; lean_object* v___x_3308_; 
v___x_3306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3306_, 0, v_item_3271_);
lean_ctor_set(v___x_3306_, 1, v_snd_3302_);
if (v_isShared_3305_ == 0)
{
lean_ctor_set(v___x_3304_, 1, v_fst_3301_);
lean_ctor_set(v___x_3304_, 0, v___x_3306_);
v___x_3308_ = v___x_3304_;
goto v_reusejp_3307_;
}
else
{
lean_object* v_reuseFailAlloc_3310_; 
v_reuseFailAlloc_3310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3310_, 0, v___x_3306_);
lean_ctor_set(v_reuseFailAlloc_3310_, 1, v_fst_3301_);
v___x_3308_ = v_reuseFailAlloc_3310_;
goto v_reusejp_3307_;
}
v_reusejp_3307_:
{
uint8_t v_tag_3309_; 
v_tag_3309_ = 0;
struct lean_results_1 _res = {v___x_3308_, v_tag_3309_};
return _res;
}
}
}
else
{
uint8_t v_tag_3312_; 
lean_dec_ref(v_item_3271_);
v_tag_3312_ = 1;
struct lean_results_1 _res = {v___y_3299_, v_tag_3312_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3316_; 
lean_dec(v_visited_3272_);
lean_dec_ref(v_item_3271_);
lean_dec(v_requestNo_3270_);
v_tag_3316_ = 1;
struct lean_results_1 _res = {v___y_3284_, v_tag_3316_};
return _res;
}
}
else
{
uint8_t v_tag_3317_; 
lean_dec_ref_known(v___x_3279_, 1);
lean_dec(v_visited_3272_);
lean_dec_ref(v_item_3271_);
lean_dec(v_requestNo_3270_);
v_tag_3317_ = 1;
struct lean_results_1 _res = {v___y_3282_, v_tag_3317_};
return _res;
}
}
else
{
lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; uint8_t v_tag_3321_; 
lean_dec(v_visited_3272_);
v___x_3318_ = ((lean_object*)(l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImports_go___closed__1));
v___x_3319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3319_, 0, v_item_3271_);
lean_ctor_set(v___x_3319_, 1, v___x_3318_);
v___x_3320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3320_, 0, v___x_3319_);
lean_ctor_set(v___x_3320_, 1, v_requestNo_3270_);
v_tag_3321_ = 0;
struct lean_results_1 _res = {v___x_3320_, v_tag_3321_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__1(lean_object* v___x_3322_, lean_object* v_as_3323_, size_t v_sz_3324_, size_t v_i_3325_, lean_object* v_b_3326_, lean_object* v___y_3327_){
_start:
{
uint8_t v___x_3329_; 
v___x_3329_ = lean_usize_dec_lt(v_i_3325_, v_sz_3324_);
if (v___x_3329_ == 0)
{
uint8_t v_tag_3330_; 
lean_dec(v___x_3322_);
v_tag_3330_ = 0;
struct lean_results_1 _res = {v_b_3326_, v_tag_3330_};
return _res;
}
else
{
lean_object* v_fst_3331_; lean_object* v_snd_3332_; lean_object* v_a_3333_; lean_object* v___y_3334_; uint8_t v___y_3335_; 
v_fst_3331_ = lean_ctor_get(v_b_3326_, 0);
lean_inc(v_fst_3331_);
v_snd_3332_ = lean_ctor_get(v_b_3326_, 1);
lean_inc(v_snd_3332_);
lean_dec_ref(v_b_3326_);
v_a_3333_ = lean_array_uget_borrowed(v_as_3323_, v_i_3325_);
lean_inc(v___x_3322_);
lean_inc(v_a_3333_);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go(v_fst_3331_, v_a_3333_, v___x_3322_, v___y_3327_);
v___y_3334_ = _res.v0;
v___y_3335_ = _res.v1;
}
if (v___y_3335_ == 0)
{
lean_object* v_fst_3336_; lean_object* v_snd_3337_; lean_object* v___x_3339_; uint8_t v_isShared_3340_; uint8_t v_isSharedCheck_3349_; 
v_fst_3336_ = lean_ctor_get(v___y_3334_, 0);
v_snd_3337_ = lean_ctor_get(v___y_3334_, 1);
v_isSharedCheck_3349_ = !lean_is_exclusive(v___y_3334_);
if (v_isSharedCheck_3349_ == 0)
{
v___x_3339_ = v___y_3334_;
v_isShared_3340_ = v_isSharedCheck_3349_;
goto v_resetjp_3338_;
}
else
{
lean_inc(v_snd_3337_);
lean_inc(v_fst_3336_);
lean_dec(v___y_3334_);
v___x_3339_ = lean_box(0);
v_isShared_3340_ = v_isSharedCheck_3349_;
goto v_resetjp_3338_;
}
v_resetjp_3338_:
{
lean_object* v___x_3341_; lean_object* v___x_3343_; 
v___x_3341_ = lean_array_push(v_snd_3332_, v_fst_3336_);
if (v_isShared_3340_ == 0)
{
lean_ctor_set(v___x_3339_, 1, v___x_3341_);
lean_ctor_set(v___x_3339_, 0, v_snd_3337_);
v___x_3343_ = v___x_3339_;
goto v_reusejp_3342_;
}
else
{
lean_object* v_reuseFailAlloc_3348_; 
v_reuseFailAlloc_3348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3348_, 0, v_snd_3337_);
lean_ctor_set(v_reuseFailAlloc_3348_, 1, v___x_3341_);
v___x_3343_ = v_reuseFailAlloc_3348_;
goto v_reusejp_3342_;
}
v_reusejp_3342_:
{
size_t v___x_3344_; size_t v___x_3345_; 
v___x_3344_ = ((size_t)1ULL);
v___x_3345_ = lean_usize_add(v_i_3325_, v___x_3344_);
v_i_3325_ = v___x_3345_;
v_b_3326_ = v___x_3343_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3350_; 
lean_dec(v_snd_3332_);
lean_dec(v___x_3322_);
v_tag_3350_ = 1;
struct lean_results_1 _res = {v___y_3334_, v_tag_3350_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__1___boxed(lean_object* v___x_3351_, lean_object* v_as_3352_, lean_object* v_sz_3353_, lean_object* v_i_3354_, lean_object* v_b_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_){
_start:
{
size_t v_sz_boxed_3358_; size_t v_i_boxed_3359_; lean_object* v_res_3360_; 
v_sz_boxed_3358_ = lean_unbox_usize(v_sz_3353_);
lean_dec(v_sz_3353_);
v_i_boxed_3359_ = lean_unbox_usize(v_i_3354_);
lean_dec(v_i_3354_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go_spec__1(v___x_3351_, v_as_3352_, v_sz_boxed_3358_, v_i_boxed_3359_, v_b_3355_, v___y_3356_);
v_res_3360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3360_, 0, _res.v0);
}
lean_dec_ref(v___y_3356_);
lean_dec_ref(v_as_3352_);
return v_res_3360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go___boxed(lean_object* v_requestNo_3361_, lean_object* v_item_3362_, lean_object* v_visited_3363_, lean_object* v_a_3364_, lean_object* v_a_3365_){
_start:
{
lean_object* v_res_3366_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go(v_requestNo_3361_, v_item_3362_, v_visited_3363_, v_a_3364_);
v_res_3366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3366_, 0, _res.v0);
}
lean_dec_ref(v_a_3364_);
return v_res_3366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_expandModuleHierarchyImportedBy(lean_object* v_requestNo_3367_, lean_object* v_uri_3368_, lean_object* v_a_3369_){
_start:
{
lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___y_3375_; uint8_t v___y_3376_; 
lean_inc(v_requestNo_3367_);
v___x_3371_ = l_Lean_JsonNumber_fromNat(v_requestNo_3367_);
v___x_3372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3372_, 0, v___x_3371_);
v___x_3373_ = ((lean_object*)(l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__0));
lean_inc_ref(v___x_3372_);
v___x_3374_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3374_, 0, v___x_3372_);
lean_ctor_set(v___x_3374_, 1, v___x_3373_);
lean_ctor_set(v___x_3374_, 2, v_uri_3368_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_writeRequest___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__0(v___x_3374_, v_a_3369_);
v___y_3375_ = _res.v0;
v___y_3376_ = _res.v1;
}
if (v___y_3376_ == 0)
{
lean_object* v___y_3377_; uint8_t v___y_3378_; 
lean_dec(v___y_3375_);
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_readResponseAs___at___00Lean_Lsp_Ipc_expandModuleHierarchyImports_spec__1(v___x_3372_, v_a_3369_);
v___y_3377_ = _res.v0;
v___y_3378_ = _res.v1;
}
if (v___y_3378_ == 0)
{
lean_object* v_result_3379_; lean_object* v___x_3381_; uint8_t v_isShared_3382_; uint8_t v_isSharedCheck_3416_; 
v_result_3379_ = lean_ctor_get(v___y_3377_, 1);
v_isSharedCheck_3416_ = !lean_is_exclusive(v___y_3377_);
if (v_isSharedCheck_3416_ == 0)
{
lean_object* v_unused_3417_; 
v_unused_3417_ = lean_ctor_get(v___y_3377_, 0);
lean_dec(v_unused_3417_);
v___x_3381_ = v___y_3377_;
v_isShared_3382_ = v_isSharedCheck_3416_;
goto v_resetjp_3380_;
}
else
{
lean_inc(v_result_3379_);
lean_dec(v___y_3377_);
v___x_3381_ = lean_box(0);
v_isShared_3382_ = v_isSharedCheck_3416_;
goto v_resetjp_3380_;
}
v_resetjp_3380_:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; 
v___x_3383_ = lean_unsigned_to_nat(1u);
v___x_3384_ = lean_nat_add(v_requestNo_3367_, v___x_3383_);
lean_dec(v_requestNo_3367_);
if (lean_obj_tag(v_result_3379_) == 1)
{
lean_object* v_val_3385_; lean_object* v___x_3387_; uint8_t v_isShared_3388_; uint8_t v_isSharedCheck_3410_; 
v_val_3385_ = lean_ctor_get(v_result_3379_, 0);
v_isSharedCheck_3410_ = !lean_is_exclusive(v_result_3379_);
if (v_isSharedCheck_3410_ == 0)
{
v___x_3387_ = v_result_3379_;
v_isShared_3388_ = v_isSharedCheck_3410_;
goto v_resetjp_3386_;
}
else
{
lean_inc(v_val_3385_);
lean_dec(v_result_3379_);
v___x_3387_ = lean_box(0);
v_isShared_3388_ = v_isSharedCheck_3410_;
goto v_resetjp_3386_;
}
v_resetjp_3386_:
{
lean_object* v___x_3389_; lean_object* v___x_3391_; 
v___x_3389_ = ((lean_object*)(l_Lean_Lsp_Ipc_expandModuleHierarchyImports___closed__1));
if (v_isShared_3382_ == 0)
{
lean_ctor_set(v___x_3381_, 1, v___x_3389_);
lean_ctor_set(v___x_3381_, 0, v_val_3385_);
v___x_3391_ = v___x_3381_;
goto v_reusejp_3390_;
}
else
{
lean_object* v_reuseFailAlloc_3409_; 
v_reuseFailAlloc_3409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3409_, 0, v_val_3385_);
lean_ctor_set(v_reuseFailAlloc_3409_, 1, v___x_3389_);
v___x_3391_ = v_reuseFailAlloc_3409_;
goto v_reusejp_3390_;
}
v_reusejp_3390_:
{
lean_object* v___x_3392_; lean_object* v___y_3393_; uint8_t v___y_3394_; 
v___x_3392_ = lean_box(1);
{
struct lean_results_1 _res = l___private_Lean_Data_Lsp_Ipc_0__Lean_Lsp_Ipc_expandModuleHierarchyImportedBy_go(v___x_3384_, v___x_3391_, v___x_3392_, v_a_3369_);
v___y_3393_ = _res.v0;
v___y_3394_ = _res.v1;
}
if (v___y_3394_ == 0)
{
lean_object* v_fst_3395_; lean_object* v_snd_3396_; lean_object* v___x_3398_; uint8_t v_isShared_3399_; uint8_t v_isSharedCheck_3407_; 
v_fst_3395_ = lean_ctor_get(v___y_3393_, 0);
v_snd_3396_ = lean_ctor_get(v___y_3393_, 1);
v_isSharedCheck_3407_ = !lean_is_exclusive(v___y_3393_);
if (v_isSharedCheck_3407_ == 0)
{
v___x_3398_ = v___y_3393_;
v_isShared_3399_ = v_isSharedCheck_3407_;
goto v_resetjp_3397_;
}
else
{
lean_inc(v_snd_3396_);
lean_inc(v_fst_3395_);
lean_dec(v___y_3393_);
v___x_3398_ = lean_box(0);
v_isShared_3399_ = v_isSharedCheck_3407_;
goto v_resetjp_3397_;
}
v_resetjp_3397_:
{
lean_object* v___x_3401_; 
if (v_isShared_3388_ == 0)
{
lean_ctor_set(v___x_3387_, 0, v_fst_3395_);
v___x_3401_ = v___x_3387_;
goto v_reusejp_3400_;
}
else
{
lean_object* v_reuseFailAlloc_3406_; 
v_reuseFailAlloc_3406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3406_, 0, v_fst_3395_);
v___x_3401_ = v_reuseFailAlloc_3406_;
goto v_reusejp_3400_;
}
v_reusejp_3400_:
{
lean_object* v___x_3403_; 
if (v_isShared_3399_ == 0)
{
lean_ctor_set(v___x_3398_, 0, v___x_3401_);
v___x_3403_ = v___x_3398_;
goto v_reusejp_3402_;
}
else
{
lean_object* v_reuseFailAlloc_3405_; 
v_reuseFailAlloc_3405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3405_, 0, v___x_3401_);
lean_ctor_set(v_reuseFailAlloc_3405_, 1, v_snd_3396_);
v___x_3403_ = v_reuseFailAlloc_3405_;
goto v_reusejp_3402_;
}
v_reusejp_3402_:
{
uint8_t v_tag_3404_; 
v_tag_3404_ = 0;
struct lean_results_1 _res = {v___x_3403_, v_tag_3404_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3408_; 
lean_del_object(v___x_3387_);
v_tag_3408_ = 1;
struct lean_results_1 _res = {v___y_3393_, v_tag_3408_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3411_; lean_object* v___x_3413_; 
lean_dec(v_result_3379_);
v___x_3411_ = lean_box(0);
if (v_isShared_3382_ == 0)
{
lean_ctor_set(v___x_3381_, 1, v___x_3384_);
lean_ctor_set(v___x_3381_, 0, v___x_3411_);
v___x_3413_ = v___x_3381_;
goto v_reusejp_3412_;
}
else
{
lean_object* v_reuseFailAlloc_3415_; 
v_reuseFailAlloc_3415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3415_, 0, v___x_3411_);
lean_ctor_set(v_reuseFailAlloc_3415_, 1, v___x_3384_);
v___x_3413_ = v_reuseFailAlloc_3415_;
goto v_reusejp_3412_;
}
v_reusejp_3412_:
{
uint8_t v_tag_3414_; 
v_tag_3414_ = 0;
struct lean_results_1 _res = {v___x_3413_, v_tag_3414_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3418_; 
lean_dec(v_requestNo_3367_);
v_tag_3418_ = 1;
struct lean_results_1 _res = {v___y_3377_, v_tag_3418_};
return _res;
}
}
else
{
uint8_t v_tag_3419_; 
lean_dec_ref_known(v___x_3372_, 1);
lean_dec(v_requestNo_3367_);
v_tag_3419_ = 1;
struct lean_results_1 _res = {v___y_3375_, v_tag_3419_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_expandModuleHierarchyImportedBy___boxed(lean_object* v_requestNo_3420_, lean_object* v_uri_3421_, lean_object* v_a_3422_, lean_object* v_a_3423_){
_start:
{
lean_object* v_res_3424_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_expandModuleHierarchyImportedBy(v_requestNo_3420_, v_uri_3421_, v_a_3422_);
v_res_3424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3424_, 0, _res.v0);
}
lean_dec_ref(v_a_3422_);
return v_res_3424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_runWith___redArg(lean_object* v_lean_3427_, lean_object* v_args_3428_, lean_object* v_test_3429_){
_start:
{
lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; uint8_t v___x_3434_; uint8_t v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___x_3431_ = ((lean_object*)(l_Lean_Lsp_Ipc_ipcStdioConfig));
v___x_3432_ = lean_box(0);
v___x_3433_ = ((lean_object*)(l_Lean_Lsp_Ipc_runWith___redArg___closed__0));
v___x_3434_ = 1;
v___x_3435_ = 0;
v___x_3436_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_3436_, 0, v___x_3431_);
lean_ctor_set(v___x_3436_, 1, v_lean_3427_);
lean_ctor_set(v___x_3436_, 2, v_args_3428_);
lean_ctor_set(v___x_3436_, 3, v___x_3432_);
lean_ctor_set(v___x_3436_, 4, v___x_3433_);
lean_ctor_set_uint8(v___x_3436_, sizeof(void*)*5, v___x_3434_);
lean_ctor_set_uint8(v___x_3436_, sizeof(void*)*5 + 1, v___x_3435_);
v___x_3437_ = lean_io_process_spawn(v___x_3436_);
if (lean_ptr_tag(v___x_3437_) == 0)
{
lean_object* v_a_3438_; lean_object* v___x_3439_; 
v_a_3438_ = lean_ctor_get(v___x_3437_, 0);
lean_inc(v_a_3438_);
lean_dec_ref_known(v___x_3437_, 1);
v___x_3439_ = lean_apply_2(v_test_3429_, v_a_3438_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3439_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3439_);
lean_dec_ref(v___x_3439_);
return _res;
}
else
{
lean_object* v_a_3440_; uint8_t v_tag_3441_; 
lean_dec_ref(v_test_3429_);
v_a_3440_ = lean_ctor_get(v___x_3437_, 0);
lean_inc(v_a_3440_);
lean_dec_ref_known(v___x_3437_, 1);
v_tag_3441_ = 1;
struct lean_results_1 _res = {v_a_3440_, v_tag_3441_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_runWith___redArg___boxed(lean_object* v_lean_3442_, lean_object* v_args_3443_, lean_object* v_test_3444_, lean_object* v_a_3445_){
_start:
{
lean_object* v_res_3446_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_runWith___redArg(v_lean_3442_, v_args_3443_, v_test_3444_);
v_res_3446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3446_, 0, _res.v0);
}
return v_res_3446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_Ipc_runWith(lean_object* v_00_u03b1_3447_, lean_object* v_lean_3448_, lean_object* v_args_3449_, lean_object* v_test_3450_){
_start:
{
return l_Lean_Lsp_Ipc_runWith___redArg(v_lean_3448_, v_args_3449_, v_test_3450_);
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_Ipc_runWith___boxed(lean_object* v_00_u03b1_3454_, lean_object* v_lean_3455_, lean_object* v_args_3456_, lean_object* v_test_3457_, lean_object* v_a_3458_){
_start:
{
lean_object* v_res_3459_; 
{
struct lean_results_1 _res = l_Lean_Lsp_Ipc_runWith(v_00_u03b1_3454_, v_lean_3455_, v_args_3456_, v_test_3457_);
v_res_3459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3459_, 0, _res.v0);
}
return v_res_3459_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp_Communication(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Lsp_Diagnostics(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Lsp_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sort_Impl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Lsp_LanguageFeatures(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Lsp_Ipc(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Lsp_Communication(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sort_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_LanguageFeatures(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Lsp_Ipc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Lsp_Communication(uint8_t builtin);
lean_object* initialize_Lean_Data_Lsp_Diagnostics(uint8_t builtin);
lean_object* initialize_Lean_Data_Lsp_Extra(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sort_Impl(uint8_t builtin);
lean_object* initialize_Lean_Data_Lsp_LanguageFeatures(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Lsp_Ipc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Lsp_Communication(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Lsp_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Lsp_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Sort_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Lsp_LanguageFeatures(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_Ipc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Lsp_Ipc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Lsp_Ipc(builtin);
}
#ifdef __cplusplus
}
#endif
