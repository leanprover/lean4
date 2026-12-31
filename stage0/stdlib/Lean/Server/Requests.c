// Lean compiler output
// Module: Lean.Server.Requests
// Imports: public import Lean.Server.RequestCancellation public import Lean.Server.FileSource public import Lean.Server.FileWorker.Utils public import Std.Sync.Mutex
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
uint64_t lean_string_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Server_ServerTask_mapCheap___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_parse(lean_object*);
lean_object* l_instDecidableEqString___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_String_hash___boxed(lean_object*);
uint8_t l_Lean_initializing();
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Server_ServerTask_EIO_mapTaskCostly___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_Server_ServerTask_EIO_bindTaskCheap___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Server_ServerTask_EIO_bindTaskCostly___redArg(lean_object*, lean_object*);
uint8_t l_Lean_PersistentHashMap_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadFinallyEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_tryFinally___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Mutex_new___redArg(lean_object*);
lean_object* l_StateRefT_x27_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Mutex_atomically___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_AsyncList_waitFind_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_FileMap_lspPosToUtf8Pos(lean_object*, lean_object*);
lean_object* l_Lean_Server_Snapshots_Snapshot_endPos(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Server_ServerTask_EIO_mapTaskCheap___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runCoreM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
struct lean_results_1 l_Lean_Server_Snapshots_Snapshot_runTermElabM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_ServerTask_EIO_asTask___redArg(lean_object*);
uint8_t l_Lean_Server_RequestCancellationToken_wasCancelledByCancelRequest(lean_object*);
static const lean_string_object l_Lean_Server_instInhabitedRequestError_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Server_instInhabitedRequestError_default___closed__0 = (const lean_object*)&l_Lean_Server_instInhabitedRequestError_default___closed__0_value;
static const lean_ctor_object l_Lean_Server_instInhabitedRequestError_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instInhabitedRequestError_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_instInhabitedRequestError_default___closed__1 = (const lean_object*)&l_Lean_Server_instInhabitedRequestError_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedRequestError_default = (const lean_object*)&l_Lean_Server_instInhabitedRequestError_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instInhabitedRequestError = (const lean_object*)&l_Lean_Server_instInhabitedRequestError_default___closed__1_value;
static const lean_string_object l_Lean_Server_RequestError_fileChanged___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "File changed."};
static const lean_object* l_Lean_Server_RequestError_fileChanged___closed__0 = (const lean_object*)&l_Lean_Server_RequestError_fileChanged___closed__0_value;
static const lean_ctor_object l_Lean_Server_RequestError_fileChanged___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_RequestError_fileChanged___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_RequestError_fileChanged___closed__1 = (const lean_object*)&l_Lean_Server_RequestError_fileChanged___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_RequestError_fileChanged = (const lean_object*)&l_Lean_Server_RequestError_fileChanged___closed__1_value;
static const lean_string_object l_Lean_Server_RequestError_methodNotFound___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "No request handler found for '"};
static const lean_object* l_Lean_Server_RequestError_methodNotFound___closed__0 = (const lean_object*)&l_Lean_Server_RequestError_methodNotFound___closed__0_value;
static const lean_string_object l_Lean_Server_RequestError_methodNotFound___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Server_RequestError_methodNotFound___closed__1 = (const lean_object*)&l_Lean_Server_RequestError_methodNotFound___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_methodNotFound(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_methodNotFound___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_invalidParams(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_internalError(lean_object*);
static const lean_ctor_object l_Lean_Server_RequestError_requestCancelled___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instInhabitedRequestError_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(8, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_RequestError_requestCancelled___closed__0 = (const lean_object*)&l_Lean_Server_RequestError_requestCancelled___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_RequestError_requestCancelled = (const lean_object*)&l_Lean_Server_RequestError_requestCancelled___closed__0_value;
static const lean_string_object l_Lean_Server_RequestError_rpcNeedsReconnect___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Outdated RPC session"};
static const lean_object* l_Lean_Server_RequestError_rpcNeedsReconnect___closed__0 = (const lean_object*)&l_Lean_Server_RequestError_rpcNeedsReconnect___closed__0_value;
static const lean_ctor_object l_Lean_Server_RequestError_rpcNeedsReconnect___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_RequestError_rpcNeedsReconnect___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_RequestError_rpcNeedsReconnect___closed__1 = (const lean_object*)&l_Lean_Server_RequestError_rpcNeedsReconnect___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_RequestError_rpcNeedsReconnect = (const lean_object*)&l_Lean_Server_RequestError_rpcNeedsReconnect___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestError_ofException(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_ofException___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_ofIoError(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_toLspResponseError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_toLspResponseError___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_parseRequestParams___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Cannot parse request params: "};
static const lean_object* l_Lean_Server_parseRequestParams___redArg___closed__0 = (const lean_object*)&l_Lean_Server_parseRequestParams___redArg___closed__0_value;
static const lean_string_object l_Lean_Server_parseRequestParams___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Server_parseRequestParams___redArg___closed__1 = (const lean_object*)&l_Lean_Server_parseRequestParams___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_parseRequestParams___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_parseRequestParams___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_parseRequestParams(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_parseRequestParams___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_success_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_success_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_failure_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_failure_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Server_instInhabitedServerRequestResponse_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_instInhabitedRequestError_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_instInhabitedServerRequestResponse_default___redArg___closed__0 = (const lean_object*)&l_Lean_Server_instInhabitedServerRequestResponse_default___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse___redArg();
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_run___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestTask_pure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestTask_pure(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instMonadLiftIORequestM___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instMonadLiftIORequestM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instMonadLiftIORequestM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instMonadLiftIORequestM___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instMonadLiftIORequestM___closed__0 = (const lean_object*)&l_Lean_Server_instMonadLiftIORequestM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instMonadLiftIORequestM = (const lean_object*)&l_Lean_Server_instMonadLiftIORequestM___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instMonadLiftEIOExceptionRequestM___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instMonadLiftEIOExceptionRequestM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instMonadLiftEIOExceptionRequestM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instMonadLiftEIOExceptionRequestM___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instMonadLiftEIOExceptionRequestM___closed__0 = (const lean_object*)&l_Lean_Server_instMonadLiftEIOExceptionRequestM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instMonadLiftEIOExceptionRequestM = (const lean_object*)&l_Lean_Server_instMonadLiftEIOExceptionRequestM___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instMonadLiftCancellableMRequestM___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instMonadLiftCancellableMRequestM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instMonadLiftCancellableMRequestM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instMonadLiftCancellableMRequestM___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instMonadLiftCancellableMRequestM___closed__0 = (const lean_object*)&l_Lean_Server_instMonadLiftCancellableMRequestM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instMonadLiftCancellableMRequestM = (const lean_object*)&l_Lean_Server_instMonadLiftCancellableMRequestM___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runInIO___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runInIO___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runInIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runInIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_asTask___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_asTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_asTask___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_asTask(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_pureTask___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_pureTask___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_pureTask(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_pureTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCheap___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCheap___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCheap___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCheap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCheap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCheap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCostly___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCostly___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCostly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCostly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCheap___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCheap___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCheap___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCheap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCheap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCheap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCostly___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCostly___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCostly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCostly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCheap___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCheap___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCheap___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCheap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCheap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCheap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCostly___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCostly___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCostly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCostly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCheap___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCheap___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCheap___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCheap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCheap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCheap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCostly___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCostly___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCostly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCostly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_parseRequestParams___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_parseRequestParams___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_parseRequestParams(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_parseRequestParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_checkCancelled(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_checkCancelled___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_RequestM_sendServerRequest___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Cannot parse server request response: "};
static const lean_object* l_Lean_Server_RequestM_sendServerRequest___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Server_RequestM_sendServerRequest___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_sendServerRequest___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_sendServerRequest___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_sendServerRequest___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_sendServerRequest(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_sendServerRequest___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_waitFindSnapAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_waitFindSnapAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_waitFindSnapAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_waitFindSnapAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnap___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindWaitFindSnap___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindWaitFindSnap___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindWaitFindSnap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindWaitFindSnap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00Lean_Server_RequestM_withWaitFindSnapAtPos_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Server_RequestM_withWaitFindSnapAtPos_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "no snapshot found at "};
static const lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__0 = (const lean_object*)&l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__0_value;
static const lean_string_object l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__1 = (const lean_object*)&l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__1_value;
static const lean_string_object l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__2 = (const lean_object*)&l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__2_value;
static const lean_string_object l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__3 = (const lean_object*)&l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnapAtPos(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runCommandElabM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runCommandElabM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runCommandElabM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runCommandElabM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runCoreM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runCoreM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runCoreM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runCoreM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runTermElabM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runTermElabM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runTermElabM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runTermElabM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__0 = (const lean_object*)&l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__0_value;
static const lean_string_object l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "\"id\":"};
static const lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__1 = (const lean_object*)&l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__1_value;
static const lean_string_object l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__2 = (const lean_object*)&l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__2_value;
static const lean_string_object l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "\"jsonrpc\":\"2.0\","};
static const lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__3 = (const lean_object*)&l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__3_value;
static const lean_string_object l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\"result\":"};
static const lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__4 = (const lean_object*)&l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__4_value;
static const lean_string_object l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__5 = (const lean_object*)&l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__1_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__1_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_requestHandlers;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerLspRequestHandler___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerLspRequestHandler___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_registerLspRequestHandler___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_registerLspRequestHandler___redArg___closed__0;
static const lean_closure_object l_Lean_Server_registerLspRequestHandler___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_registerLspRequestHandler___redArg___closed__1 = (const lean_object*)&l_Lean_Server_registerLspRequestHandler___redArg___closed__1_value;
static const lean_string_object l_Lean_Server_registerLspRequestHandler___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Failed to register LSP request handler for '"};
static const lean_object* l_Lean_Server_registerLspRequestHandler___redArg___closed__2 = (const lean_object*)&l_Lean_Server_registerLspRequestHandler___redArg___closed__2_value;
static const lean_string_object l_Lean_Server_registerLspRequestHandler___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "': only possible during initialization"};
static const lean_object* l_Lean_Server_registerLspRequestHandler___redArg___closed__3 = (const lean_object*)&l_Lean_Server_registerLspRequestHandler___redArg___closed__3_value;
static const lean_string_object l_Lean_Server_registerLspRequestHandler___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "': already registered"};
static const lean_object* l_Lean_Server_registerLspRequestHandler___redArg___closed__4 = (const lean_object*)&l_Lean_Server_registerLspRequestHandler___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerLspRequestHandler___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerLspRequestHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_lookupLspRequestHandler(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_lookupLspRequestHandler___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Failed to parse original LSP response for `"};
static const lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "` when chaining: "};
static const lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "Failed to parse original LSP response JSON for `"};
static const lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainLspRequestHandler___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__1(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainLspRequestHandler___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_chainLspRequestHandler___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Failed to chain LSP request handler for '"};
static const lean_object* l_Lean_Server_chainLspRequestHandler___redArg___closed__0 = (const lean_object*)&l_Lean_Server_chainLspRequestHandler___redArg___closed__0_value;
static const lean_string_object l_Lean_Server_chainLspRequestHandler___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "': no initial handler registered"};
static const lean_object* l_Lean_Server_chainLspRequestHandler___redArg___closed__1 = (const lean_object*)&l_Lean_Server_chainLspRequestHandler___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainLspRequestHandler___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainLspRequestHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_complete_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_complete_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_partial_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_partial_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_statefulRequestHandlers;
static const lean_string_object l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "Got invalid state type in stateful LSP request handler for "};
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_getState_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__2;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__3 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__0_value),((lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__3_value)} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__4 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__4_value),((lean_object*)&l_Lean_Server_instMonadLiftEIOExceptionRequestM___closed__0_value)} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__5 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadFinallyEIO___aux__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__6 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__6_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_tryFinally___redArg___lam__1, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__6_value)} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__7 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__7_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__8 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__8_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__0_value),((lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__8_value)} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__9 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__9_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__9_value),((lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__3_value)} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__10 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__10_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__10_value),((lean_object*)&l_Lean_Server_instMonadLiftEIOExceptionRequestM___closed__0_value)} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__11 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__11_value;
static const lean_string_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "Failed to register stateful LSP request handler for '"};
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__12 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__12_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__13 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__13_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__3___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__14 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__14_value;
static lean_once_cell_t l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__15;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerCompleteStatefulLspRequestHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerCompleteStatefulLspRequestHandler___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerPartialStatefulLspRequestHandler___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerPartialStatefulLspRequestHandler___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerPartialStatefulLspRequestHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerPartialStatefulLspRequestHandler___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_isStatefulLspRequestMethod(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_isStatefulLspRequestMethod___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_lookupStatefulLspRequestHandler(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_lookupStatefulLspRequestHandler___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_partialLspRequestHandlerMethods();
LEAN_EXPORT lean_object* l_Lean_Server_partialLspRequestHandlerMethods___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 99, .m_capacity = 99, .m_length = 98, .m_data = "Failed to convert response of previous request handler when chaining stateful LSP request handlers"};
static const lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__1;
static const lean_string_object l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 96, .m_data = "Failed to parse response of previous request handler when chaining stateful LSP request handlers"};
static const lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_chainStatefulLspRequestHandler___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "Failed to chain stateful LSP request handler for '"};
static const lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___closed__0 = (const lean_object*)&l_Lean_Server_chainStatefulLspRequestHandler___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainStatefulLspRequestHandler___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainStatefulLspRequestHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_chainStatefulLspRequestHandler___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_handleOnDidChange___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_handleOnDidChange___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_handleOnDidChange(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_handleOnDidChange___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_handleLspRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "request '"};
static const lean_object* l_Lean_Server_handleLspRequest___closed__0 = (const lean_object*)&l_Lean_Server_handleLspRequest___closed__0_value;
static const lean_string_object l_Lean_Server_handleLspRequest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "' routed through watchdog but unknown in worker; are both using the same plugins\?"};
static const lean_object* l_Lean_Server_handleLspRequest___closed__1 = (const lean_object*)&l_Lean_Server_handleLspRequest___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_handleLspRequest(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_handleLspRequest___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_routeLspRequest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_routeLspRequest___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_methodNotFound(lean_object* v_method_14_){
_start:
{
uint8_t v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_15_ = 2;
v___x_16_ = ((lean_object*)(l_Lean_Server_RequestError_methodNotFound___closed__0));
v___x_17_ = lean_string_append(v___x_16_, v_method_14_);
v___x_18_ = ((lean_object*)(l_Lean_Server_RequestError_methodNotFound___closed__1));
v___x_19_ = lean_string_append(v___x_17_, v___x_18_);
v___x_20_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_20_, 0, v___x_19_);
lean_ctor_set_uint8(v___x_20_, sizeof(void*)*1, v___x_15_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_methodNotFound___boxed(lean_object* v_method_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_Server_RequestError_methodNotFound(v_method_21_);
lean_dec_ref(v_method_21_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_invalidParams(lean_object* v_message_23_){
_start:
{
uint8_t v___x_24_; lean_object* v___x_25_; 
v___x_24_ = 3;
v___x_25_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_25_, 0, v_message_23_);
lean_ctor_set_uint8(v___x_25_, sizeof(void*)*1, v___x_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_internalError(lean_object* v_message_26_){
_start:
{
uint8_t v___x_27_; lean_object* v___x_28_; 
v___x_27_ = 4;
v___x_28_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_28_, 0, v_message_26_);
lean_ctor_set_uint8(v___x_28_, sizeof(void*)*1, v___x_27_);
return v___x_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestError_ofException(lean_object* v_e_38_){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; uint8_t v_tag_43_; 
v___x_40_ = l_Lean_Exception_toMessageData(v_e_38_);
v___x_41_ = l_Lean_MessageData_toString(v___x_40_);
v___x_42_ = l_Lean_Server_RequestError_internalError(v___x_41_);
v_tag_43_ = 0;
struct lean_results_1 _res = {v___x_42_, v_tag_43_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_ofException___boxed(lean_object* v_e_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestError_ofException(v_e_44_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec_ref(v_e_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_ofIoError(lean_object* v_e_47_){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = lean_io_error_to_string(v_e_47_);
v___x_49_ = l_Lean_Server_RequestError_internalError(v___x_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_toLspResponseError(lean_object* v_id_50_, lean_object* v_e_51_){
_start:
{
uint8_t v_code_52_; lean_object* v_message_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v_code_52_ = lean_ctor_get_uint8(v_e_51_, sizeof(void*)*1);
v_message_53_ = lean_ctor_get(v_e_51_, 0);
v___x_54_ = lean_box(0);
lean_inc_ref(v_message_53_);
v___x_55_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_55_, 0, v_id_50_);
lean_ctor_set(v___x_55_, 1, v_message_53_);
lean_ctor_set(v___x_55_, 2, v___x_54_);
lean_ctor_set_uint8(v___x_55_, sizeof(void*)*3, v_code_52_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestError_toLspResponseError___boxed(lean_object* v_id_56_, lean_object* v_e_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Lean_Server_RequestError_toLspResponseError(v_id_56_, v_e_57_);
lean_dec_ref(v_e_57_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_parseRequestParams___redArg(lean_object* v_inst_61_, lean_object* v_params_62_){
_start:
{
lean_object* v___x_63_; 
lean_inc(v_params_62_);
v___x_63_ = lean_apply_1(v_inst_61_, v_params_62_);
if (lean_ptr_tag(v___x_63_) == 0)
{
lean_object* v_a_64_; uint8_t v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; uint8_t v_tag_73_; 
v_a_64_ = lean_ctor_get(v___x_63_, 0);
lean_inc(v_a_64_);
lean_dec_ref_known(v___x_63_, 1);
v___x_65_ = 3;
v___x_66_ = ((lean_object*)(l_Lean_Server_parseRequestParams___redArg___closed__0));
v___x_67_ = l_Lean_Json_compress(v_params_62_);
v___x_68_ = lean_string_append(v___x_66_, v___x_67_);
lean_dec_ref(v___x_67_);
v___x_69_ = ((lean_object*)(l_Lean_Server_parseRequestParams___redArg___closed__1));
v___x_70_ = lean_string_append(v___x_68_, v___x_69_);
v___x_71_ = lean_string_append(v___x_70_, v_a_64_);
lean_dec(v_a_64_);
v___x_72_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_72_, 0, v___x_71_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1, v___x_65_);
v_tag_73_ = 0;
struct lean_results_1 _res = {v___x_72_, v_tag_73_};
return _res;
}
else
{
lean_object* v_a_74_; uint8_t v_tag_75_; 
lean_dec(v_params_62_);
v_a_74_ = lean_ctor_get(v___x_63_, 0);
lean_inc(v_a_74_);
lean_dec_ref_known(v___x_63_, 1);
v_tag_75_ = 1;
struct lean_results_1 _res = {v_a_74_, v_tag_75_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_parseRequestParams___redArg___boxed(lean_object* v_inst_76_, lean_object* v_params_77_){
_start:
{
lean_object* v_res_78_; 
{
struct lean_results_1 _res = l_Lean_Server_parseRequestParams___redArg(v_inst_76_, v_params_77_);
v_res_78_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_78_, 0, _res.v0);
}
return v_res_78_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_parseRequestParams(lean_object* v_paramType_79_, lean_object* v_inst_80_, lean_object* v_params_81_){
_start:
{
return l_Lean_Server_parseRequestParams___redArg(v_inst_80_, v_params_81_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_parseRequestParams___boxed(lean_object* v_paramType_84_, lean_object* v_inst_85_, lean_object* v_params_86_){
_start:
{
lean_object* v_res_87_; 
{
struct lean_results_1 _res = l_Lean_Server_parseRequestParams(v_paramType_84_, v_inst_85_, v_params_86_);
v_res_87_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_87_, 0, _res.v0);
}
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorIdx___impl___redArg(lean_object* v_x_88_){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = lean_obj_tag_nat(v_x_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorIdx___impl___redArg___boxed(lean_object* v_x_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Lean_Server_ServerRequestResponse_ctorIdx___impl___redArg(v_x_90_);
lean_dec_ref(v_x_90_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorIdx___impl(lean_object* v_00_u03b1_92_, lean_object* v_x_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = lean_obj_tag_nat(v_x_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorIdx___impl___boxed(lean_object* v_00_u03b1_95_, lean_object* v_x_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l_Lean_Server_ServerRequestResponse_ctorIdx___impl(v_00_u03b1_95_, v_x_96_);
lean_dec_ref(v_x_96_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorElim___redArg(lean_object* v_t_98_, lean_object* v_k_99_){
_start:
{
if (lean_ptr_tag(v_t_98_) == 0)
{
lean_object* v_response_100_; lean_object* v___x_101_; 
v_response_100_ = lean_ctor_get(v_t_98_, 0);
lean_inc(v_response_100_);
lean_dec_ref_known(v_t_98_, 1);
v___x_101_ = lean_apply_1(v_k_99_, v_response_100_);
return v___x_101_;
}
else
{
uint8_t v_code_102_; lean_object* v_message_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v_code_102_ = lean_ctor_get_uint8(v_t_98_, sizeof(void*)*1);
v_message_103_ = lean_ctor_get(v_t_98_, 0);
lean_inc_ref(v_message_103_);
lean_dec_ref_known(v_t_98_, 1);
v___x_104_ = lean_box(v_code_102_);
v___x_105_ = lean_apply_2(v_k_99_, v___x_104_, v_message_103_);
return v___x_105_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorElim(lean_object* v_00_u03b1_106_, lean_object* v_motive_107_, lean_object* v_ctorIdx_108_, lean_object* v_t_109_, lean_object* v_h_110_, lean_object* v_k_111_){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = l_Lean_Server_ServerRequestResponse_ctorElim___redArg(v_t_109_, v_k_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_ctorElim___boxed(lean_object* v_00_u03b1_113_, lean_object* v_motive_114_, lean_object* v_ctorIdx_115_, lean_object* v_t_116_, lean_object* v_h_117_, lean_object* v_k_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l_Lean_Server_ServerRequestResponse_ctorElim(v_00_u03b1_113_, v_motive_114_, v_ctorIdx_115_, v_t_116_, v_h_117_, v_k_118_);
lean_dec(v_ctorIdx_115_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_success_elim___redArg(lean_object* v_t_120_, lean_object* v_success_121_){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = l_Lean_Server_ServerRequestResponse_ctorElim___redArg(v_t_120_, v_success_121_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_success_elim(lean_object* v_00_u03b1_123_, lean_object* v_motive_124_, lean_object* v_t_125_, lean_object* v_h_126_, lean_object* v_success_127_){
_start:
{
lean_object* v___x_128_; 
v___x_128_ = l_Lean_Server_ServerRequestResponse_ctorElim___redArg(v_t_125_, v_success_127_);
return v___x_128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_failure_elim___redArg(lean_object* v_t_129_, lean_object* v_failure_130_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = l_Lean_Server_ServerRequestResponse_ctorElim___redArg(v_t_129_, v_failure_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_ServerRequestResponse_failure_elim(lean_object* v_00_u03b1_132_, lean_object* v_motive_133_, lean_object* v_t_134_, lean_object* v_h_135_, lean_object* v_failure_136_){
_start:
{
lean_object* v___x_137_; 
v___x_137_ = l_Lean_Server_ServerRequestResponse_ctorElim___redArg(v_t_134_, v_failure_136_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse_default___redArg(){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = ((lean_object*)(l_Lean_Server_instInhabitedServerRequestResponse_default___redArg___closed__0));
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse_default___redArg___boxed(lean_object* v___dummy_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lean_Server_instInhabitedServerRequestResponse_default___redArg();
return v_res_144_;
}
}
static lean_object* _init_l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0(void){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = l_Lean_Server_instInhabitedServerRequestResponse_default___redArg();
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse_default(lean_object* v_00_u03b1_146_){
_start:
{
lean_object* v___x_147_; 
v___x_147_ = lean_obj_once(&l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0, &l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0_once, _init_l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse___redArg(){
_start:
{
lean_object* v___x_149_; 
v___x_149_ = lean_obj_once(&l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0, &l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0_once, _init_l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse___redArg___boxed(lean_object* v___dummy_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l_Lean_Server_instInhabitedServerRequestResponse___redArg();
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedServerRequestResponse(lean_object* v_a_152_){
_start:
{
lean_object* v___x_153_; 
v___x_153_ = lean_obj_once(&l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0, &l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0_once, _init_l_Lean_Server_instInhabitedServerRequestResponse_default___closed__0);
return v___x_153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_run___redArg(lean_object* v_act_154_, lean_object* v_rc_155_){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = lean_apply_2(v_act_154_, v_rc_155_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_157_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_157_);
lean_dec_ref(v___x_157_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_run___redArg___boxed(lean_object* v_act_158_, lean_object* v_rc_159_, lean_object* v_a_160_){
_start:
{
lean_object* v_res_161_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_run___redArg(v_act_158_, v_rc_159_);
v_res_161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_161_, 0, _res.v0);
}
return v_res_161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_run(lean_object* v_00_u03b1_162_, lean_object* v_act_163_, lean_object* v_rc_164_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = lean_apply_2(v_act_163_, v_rc_164_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_166_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_166_);
lean_dec_ref(v___x_166_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_run___boxed(lean_object* v_00_u03b1_167_, lean_object* v_act_168_, lean_object* v_rc_169_, lean_object* v_a_170_){
_start:
{
lean_object* v_res_171_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_run(v_00_u03b1_167_, v_act_168_, v_rc_169_);
v_res_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_171_, 0, _res.v0);
}
return v_res_171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestTask_pure___redArg(lean_object* v_a_172_){
_start:
{
lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_173_, 0, v_a_172_);
v___x_174_ = lean_task_pure(v___x_173_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestTask_pure(lean_object* v_00_u03b1_175_, lean_object* v_a_176_){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_177_, 0, v_a_176_);
v___x_178_ = lean_task_pure(v___x_177_);
return v___x_178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instMonadLiftIORequestM___lam__0(lean_object* v_00_u03b1_179_, lean_object* v_x_180_, lean_object* v___y_181_){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = lean_apply_1(v_x_180_, lean_box(0));
if (lean_ptr_tag(v___x_183_) == 0)
{
lean_object* v_a_184_; uint8_t v_tag_185_; 
v_a_184_ = lean_ctor_get(v___x_183_, 0);
lean_inc(v_a_184_);
lean_dec_ref_known(v___x_183_, 1);
v_tag_185_ = 0;
struct lean_results_1 _res = {v_a_184_, v_tag_185_};
return _res;
}
else
{
lean_object* v_a_186_; lean_object* v___x_187_; uint8_t v_tag_188_; 
v_a_186_ = lean_ctor_get(v___x_183_, 0);
lean_inc(v_a_186_);
lean_dec_ref_known(v___x_183_, 1);
v___x_187_ = l_Lean_Server_RequestError_ofIoError(v_a_186_);
v_tag_188_ = 1;
struct lean_results_1 _res = {v___x_187_, v_tag_188_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instMonadLiftIORequestM___lam__0___boxed(lean_object* v_00_u03b1_189_, lean_object* v_x_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l_Lean_Server_instMonadLiftIORequestM___lam__0(v_00_u03b1_189_, v_x_190_, v___y_191_);
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
lean_dec_ref(v___y_191_);
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instMonadLiftEIOExceptionRequestM___lam__0(lean_object* v_00_u03b1_196_, lean_object* v_x_197_, lean_object* v___y_198_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = lean_apply_1(v_x_197_, lean_box(0));
if (lean_ptr_tag(v___x_200_) == 0)
{
lean_object* v_a_201_; uint8_t v_tag_202_; 
v_a_201_ = lean_ctor_get(v___x_200_, 0);
lean_inc(v_a_201_);
lean_dec_ref_known(v___x_200_, 1);
v_tag_202_ = 0;
struct lean_results_1 _res = {v_a_201_, v_tag_202_};
return _res;
}
else
{
lean_object* v_a_203_; lean_object* v___y_204_; uint8_t v___y_205_; uint8_t v_tag_206_; 
v_a_203_ = lean_ctor_get(v___x_200_, 0);
lean_inc(v_a_203_);
lean_dec_ref_known(v___x_200_, 1);
{
struct lean_results_1 _res = l_Lean_Server_RequestError_ofException(v_a_203_);
v___y_204_ = _res.v0;
v___y_205_ = _res.v1;
}
lean_dec(v_a_203_);
v_tag_206_ = 1;
struct lean_results_1 _res = {v___y_204_, v_tag_206_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instMonadLiftEIOExceptionRequestM___lam__0___boxed(lean_object* v_00_u03b1_207_, lean_object* v_x_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
lean_object* v_res_211_; 
{
struct lean_results_1 _res = l_Lean_Server_instMonadLiftEIOExceptionRequestM___lam__0(v_00_u03b1_207_, v_x_208_, v___y_209_);
v_res_211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_211_, 0, _res.v0);
}
lean_dec_ref(v___y_209_);
return v_res_211_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instMonadLiftCancellableMRequestM___lam__0(lean_object* v_00_u03b1_214_, lean_object* v_x_215_, lean_object* v___y_216_){
_start:
{
lean_object* v_cancelTk_218_; lean_object* v___x_219_; 
v_cancelTk_218_ = lean_ctor_get(v___y_216_, 4);
lean_inc_ref(v_cancelTk_218_);
v___x_219_ = lean_apply_2(v_x_215_, v_cancelTk_218_, lean_box(0));
if (lean_ptr_tag(v___x_219_) == 0)
{
lean_object* v_a_220_; 
v_a_220_ = lean_ctor_get(v___x_219_, 0);
lean_inc(v_a_220_);
lean_dec_ref_known(v___x_219_, 1);
if (lean_obj_tag(v_a_220_) == 0)
{
lean_object* v___x_221_; uint8_t v_tag_222_; 
lean_dec_ref_known(v_a_220_, 1);
v___x_221_ = ((lean_object*)(l_Lean_Server_RequestError_requestCancelled));
v_tag_222_ = 1;
struct lean_results_1 _res = {v___x_221_, v_tag_222_};
return _res;
}
else
{
lean_object* v_a_223_; uint8_t v_tag_224_; 
v_a_223_ = lean_ctor_get(v_a_220_, 0);
lean_inc(v_a_223_);
lean_dec_ref_known(v_a_220_, 1);
v_tag_224_ = 0;
struct lean_results_1 _res = {v_a_223_, v_tag_224_};
return _res;
}
}
else
{
lean_object* v_a_225_; lean_object* v___x_226_; uint8_t v_tag_227_; 
v_a_225_ = lean_ctor_get(v___x_219_, 0);
lean_inc(v_a_225_);
lean_dec_ref_known(v___x_219_, 1);
v___x_226_ = l_Lean_Server_RequestError_ofIoError(v_a_225_);
v_tag_227_ = 1;
struct lean_results_1 _res = {v___x_226_, v_tag_227_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instMonadLiftCancellableMRequestM___lam__0___boxed(lean_object* v_00_u03b1_228_, lean_object* v_x_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l_Lean_Server_instMonadLiftCancellableMRequestM___lam__0(v_00_u03b1_228_, v_x_229_, v___y_230_);
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
lean_dec_ref(v___y_230_);
return v_res_232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runInIO___redArg(lean_object* v_x_235_, lean_object* v_ctx_236_){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = lean_apply_2(v_x_235_, v_ctx_236_, lean_box(0));
if (lean_ptr_tag(v___x_238_) == 0)
{
lean_object* v_a_239_; uint8_t v_tag_240_; 
v_a_239_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_a_239_);
lean_dec_ref_known(v___x_238_, 1);
v_tag_240_ = 0;
struct lean_results_1 _res = {v_a_239_, v_tag_240_};
return _res;
}
else
{
lean_object* v_a_241_; lean_object* v_message_242_; lean_object* v___x_243_; uint8_t v_tag_244_; 
v_a_241_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_a_241_);
lean_dec_ref_known(v___x_238_, 1);
v_message_242_ = lean_ctor_get(v_a_241_, 0);
lean_inc_ref(v_message_242_);
lean_dec(v_a_241_);
v___x_243_ = lean_mk_io_user_error(v_message_242_);
v_tag_244_ = 1;
struct lean_results_1 _res = {v___x_243_, v_tag_244_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runInIO___redArg___boxed(lean_object* v_x_245_, lean_object* v_ctx_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_res_248_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_runInIO___redArg(v_x_245_, v_ctx_246_);
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
return v_res_248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runInIO(lean_object* v_00_u03b1_249_, lean_object* v_x_250_, lean_object* v_ctx_251_){
_start:
{
return l_Lean_Server_RequestM_runInIO___redArg(v_x_250_, v_ctx_251_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runInIO___boxed(lean_object* v_00_u03b1_255_, lean_object* v_x_256_, lean_object* v_ctx_257_, lean_object* v_a_258_){
_start:
{
lean_object* v_res_259_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_runInIO(v_00_u03b1_255_, v_x_256_, v_ctx_257_);
v_res_259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_259_, 0, _res.v0);
}
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___redArg___lam__0(lean_object* v_toPure_260_, lean_object* v_rc_261_){
_start:
{
lean_object* v_doc_262_; lean_object* v___x_263_; 
v_doc_262_ = lean_ctor_get(v_rc_261_, 1);
lean_inc_ref(v_doc_262_);
lean_dec_ref(v_rc_261_);
v___x_263_ = lean_apply_2(v_toPure_260_, lean_box(0), v_doc_262_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___redArg(lean_object* v_inst_264_, lean_object* v_inst_265_){
_start:
{
lean_object* v_toApplicative_266_; lean_object* v_toBind_267_; lean_object* v_toPure_268_; lean_object* v___f_269_; lean_object* v___x_270_; 
v_toApplicative_266_ = lean_ctor_get(v_inst_264_, 0);
lean_inc_ref(v_toApplicative_266_);
v_toBind_267_ = lean_ctor_get(v_inst_264_, 1);
lean_inc(v_toBind_267_);
lean_dec_ref(v_inst_264_);
v_toPure_268_ = lean_ctor_get(v_toApplicative_266_, 1);
lean_inc(v_toPure_268_);
lean_dec_ref(v_toApplicative_266_);
v___f_269_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_readDoc___redArg___lam__0), 2, 1);
lean_closure_set(v___f_269_, 0, v_toPure_268_);
v___x_270_ = lean_apply_4(v_toBind_267_, lean_box(0), lean_box(0), v_inst_265_, v___f_269_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc(lean_object* v_m_271_, lean_object* v_inst_272_, lean_object* v_inst_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = l_Lean_Server_RequestM_readDoc___redArg(v_inst_272_, v_inst_273_);
return v___x_274_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_asTask___redArg___lam__0(lean_object* v_t_275_, lean_object* v_a_276_){
_start:
{
lean_object* v___x_278_; 
lean_inc_ref(v_a_276_);
v___x_278_ = lean_apply_2(v_t_275_, v_a_276_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_278_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_278_);
lean_dec_ref(v___x_278_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_asTask___redArg___lam__0___boxed(lean_object* v_t_279_, lean_object* v_a_280_, lean_object* v___y_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_asTask___redArg___lam__0(v_t_279_, v_a_280_);
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
lean_dec_ref(v_a_280_);
return v_res_282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_asTask___redArg(lean_object* v_t_283_, lean_object* v_a_284_){
_start:
{
lean_object* v___f_286_; lean_object* v___x_287_; uint8_t v_tag_288_; 
lean_inc_ref(v_a_284_);
v___f_286_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_asTask___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_286_, 0, v_t_283_);
lean_closure_set(v___f_286_, 1, v_a_284_);
v___x_287_ = l_Lean_Server_ServerTask_EIO_asTask___redArg(v___f_286_);
v_tag_288_ = 0;
struct lean_results_1 _res = {v___x_287_, v_tag_288_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_asTask___redArg___boxed(lean_object* v_t_289_, lean_object* v_a_290_, lean_object* v_a_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_asTask___redArg(v_t_289_, v_a_290_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
lean_dec_ref(v_a_290_);
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_asTask(lean_object* v_00_u03b1_293_, lean_object* v_t_294_, lean_object* v_a_295_){
_start:
{
return l_Lean_Server_RequestM_asTask___redArg(v_t_294_, v_a_295_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_asTask___boxed(lean_object* v_00_u03b1_299_, lean_object* v_t_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_asTask(v_00_u03b1_299_, v_t_300_, v_a_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec_ref(v_a_301_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_pureTask___redArg(lean_object* v_t_304_, lean_object* v_a_305_){
_start:
{
lean_object* v___x_307_; 
lean_inc_ref(v_a_305_);
v___x_307_ = lean_apply_2(v_t_304_, v_a_305_, lean_box(0));
if (lean_ptr_tag(v___x_307_) == 0)
{
lean_object* v_a_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_317_; 
v_a_308_ = lean_ctor_get(v___x_307_, 0);
v_isSharedCheck_317_ = !lean_is_exclusive(v___x_307_);
if (v_isSharedCheck_317_ == 0)
{
v___x_310_ = v___x_307_;
v_isShared_311_ = v_isSharedCheck_317_;
goto v_resetjp_309_;
}
else
{
lean_inc(v_a_308_);
lean_dec(v___x_307_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_317_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v___x_313_; 
if (v_isShared_311_ == 0)
{
lean_ctor_set_tag(v___x_310_, 1);
v___x_313_ = v___x_310_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v_a_308_);
v___x_313_ = v_reuseFailAlloc_316_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
lean_object* v___x_314_; uint8_t v_tag_315_; 
v___x_314_ = lean_task_pure(v___x_313_);
v_tag_315_ = 0;
struct lean_results_1 _res = {v___x_314_, v_tag_315_};
return _res;
}
}
}
else
{
lean_object* v_a_318_; uint8_t v_tag_319_; 
v_a_318_ = lean_ctor_get(v___x_307_, 0);
lean_inc(v_a_318_);
lean_dec_ref_known(v___x_307_, 1);
v_tag_319_ = 1;
struct lean_results_1 _res = {v_a_318_, v_tag_319_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_pureTask___redArg___boxed(lean_object* v_t_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v_res_323_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_pureTask___redArg(v_t_320_, v_a_321_);
v_res_323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_323_, 0, _res.v0);
}
lean_dec_ref(v_a_321_);
return v_res_323_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_pureTask(lean_object* v_00_u03b1_324_, lean_object* v_t_325_, lean_object* v_a_326_){
_start:
{
return l_Lean_Server_RequestM_pureTask___redArg(v_t_325_, v_a_326_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_pureTask___boxed(lean_object* v_00_u03b1_330_, lean_object* v_t_331_, lean_object* v_a_332_, lean_object* v_a_333_){
_start:
{
lean_object* v_res_334_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_pureTask(v_00_u03b1_330_, v_t_331_, v_a_332_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
lean_dec_ref(v_a_332_);
return v_res_334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCheap___redArg___lam__0(lean_object* v_f_335_, lean_object* v_a_336_, lean_object* v_x_337_){
_start:
{
lean_object* v___x_339_; 
lean_inc_ref(v_a_336_);
v___x_339_ = lean_apply_3(v_f_335_, v_x_337_, v_a_336_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_339_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_339_);
lean_dec_ref(v___x_339_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCheap___redArg___lam__0___boxed(lean_object* v_f_340_, lean_object* v_a_341_, lean_object* v_x_342_, lean_object* v___y_343_){
_start:
{
lean_object* v_res_344_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapTaskCheap___redArg___lam__0(v_f_340_, v_a_341_, v_x_342_);
v_res_344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_344_, 0, _res.v0);
}
lean_dec_ref(v_a_341_);
return v_res_344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCheap___redArg(lean_object* v_t_345_, lean_object* v_f_346_, lean_object* v_a_347_){
_start:
{
lean_object* v___f_349_; lean_object* v___x_350_; uint8_t v_tag_351_; 
lean_inc_ref(v_a_347_);
v___f_349_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_mapTaskCheap___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_349_, 0, v_f_346_);
lean_closure_set(v___f_349_, 1, v_a_347_);
v___x_350_ = l_Lean_Server_ServerTask_EIO_mapTaskCheap___redArg(v___f_349_, v_t_345_);
v_tag_351_ = 0;
struct lean_results_1 _res = {v___x_350_, v_tag_351_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCheap___redArg___boxed(lean_object* v_t_352_, lean_object* v_f_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v_res_356_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapTaskCheap___redArg(v_t_352_, v_f_353_, v_a_354_);
v_res_356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_356_, 0, _res.v0);
}
lean_dec_ref(v_a_354_);
return v_res_356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCheap(lean_object* v_00_u03b1_357_, lean_object* v_00_u03b2_358_, lean_object* v_t_359_, lean_object* v_f_360_, lean_object* v_a_361_){
_start:
{
return l_Lean_Server_RequestM_mapTaskCheap___redArg(v_t_359_, v_f_360_, v_a_361_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCheap___boxed(lean_object* v_00_u03b1_365_, lean_object* v_00_u03b2_366_, lean_object* v_t_367_, lean_object* v_f_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapTaskCheap(v_00_u03b1_365_, v_00_u03b2_366_, v_t_367_, v_f_368_, v_a_369_);
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
lean_dec_ref(v_a_369_);
return v_res_371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCostly___redArg(lean_object* v_t_372_, lean_object* v_f_373_, lean_object* v_a_374_){
_start:
{
lean_object* v___f_376_; lean_object* v___x_377_; uint8_t v_tag_378_; 
lean_inc_ref(v_a_374_);
v___f_376_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_mapTaskCheap___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_376_, 0, v_f_373_);
lean_closure_set(v___f_376_, 1, v_a_374_);
v___x_377_ = l_Lean_Server_ServerTask_EIO_mapTaskCostly___redArg(v___f_376_, v_t_372_);
v_tag_378_ = 0;
struct lean_results_1 _res = {v___x_377_, v_tag_378_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCostly___redArg___boxed(lean_object* v_t_379_, lean_object* v_f_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapTaskCostly___redArg(v_t_379_, v_f_380_, v_a_381_);
v_res_383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_383_, 0, _res.v0);
}
lean_dec_ref(v_a_381_);
return v_res_383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapTaskCostly(lean_object* v_00_u03b1_384_, lean_object* v_00_u03b2_385_, lean_object* v_t_386_, lean_object* v_f_387_, lean_object* v_a_388_){
_start:
{
return l_Lean_Server_RequestM_mapTaskCostly___redArg(v_t_386_, v_f_387_, v_a_388_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapTaskCostly___boxed(lean_object* v_00_u03b1_392_, lean_object* v_00_u03b2_393_, lean_object* v_t_394_, lean_object* v_f_395_, lean_object* v_a_396_, lean_object* v_a_397_){
_start:
{
lean_object* v_res_398_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapTaskCostly(v_00_u03b1_392_, v_00_u03b2_393_, v_t_394_, v_f_395_, v_a_396_);
v_res_398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_398_, 0, _res.v0);
}
lean_dec_ref(v_a_396_);
return v_res_398_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCheap___redArg___lam__0(lean_object* v_f_399_, lean_object* v_a_400_, lean_object* v_x_401_){
_start:
{
lean_object* v___x_403_; 
lean_inc_ref(v_a_400_);
v___x_403_ = lean_apply_3(v_f_399_, v_x_401_, v_a_400_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_403_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_403_);
lean_dec_ref(v___x_403_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCheap___redArg___lam__0___boxed(lean_object* v_f_404_, lean_object* v_a_405_, lean_object* v_x_406_, lean_object* v___y_407_){
_start:
{
lean_object* v_res_408_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindTaskCheap___redArg___lam__0(v_f_404_, v_a_405_, v_x_406_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec_ref(v_a_405_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCheap___redArg(lean_object* v_t_409_, lean_object* v_f_410_, lean_object* v_a_411_){
_start:
{
lean_object* v___f_413_; lean_object* v___x_414_; uint8_t v_tag_415_; 
lean_inc_ref(v_a_411_);
v___f_413_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_bindTaskCheap___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_413_, 0, v_f_410_);
lean_closure_set(v___f_413_, 1, v_a_411_);
v___x_414_ = l_Lean_Server_ServerTask_EIO_bindTaskCheap___redArg(v_t_409_, v___f_413_);
v_tag_415_ = 0;
struct lean_results_1 _res = {v___x_414_, v_tag_415_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCheap___redArg___boxed(lean_object* v_t_416_, lean_object* v_f_417_, lean_object* v_a_418_, lean_object* v_a_419_){
_start:
{
lean_object* v_res_420_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindTaskCheap___redArg(v_t_416_, v_f_417_, v_a_418_);
v_res_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_420_, 0, _res.v0);
}
lean_dec_ref(v_a_418_);
return v_res_420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCheap(lean_object* v_00_u03b1_421_, lean_object* v_00_u03b2_422_, lean_object* v_t_423_, lean_object* v_f_424_, lean_object* v_a_425_){
_start:
{
return l_Lean_Server_RequestM_bindTaskCheap___redArg(v_t_423_, v_f_424_, v_a_425_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCheap___boxed(lean_object* v_00_u03b1_429_, lean_object* v_00_u03b2_430_, lean_object* v_t_431_, lean_object* v_f_432_, lean_object* v_a_433_, lean_object* v_a_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindTaskCheap(v_00_u03b1_429_, v_00_u03b2_430_, v_t_431_, v_f_432_, v_a_433_);
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
lean_dec_ref(v_a_433_);
return v_res_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCostly___redArg(lean_object* v_t_436_, lean_object* v_f_437_, lean_object* v_a_438_){
_start:
{
lean_object* v___f_440_; lean_object* v___x_441_; uint8_t v_tag_442_; 
lean_inc_ref(v_a_438_);
v___f_440_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_bindTaskCheap___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_440_, 0, v_f_437_);
lean_closure_set(v___f_440_, 1, v_a_438_);
v___x_441_ = l_Lean_Server_ServerTask_EIO_bindTaskCostly___redArg(v_t_436_, v___f_440_);
v_tag_442_ = 0;
struct lean_results_1 _res = {v___x_441_, v_tag_442_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCostly___redArg___boxed(lean_object* v_t_443_, lean_object* v_f_444_, lean_object* v_a_445_, lean_object* v_a_446_){
_start:
{
lean_object* v_res_447_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindTaskCostly___redArg(v_t_443_, v_f_444_, v_a_445_);
v_res_447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_447_, 0, _res.v0);
}
lean_dec_ref(v_a_445_);
return v_res_447_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindTaskCostly(lean_object* v_00_u03b1_448_, lean_object* v_00_u03b2_449_, lean_object* v_t_450_, lean_object* v_f_451_, lean_object* v_a_452_){
_start:
{
return l_Lean_Server_RequestM_bindTaskCostly___redArg(v_t_450_, v_f_451_, v_a_452_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindTaskCostly___boxed(lean_object* v_00_u03b1_456_, lean_object* v_00_u03b2_457_, lean_object* v_t_458_, lean_object* v_f_459_, lean_object* v_a_460_, lean_object* v_a_461_){
_start:
{
lean_object* v_res_462_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindTaskCostly(v_00_u03b1_456_, v_00_u03b2_457_, v_t_458_, v_f_459_, v_a_460_);
v_res_462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_462_, 0, _res.v0);
}
lean_dec_ref(v_a_460_);
return v_res_462_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCheap___redArg___lam__0(lean_object* v_f_463_, lean_object* v_x_464_, lean_object* v___y_465_){
_start:
{
if (lean_ptr_tag(v_x_464_) == 0)
{
lean_object* v_a_467_; uint8_t v_tag_468_; 
lean_dec_ref(v_f_463_);
v_a_467_ = lean_ctor_get(v_x_464_, 0);
lean_inc(v_a_467_);
lean_dec_ref_known(v_x_464_, 1);
v_tag_468_ = 1;
struct lean_results_1 _res = {v_a_467_, v_tag_468_};
return _res;
}
else
{
lean_object* v_a_469_; lean_object* v___x_470_; 
v_a_469_ = lean_ctor_get(v_x_464_, 0);
lean_inc(v_a_469_);
lean_dec_ref_known(v_x_464_, 1);
lean_inc_ref(v___y_465_);
v___x_470_ = lean_apply_3(v_f_463_, v_a_469_, v___y_465_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_470_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_470_);
lean_dec_ref(v___x_470_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCheap___redArg___lam__0___boxed(lean_object* v_f_471_, lean_object* v_x_472_, lean_object* v___y_473_, lean_object* v___y_474_){
_start:
{
lean_object* v_res_475_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapRequestTaskCheap___redArg___lam__0(v_f_471_, v_x_472_, v___y_473_);
v_res_475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_475_, 0, _res.v0);
}
lean_dec_ref(v___y_473_);
return v_res_475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCheap___redArg(lean_object* v_t_476_, lean_object* v_f_477_, lean_object* v_a_478_){
_start:
{
lean_object* v___f_480_; 
v___f_480_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_mapRequestTaskCheap___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_480_, 0, v_f_477_);
return l_Lean_Server_RequestM_mapTaskCheap___redArg(v_t_476_, v___f_480_, v_a_478_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCheap___redArg___boxed(lean_object* v_t_483_, lean_object* v_f_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v_res_487_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapRequestTaskCheap___redArg(v_t_483_, v_f_484_, v_a_485_);
v_res_487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_487_, 0, _res.v0);
}
lean_dec_ref(v_a_485_);
return v_res_487_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCheap(lean_object* v_00_u03b1_488_, lean_object* v_00_u03b2_489_, lean_object* v_t_490_, lean_object* v_f_491_, lean_object* v_a_492_){
_start:
{
return l_Lean_Server_RequestM_mapRequestTaskCheap___redArg(v_t_490_, v_f_491_, v_a_492_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCheap___boxed(lean_object* v_00_u03b1_496_, lean_object* v_00_u03b2_497_, lean_object* v_t_498_, lean_object* v_f_499_, lean_object* v_a_500_, lean_object* v_a_501_){
_start:
{
lean_object* v_res_502_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapRequestTaskCheap(v_00_u03b1_496_, v_00_u03b2_497_, v_t_498_, v_f_499_, v_a_500_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec_ref(v_a_500_);
return v_res_502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCostly___redArg(lean_object* v_t_503_, lean_object* v_f_504_, lean_object* v_a_505_){
_start:
{
lean_object* v___f_507_; 
v___f_507_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_mapRequestTaskCheap___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_507_, 0, v_f_504_);
return l_Lean_Server_RequestM_mapTaskCostly___redArg(v_t_503_, v___f_507_, v_a_505_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCostly___redArg___boxed(lean_object* v_t_510_, lean_object* v_f_511_, lean_object* v_a_512_, lean_object* v_a_513_){
_start:
{
lean_object* v_res_514_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapRequestTaskCostly___redArg(v_t_510_, v_f_511_, v_a_512_);
v_res_514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_514_, 0, _res.v0);
}
lean_dec_ref(v_a_512_);
return v_res_514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_mapRequestTaskCostly(lean_object* v_00_u03b1_515_, lean_object* v_00_u03b2_516_, lean_object* v_t_517_, lean_object* v_f_518_, lean_object* v_a_519_){
_start:
{
return l_Lean_Server_RequestM_mapRequestTaskCostly___redArg(v_t_517_, v_f_518_, v_a_519_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_mapRequestTaskCostly___boxed(lean_object* v_00_u03b1_523_, lean_object* v_00_u03b2_524_, lean_object* v_t_525_, lean_object* v_f_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
lean_object* v_res_529_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapRequestTaskCostly(v_00_u03b1_523_, v_00_u03b2_524_, v_t_525_, v_f_526_, v_a_527_);
v_res_529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_529_, 0, _res.v0);
}
lean_dec_ref(v_a_527_);
return v_res_529_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCheap___redArg___lam__0(lean_object* v_f_530_, lean_object* v_x_531_, lean_object* v___y_532_){
_start:
{
if (lean_ptr_tag(v_x_531_) == 0)
{
lean_object* v_a_534_; uint8_t v_tag_535_; 
lean_dec_ref(v_f_530_);
v_a_534_ = lean_ctor_get(v_x_531_, 0);
lean_inc(v_a_534_);
lean_dec_ref_known(v_x_531_, 1);
v_tag_535_ = 1;
struct lean_results_1 _res = {v_a_534_, v_tag_535_};
return _res;
}
else
{
lean_object* v_a_536_; lean_object* v___x_537_; 
v_a_536_ = lean_ctor_get(v_x_531_, 0);
lean_inc(v_a_536_);
lean_dec_ref_known(v_x_531_, 1);
lean_inc_ref(v___y_532_);
v___x_537_ = lean_apply_3(v_f_530_, v_a_536_, v___y_532_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_537_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_537_);
lean_dec_ref(v___x_537_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCheap___redArg___lam__0___boxed(lean_object* v_f_538_, lean_object* v_x_539_, lean_object* v___y_540_, lean_object* v___y_541_){
_start:
{
lean_object* v_res_542_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindRequestTaskCheap___redArg___lam__0(v_f_538_, v_x_539_, v___y_540_);
v_res_542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_542_, 0, _res.v0);
}
lean_dec_ref(v___y_540_);
return v_res_542_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCheap___redArg(lean_object* v_t_543_, lean_object* v_f_544_, lean_object* v_a_545_){
_start:
{
lean_object* v___f_547_; 
v___f_547_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_bindRequestTaskCheap___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_547_, 0, v_f_544_);
return l_Lean_Server_RequestM_bindTaskCheap___redArg(v_t_543_, v___f_547_, v_a_545_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCheap___redArg___boxed(lean_object* v_t_550_, lean_object* v_f_551_, lean_object* v_a_552_, lean_object* v_a_553_){
_start:
{
lean_object* v_res_554_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindRequestTaskCheap___redArg(v_t_550_, v_f_551_, v_a_552_);
v_res_554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_554_, 0, _res.v0);
}
lean_dec_ref(v_a_552_);
return v_res_554_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCheap(lean_object* v_00_u03b1_555_, lean_object* v_00_u03b2_556_, lean_object* v_t_557_, lean_object* v_f_558_, lean_object* v_a_559_){
_start:
{
return l_Lean_Server_RequestM_bindRequestTaskCheap___redArg(v_t_557_, v_f_558_, v_a_559_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCheap___boxed(lean_object* v_00_u03b1_563_, lean_object* v_00_u03b2_564_, lean_object* v_t_565_, lean_object* v_f_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindRequestTaskCheap(v_00_u03b1_563_, v_00_u03b2_564_, v_t_565_, v_f_566_, v_a_567_);
v_res_569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_569_, 0, _res.v0);
}
lean_dec_ref(v_a_567_);
return v_res_569_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCostly___redArg(lean_object* v_t_570_, lean_object* v_f_571_, lean_object* v_a_572_){
_start:
{
lean_object* v___f_574_; 
v___f_574_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_bindRequestTaskCheap___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_574_, 0, v_f_571_);
return l_Lean_Server_RequestM_bindTaskCostly___redArg(v_t_570_, v___f_574_, v_a_572_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCostly___redArg___boxed(lean_object* v_t_577_, lean_object* v_f_578_, lean_object* v_a_579_, lean_object* v_a_580_){
_start:
{
lean_object* v_res_581_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindRequestTaskCostly___redArg(v_t_577_, v_f_578_, v_a_579_);
v_res_581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_581_, 0, _res.v0);
}
lean_dec_ref(v_a_579_);
return v_res_581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindRequestTaskCostly(lean_object* v_00_u03b1_582_, lean_object* v_00_u03b2_583_, lean_object* v_t_584_, lean_object* v_f_585_, lean_object* v_a_586_){
_start:
{
return l_Lean_Server_RequestM_bindRequestTaskCostly___redArg(v_t_584_, v_f_585_, v_a_586_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindRequestTaskCostly___boxed(lean_object* v_00_u03b1_590_, lean_object* v_00_u03b2_591_, lean_object* v_t_592_, lean_object* v_f_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_res_596_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindRequestTaskCostly(v_00_u03b1_590_, v_00_u03b2_591_, v_t_592_, v_f_593_, v_a_594_);
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
lean_dec_ref(v_a_594_);
return v_res_596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_parseRequestParams___redArg(lean_object* v_inst_597_, lean_object* v_params_598_){
_start:
{
lean_object* v___y_600_; uint8_t v___y_601_; 
{
struct lean_results_1 _res = l_Lean_Server_parseRequestParams___redArg(v_inst_597_, v_params_598_);
v___y_600_ = _res.v0;
v___y_601_ = _res.v1;
}
if (v___y_601_ == 0)
{
uint8_t v_tag_602_; 
v_tag_602_ = 1;
struct lean_results_1 _res = {v___y_600_, v_tag_602_};
return _res;
}
else
{
uint8_t v_tag_603_; 
v_tag_603_ = 0;
struct lean_results_1 _res = {v___y_600_, v_tag_603_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_parseRequestParams___redArg___boxed(lean_object* v_inst_604_, lean_object* v_params_605_, lean_object* v_a_606_){
_start:
{
lean_object* v_res_607_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_parseRequestParams___redArg(v_inst_604_, v_params_605_);
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
return v_res_607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_parseRequestParams(lean_object* v_paramType_608_, lean_object* v_inst_609_, lean_object* v_params_610_, lean_object* v_a_611_){
_start:
{
return l_Lean_Server_RequestM_parseRequestParams___redArg(v_inst_609_, v_params_610_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_parseRequestParams___boxed(lean_object* v_paramType_615_, lean_object* v_inst_616_, lean_object* v_params_617_, lean_object* v_a_618_, lean_object* v_a_619_){
_start:
{
lean_object* v_res_620_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_parseRequestParams(v_paramType_615_, v_inst_616_, v_params_617_, v_a_618_);
v_res_620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_620_, 0, _res.v0);
}
lean_dec_ref(v_a_618_);
return v_res_620_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_checkCancelled(lean_object* v_a_621_){
_start:
{
lean_object* v_cancelTk_623_; uint8_t v___x_624_; 
v_cancelTk_623_ = lean_ctor_get(v_a_621_, 4);
v___x_624_ = l_Lean_Server_RequestCancellationToken_wasCancelledByCancelRequest(v_cancelTk_623_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; uint8_t v_tag_626_; 
v___x_625_ = lean_box(0);
v_tag_626_ = 0;
struct lean_results_1 _res = {v___x_625_, v_tag_626_};
return _res;
}
else
{
lean_object* v___x_627_; uint8_t v_tag_628_; 
v___x_627_ = ((lean_object*)(l_Lean_Server_RequestError_requestCancelled));
v_tag_628_ = 1;
struct lean_results_1 _res = {v___x_627_, v_tag_628_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_checkCancelled___boxed(lean_object* v_a_629_, lean_object* v_a_630_){
_start:
{
lean_object* v_res_631_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_checkCancelled(v_a_629_);
v_res_631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_631_, 0, _res.v0);
}
lean_dec_ref(v_a_629_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_sendServerRequest___redArg___lam__0(lean_object* v_inst_633_, lean_object* v_x_634_){
_start:
{
if (lean_ptr_tag(v_x_634_) == 0)
{
lean_object* v_response_635_; lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_653_; 
v_response_635_ = lean_ctor_get(v_x_634_, 0);
v_isSharedCheck_653_ = !lean_is_exclusive(v_x_634_);
if (v_isSharedCheck_653_ == 0)
{
v___x_637_ = v_x_634_;
v_isShared_638_ = v_isSharedCheck_653_;
goto v_resetjp_636_;
}
else
{
lean_inc(v_response_635_);
lean_dec(v_x_634_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_653_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_639_; 
lean_inc(v_response_635_);
v___x_639_ = lean_apply_1(v_inst_633_, v_response_635_);
if (lean_ptr_tag(v___x_639_) == 0)
{
lean_object* v_a_640_; uint8_t v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
lean_del_object(v___x_637_);
v_a_640_ = lean_ctor_get(v___x_639_, 0);
lean_inc(v_a_640_);
lean_dec_ref_known(v___x_639_, 1);
v___x_641_ = 0;
v___x_642_ = ((lean_object*)(l_Lean_Server_RequestM_sendServerRequest___redArg___lam__0___closed__0));
v___x_643_ = l_Lean_Json_compress(v_response_635_);
v___x_644_ = lean_string_append(v___x_642_, v___x_643_);
lean_dec_ref(v___x_643_);
v___x_645_ = ((lean_object*)(l_Lean_Server_parseRequestParams___redArg___closed__1));
v___x_646_ = lean_string_append(v___x_644_, v___x_645_);
v___x_647_ = lean_string_append(v___x_646_, v_a_640_);
lean_dec(v_a_640_);
v___x_648_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_648_, 0, v___x_647_);
lean_ctor_set_uint8(v___x_648_, sizeof(void*)*1, v___x_641_);
return v___x_648_;
}
else
{
lean_object* v_a_649_; lean_object* v___x_651_; 
lean_dec(v_response_635_);
v_a_649_ = lean_ctor_get(v___x_639_, 0);
lean_inc(v_a_649_);
lean_dec_ref_known(v___x_639_, 1);
if (v_isShared_638_ == 0)
{
lean_ctor_set(v___x_637_, 0, v_a_649_);
v___x_651_ = v___x_637_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_a_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
}
}
else
{
uint8_t v_code_654_; lean_object* v_message_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_662_; 
lean_dec_ref(v_inst_633_);
v_code_654_ = lean_ctor_get_uint8(v_x_634_, sizeof(void*)*1);
v_message_655_ = lean_ctor_get(v_x_634_, 0);
v_isSharedCheck_662_ = !lean_is_exclusive(v_x_634_);
if (v_isSharedCheck_662_ == 0)
{
v___x_657_ = v_x_634_;
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_message_655_);
lean_dec(v_x_634_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_660_; 
if (v_isShared_658_ == 0)
{
v___x_660_ = v___x_657_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v_message_655_);
lean_ctor_set_uint8(v_reuseFailAlloc_661_, sizeof(void*)*1, v_code_654_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_sendServerRequest___redArg(lean_object* v_inst_663_, lean_object* v_inst_664_, lean_object* v_method_665_, lean_object* v_param_666_, lean_object* v_a_667_){
_start:
{
lean_object* v_serverRequestEmitter_669_; lean_object* v___f_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; uint8_t v_tag_674_; 
v_serverRequestEmitter_669_ = lean_ctor_get(v_a_667_, 5);
v___f_670_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_sendServerRequest___redArg___lam__0), 2, 1);
lean_closure_set(v___f_670_, 0, v_inst_664_);
v___x_671_ = lean_apply_1(v_inst_663_, v_param_666_);
lean_inc_ref(v_serverRequestEmitter_669_);
v___x_672_ = lean_apply_3(v_serverRequestEmitter_669_, v_method_665_, v___x_671_, lean_box(0));
v___x_673_ = l_Lean_Server_ServerTask_mapCheap___redArg(v___f_670_, v___x_672_);
v_tag_674_ = 0;
struct lean_results_1 _res = {v___x_673_, v_tag_674_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_sendServerRequest___redArg___boxed(lean_object* v_inst_675_, lean_object* v_inst_676_, lean_object* v_method_677_, lean_object* v_param_678_, lean_object* v_a_679_, lean_object* v_a_680_){
_start:
{
lean_object* v_res_681_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_sendServerRequest___redArg(v_inst_675_, v_inst_676_, v_method_677_, v_param_678_, v_a_679_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec_ref(v_a_679_);
return v_res_681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_sendServerRequest(lean_object* v_paramType_682_, lean_object* v_inst_683_, lean_object* v_responseType_684_, lean_object* v_inst_685_, lean_object* v_inst_686_, lean_object* v_method_687_, lean_object* v_param_688_, lean_object* v_a_689_){
_start:
{
return l_Lean_Server_RequestM_sendServerRequest___redArg(v_inst_683_, v_inst_685_, v_method_687_, v_param_688_, v_a_689_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_sendServerRequest___boxed(lean_object* v_paramType_693_, lean_object* v_inst_694_, lean_object* v_responseType_695_, lean_object* v_inst_696_, lean_object* v_inst_697_, lean_object* v_method_698_, lean_object* v_param_699_, lean_object* v_a_700_, lean_object* v_a_701_){
_start:
{
lean_object* v_res_702_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_sendServerRequest(v_paramType_693_, v_inst_694_, v_responseType_695_, v_inst_696_, v_inst_697_, v_method_698_, v_param_699_, v_a_700_);
v_res_702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_702_, 0, _res.v0);
}
lean_dec_ref(v_a_700_);
lean_dec(v_inst_697_);
return v_res_702_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_waitFindSnapAux___redArg(lean_object* v_notFoundX_703_, lean_object* v_x_704_, lean_object* v_x_705_, lean_object* v_a_706_){
_start:
{
if (lean_ptr_tag(v_x_705_) == 0)
{
lean_object* v_a_708_; lean_object* v___x_709_; uint8_t v_tag_710_; 
lean_dec_ref(v_x_704_);
lean_dec_ref(v_notFoundX_703_);
v_a_708_ = lean_ctor_get(v_x_705_, 0);
lean_inc(v_a_708_);
lean_dec_ref_known(v_x_705_, 1);
v___x_709_ = l_Lean_Server_RequestError_ofIoError(v_a_708_);
v_tag_710_ = 1;
struct lean_results_1 _res = {v___x_709_, v_tag_710_};
return _res;
}
else
{
lean_object* v_a_711_; 
v_a_711_ = lean_ctor_get(v_x_705_, 0);
lean_inc(v_a_711_);
lean_dec_ref_known(v_x_705_, 1);
if (!lean_is_scalar(v_a_711_))
{
lean_object* v_val_713_; lean_object* v___x_714_; 
lean_dec_ref(v_notFoundX_703_);
v_val_713_ = lean_ctor_get(v_a_711_, 0);
lean_inc(v_val_713_);
lean_dec_ref_known(v_a_711_, 1);
lean_inc_ref(v_a_706_);
v___x_714_ = lean_apply_3(v_x_704_, v_val_713_, v_a_706_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_714_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_714_);
lean_dec_ref(v___x_714_);
return _res;
}
else
{
lean_object* v___x_712_; 
lean_dec_ref(v_x_704_);
lean_inc_ref(v_a_706_);
v___x_712_ = lean_apply_2(v_notFoundX_703_, v_a_706_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_712_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_712_);
lean_dec_ref(v___x_712_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_waitFindSnapAux___redArg___boxed(lean_object* v_notFoundX_715_, lean_object* v_x_716_, lean_object* v_x_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v_res_720_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_waitFindSnapAux___redArg(v_notFoundX_715_, v_x_716_, v_x_717_, v_a_718_);
v_res_720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_720_, 0, _res.v0);
}
lean_dec_ref(v_a_718_);
return v_res_720_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_waitFindSnapAux(lean_object* v_00_u03b1_721_, lean_object* v_notFoundX_722_, lean_object* v_x_723_, lean_object* v_x_724_, lean_object* v_a_725_){
_start:
{
return l_Lean_Server_RequestM_waitFindSnapAux___redArg(v_notFoundX_722_, v_x_723_, v_x_724_, v_a_725_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_waitFindSnapAux___boxed(lean_object* v_00_u03b1_729_, lean_object* v_notFoundX_730_, lean_object* v_x_731_, lean_object* v_x_732_, lean_object* v_a_733_, lean_object* v_a_734_){
_start:
{
lean_object* v_res_735_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_waitFindSnapAux(v_00_u03b1_729_, v_notFoundX_730_, v_x_731_, v_x_732_, v_a_733_);
v_res_735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_735_, 0, _res.v0);
}
lean_dec_ref(v_a_733_);
return v_res_735_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnap___redArg(lean_object* v_doc_736_, lean_object* v_p_737_, lean_object* v_notFoundX_738_, lean_object* v_x_739_, lean_object* v_a_740_){
_start:
{
lean_object* v_toEditableDocumentCore_742_; lean_object* v_cmdSnaps_743_; lean_object* v_findTask_744_; lean_object* v___x_745_; 
v_toEditableDocumentCore_742_ = lean_ctor_get(v_doc_736_, 0);
lean_inc_ref(v_toEditableDocumentCore_742_);
lean_dec_ref(v_doc_736_);
v_cmdSnaps_743_ = lean_ctor_get(v_toEditableDocumentCore_742_, 2);
lean_inc(v_cmdSnaps_743_);
lean_dec_ref(v_toEditableDocumentCore_742_);
v_findTask_744_ = l_Lean_AsyncList_waitFind_x3f___redArg(v_p_737_, v_cmdSnaps_743_);
v___x_745_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_waitFindSnapAux___boxed), 6, 3);
lean_closure_set(v___x_745_, 0, lean_box(0));
lean_closure_set(v___x_745_, 1, v_notFoundX_738_);
lean_closure_set(v___x_745_, 2, v_x_739_);
return l_Lean_Server_RequestM_mapTaskCostly___redArg(v_findTask_744_, v___x_745_, v_a_740_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnap___redArg___boxed(lean_object* v_doc_748_, lean_object* v_p_749_, lean_object* v_notFoundX_750_, lean_object* v_x_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_withWaitFindSnap___redArg(v_doc_748_, v_p_749_, v_notFoundX_750_, v_x_751_, v_a_752_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec_ref(v_a_752_);
return v_res_754_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnap(lean_object* v_00_u03b2_755_, lean_object* v_doc_756_, lean_object* v_p_757_, lean_object* v_notFoundX_758_, lean_object* v_x_759_, lean_object* v_a_760_){
_start:
{
return l_Lean_Server_RequestM_withWaitFindSnap___redArg(v_doc_756_, v_p_757_, v_notFoundX_758_, v_x_759_, v_a_760_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnap___boxed(lean_object* v_00_u03b2_764_, lean_object* v_doc_765_, lean_object* v_p_766_, lean_object* v_notFoundX_767_, lean_object* v_x_768_, lean_object* v_a_769_, lean_object* v_a_770_){
_start:
{
lean_object* v_res_771_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_withWaitFindSnap(v_00_u03b2_764_, v_doc_765_, v_p_766_, v_notFoundX_767_, v_x_768_, v_a_769_);
v_res_771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_771_, 0, _res.v0);
}
lean_dec_ref(v_a_769_);
return v_res_771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindWaitFindSnap___redArg(lean_object* v_doc_772_, lean_object* v_p_773_, lean_object* v_notFoundX_774_, lean_object* v_x_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_toEditableDocumentCore_778_; lean_object* v_cmdSnaps_779_; lean_object* v_findTask_780_; lean_object* v___x_781_; 
v_toEditableDocumentCore_778_ = lean_ctor_get(v_doc_772_, 0);
lean_inc_ref(v_toEditableDocumentCore_778_);
lean_dec_ref(v_doc_772_);
v_cmdSnaps_779_ = lean_ctor_get(v_toEditableDocumentCore_778_, 2);
lean_inc(v_cmdSnaps_779_);
lean_dec_ref(v_toEditableDocumentCore_778_);
v_findTask_780_ = l_Lean_AsyncList_waitFind_x3f___redArg(v_p_773_, v_cmdSnaps_779_);
v___x_781_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_waitFindSnapAux___boxed), 6, 3);
lean_closure_set(v___x_781_, 0, lean_box(0));
lean_closure_set(v___x_781_, 1, v_notFoundX_774_);
lean_closure_set(v___x_781_, 2, v_x_775_);
return l_Lean_Server_RequestM_bindTaskCostly___redArg(v_findTask_780_, v___x_781_, v_a_776_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindWaitFindSnap___redArg___boxed(lean_object* v_doc_784_, lean_object* v_p_785_, lean_object* v_notFoundX_786_, lean_object* v_x_787_, lean_object* v_a_788_, lean_object* v_a_789_){
_start:
{
lean_object* v_res_790_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindWaitFindSnap___redArg(v_doc_784_, v_p_785_, v_notFoundX_786_, v_x_787_, v_a_788_);
v_res_790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_790_, 0, _res.v0);
}
lean_dec_ref(v_a_788_);
return v_res_790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_bindWaitFindSnap(lean_object* v_00_u03b2_791_, lean_object* v_doc_792_, lean_object* v_p_793_, lean_object* v_notFoundX_794_, lean_object* v_x_795_, lean_object* v_a_796_){
_start:
{
return l_Lean_Server_RequestM_bindWaitFindSnap___redArg(v_doc_792_, v_p_793_, v_notFoundX_794_, v_x_795_, v_a_796_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_bindWaitFindSnap___boxed(lean_object* v_00_u03b2_800_, lean_object* v_doc_801_, lean_object* v_p_802_, lean_object* v_notFoundX_803_, lean_object* v_x_804_, lean_object* v_a_805_, lean_object* v_a_806_){
_start:
{
lean_object* v_res_807_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_bindWaitFindSnap(v_00_u03b2_800_, v_doc_801_, v_p_802_, v_notFoundX_803_, v_x_804_, v_a_805_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec_ref(v_a_805_);
return v_res_807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00Lean_Server_RequestM_withWaitFindSnapAtPos_spec__0(lean_object* v___y_808_){
_start:
{
lean_object* v_doc_810_; uint8_t v_tag_811_; 
v_doc_810_ = lean_ctor_get(v___y_808_, 1);
v_tag_811_ = 0;
lean_inc_ref(v_doc_810_);
struct lean_results_1 _res = {v_doc_810_, v_tag_811_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Server_RequestM_withWaitFindSnapAtPos_spec__0___boxed(lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
lean_object* v_res_814_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_Server_RequestM_withWaitFindSnapAtPos_spec__0(v___y_812_);
v_res_814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_814_, 0, _res.v0);
}
lean_dec_ref(v___y_812_);
return v_res_814_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__0(lean_object* v___x_815_, lean_object* v_s_816_){
_start:
{
lean_object* v___x_817_; uint8_t v___x_818_; 
v___x_817_ = l_Lean_Server_Snapshots_Snapshot_endPos(v_s_816_);
v___x_818_ = lean_nat_dec_le(v___x_815_, v___x_817_);
lean_dec(v___x_817_);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__0___boxed(lean_object* v___x_819_, lean_object* v_s_820_){
_start:
{
uint8_t v_res_821_; lean_object* v_r_822_; 
v_res_821_ = l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__0(v___x_819_, v_s_820_);
lean_dec_ref(v_s_820_);
lean_dec(v___x_819_);
v_r_822_ = lean_box(v_res_821_);
return v_r_822_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__1(lean_object* v___x_823_, lean_object* v___y_824_){
_start:
{
uint8_t v_tag_826_; 
v_tag_826_ = 1;
struct lean_results_1 _res = {v___x_823_, v_tag_826_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__1___boxed(lean_object* v___x_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
lean_object* v_res_830_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__1(v___x_827_, v___y_828_);
v_res_830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_830_, 0, _res.v0);
}
lean_dec_ref(v___y_828_);
return v_res_830_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg(lean_object* v_lspPos_835_, lean_object* v_f_836_, lean_object* v_a_837_){
_start:
{
lean_object* v___y_839_; uint8_t v___y_840_; lean_object* v_toEditableDocumentCore_841_; lean_object* v_meta_842_; lean_object* v_text_843_; lean_object* v_line_844_; lean_object* v_character_845_; lean_object* v___x_846_; lean_object* v___f_847_; uint8_t v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___f_861_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_Server_RequestM_withWaitFindSnapAtPos_spec__0(v_a_837_);
v___y_839_ = _res.v0;
v___y_840_ = _res.v1;
}
v_toEditableDocumentCore_841_ = lean_ctor_get(v___y_839_, 0);
v_meta_842_ = lean_ctor_get(v_toEditableDocumentCore_841_, 0);
v_text_843_ = lean_ctor_get(v_meta_842_, 3);
v_line_844_ = lean_ctor_get(v_lspPos_835_, 0);
lean_inc(v_line_844_);
v_character_845_ = lean_ctor_get(v_lspPos_835_, 1);
lean_inc(v_character_845_);
v___x_846_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_843_, v_lspPos_835_);
v___f_847_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_847_, 0, v___x_846_);
v___x_848_ = 3;
v___x_849_ = ((lean_object*)(l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__0));
v___x_850_ = ((lean_object*)(l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__1));
v___x_851_ = l_Nat_reprFast(v_line_844_);
lean_dec(v_line_844_);
v___x_852_ = lean_string_append(v___x_850_, v___x_851_);
lean_dec_ref(v___x_851_);
v___x_853_ = ((lean_object*)(l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__2));
v___x_854_ = lean_string_append(v___x_852_, v___x_853_);
v___x_855_ = l_Nat_reprFast(v_character_845_);
lean_dec(v_character_845_);
v___x_856_ = lean_string_append(v___x_854_, v___x_855_);
lean_dec_ref(v___x_855_);
v___x_857_ = ((lean_object*)(l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___closed__3));
v___x_858_ = lean_string_append(v___x_856_, v___x_857_);
v___x_859_ = lean_string_append(v___x_849_, v___x_858_);
lean_dec_ref(v___x_858_);
v___x_860_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_860_, 0, v___x_859_);
lean_ctor_set_uint8(v___x_860_, sizeof(void*)*1, v___x_848_);
v___f_861_ = lean_alloc_closure((void*)(l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_861_, 0, v___x_860_);
return l_Lean_Server_RequestM_withWaitFindSnap___redArg(v___y_839_, v___f_847_, v___f_861_, v_f_836_, v_a_837_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg___boxed(lean_object* v_lspPos_864_, lean_object* v_f_865_, lean_object* v_a_866_, lean_object* v_a_867_){
_start:
{
lean_object* v_res_868_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg(v_lspPos_864_, v_f_865_, v_a_866_);
v_res_868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_868_, 0, _res.v0);
}
lean_dec_ref(v_a_866_);
return v_res_868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnapAtPos(lean_object* v_00_u03b1_869_, lean_object* v_lspPos_870_, lean_object* v_f_871_, lean_object* v_a_872_){
_start:
{
return l_Lean_Server_RequestM_withWaitFindSnapAtPos___redArg(v_lspPos_870_, v_f_871_, v_a_872_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_withWaitFindSnapAtPos___boxed(lean_object* v_00_u03b1_876_, lean_object* v_lspPos_877_, lean_object* v_f_878_, lean_object* v_a_879_, lean_object* v_a_880_){
_start:
{
lean_object* v_res_881_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_withWaitFindSnapAtPos(v_00_u03b1_876_, v_lspPos_877_, v_f_878_, v_a_879_);
v_res_881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_881_, 0, _res.v0);
}
lean_dec_ref(v_a_879_);
return v_res_881_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runCommandElabM___redArg(lean_object* v_snap_882_, lean_object* v_c_883_, lean_object* v_a_884_){
_start:
{
lean_object* v_doc_886_; lean_object* v_toEditableDocumentCore_887_; lean_object* v_meta_888_; lean_object* v___x_889_; lean_object* v___y_890_; uint8_t v___y_891_; 
v_doc_886_ = lean_ctor_get(v_a_884_, 1);
v_toEditableDocumentCore_887_ = lean_ctor_get(v_doc_886_, 0);
v_meta_888_ = lean_ctor_get(v_toEditableDocumentCore_887_, 0);
lean_inc_ref(v_a_884_);
v___x_889_ = lean_apply_1(v_c_883_, v_a_884_);
{
struct lean_results_1 _res = l_Lean_Server_Snapshots_Snapshot_runCommandElabM___redArg(v_snap_882_, v_meta_888_, v___x_889_);
v___y_890_ = _res.v0;
v___y_891_ = _res.v1;
}
if (v___y_891_ == 0)
{
if (lean_obj_tag(v___y_890_) == 0)
{
lean_object* v_a_892_; uint8_t v_tag_893_; 
v_a_892_ = lean_ctor_get(v___y_890_, 0);
lean_inc(v_a_892_);
lean_dec_ref_known(v___y_890_, 1);
v_tag_893_ = 1;
struct lean_results_1 _res = {v_a_892_, v_tag_893_};
return _res;
}
else
{
lean_object* v_a_894_; uint8_t v_tag_895_; 
v_a_894_ = lean_ctor_get(v___y_890_, 0);
lean_inc(v_a_894_);
lean_dec_ref_known(v___y_890_, 1);
v_tag_895_ = 0;
struct lean_results_1 _res = {v_a_894_, v_tag_895_};
return _res;
}
}
else
{
lean_object* v___y_896_; uint8_t v___y_897_; uint8_t v_tag_898_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestError_ofException(v___y_890_);
v___y_896_ = _res.v0;
v___y_897_ = _res.v1;
}
lean_dec(v___y_890_);
v_tag_898_ = 1;
struct lean_results_1 _res = {v___y_896_, v_tag_898_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runCommandElabM___redArg___boxed(lean_object* v_snap_899_, lean_object* v_c_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v_res_903_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_runCommandElabM___redArg(v_snap_899_, v_c_900_, v_a_901_);
v_res_903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_903_, 0, _res.v0);
}
lean_dec_ref(v_a_901_);
return v_res_903_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runCommandElabM(lean_object* v_00_u03b1_904_, lean_object* v_snap_905_, lean_object* v_c_906_, lean_object* v_a_907_){
_start:
{
return l_Lean_Server_RequestM_runCommandElabM___redArg(v_snap_905_, v_c_906_, v_a_907_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runCommandElabM___boxed(lean_object* v_00_u03b1_911_, lean_object* v_snap_912_, lean_object* v_c_913_, lean_object* v_a_914_, lean_object* v_a_915_){
_start:
{
lean_object* v_res_916_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_runCommandElabM(v_00_u03b1_911_, v_snap_912_, v_c_913_, v_a_914_);
v_res_916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_916_, 0, _res.v0);
}
lean_dec_ref(v_a_914_);
return v_res_916_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runCoreM___redArg(lean_object* v_snap_917_, lean_object* v_c_918_, lean_object* v_a_919_){
_start:
{
lean_object* v_doc_921_; lean_object* v_toEditableDocumentCore_922_; lean_object* v_meta_923_; lean_object* v___x_924_; lean_object* v___y_925_; uint8_t v___y_926_; 
v_doc_921_ = lean_ctor_get(v_a_919_, 1);
v_toEditableDocumentCore_922_ = lean_ctor_get(v_doc_921_, 0);
v_meta_923_ = lean_ctor_get(v_toEditableDocumentCore_922_, 0);
lean_inc_ref(v_a_919_);
v___x_924_ = lean_apply_1(v_c_918_, v_a_919_);
{
struct lean_results_1 _res = l_Lean_Server_Snapshots_Snapshot_runCoreM___redArg(v_snap_917_, v_meta_923_, v___x_924_);
v___y_925_ = _res.v0;
v___y_926_ = _res.v1;
}
if (v___y_926_ == 0)
{
if (lean_obj_tag(v___y_925_) == 0)
{
lean_object* v_a_927_; uint8_t v_tag_928_; 
v_a_927_ = lean_ctor_get(v___y_925_, 0);
lean_inc(v_a_927_);
lean_dec_ref_known(v___y_925_, 1);
v_tag_928_ = 1;
struct lean_results_1 _res = {v_a_927_, v_tag_928_};
return _res;
}
else
{
lean_object* v_a_929_; uint8_t v_tag_930_; 
v_a_929_ = lean_ctor_get(v___y_925_, 0);
lean_inc(v_a_929_);
lean_dec_ref_known(v___y_925_, 1);
v_tag_930_ = 0;
struct lean_results_1 _res = {v_a_929_, v_tag_930_};
return _res;
}
}
else
{
lean_object* v___y_931_; uint8_t v___y_932_; uint8_t v_tag_933_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestError_ofException(v___y_925_);
v___y_931_ = _res.v0;
v___y_932_ = _res.v1;
}
lean_dec(v___y_925_);
v_tag_933_ = 1;
struct lean_results_1 _res = {v___y_931_, v_tag_933_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runCoreM___redArg___boxed(lean_object* v_snap_934_, lean_object* v_c_935_, lean_object* v_a_936_, lean_object* v_a_937_){
_start:
{
lean_object* v_res_938_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_runCoreM___redArg(v_snap_934_, v_c_935_, v_a_936_);
v_res_938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_938_, 0, _res.v0);
}
lean_dec_ref(v_a_936_);
return v_res_938_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runCoreM(lean_object* v_00_u03b1_939_, lean_object* v_snap_940_, lean_object* v_c_941_, lean_object* v_a_942_){
_start:
{
return l_Lean_Server_RequestM_runCoreM___redArg(v_snap_940_, v_c_941_, v_a_942_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runCoreM___boxed(lean_object* v_00_u03b1_946_, lean_object* v_snap_947_, lean_object* v_c_948_, lean_object* v_a_949_, lean_object* v_a_950_){
_start:
{
lean_object* v_res_951_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_runCoreM(v_00_u03b1_946_, v_snap_947_, v_c_948_, v_a_949_);
v_res_951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_951_, 0, _res.v0);
}
lean_dec_ref(v_a_949_);
return v_res_951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runTermElabM___redArg(lean_object* v_snap_952_, lean_object* v_c_953_, lean_object* v_a_954_){
_start:
{
lean_object* v_doc_956_; lean_object* v_toEditableDocumentCore_957_; lean_object* v_meta_958_; lean_object* v___x_959_; lean_object* v___y_960_; uint8_t v___y_961_; 
v_doc_956_ = lean_ctor_get(v_a_954_, 1);
v_toEditableDocumentCore_957_ = lean_ctor_get(v_doc_956_, 0);
v_meta_958_ = lean_ctor_get(v_toEditableDocumentCore_957_, 0);
lean_inc_ref(v_a_954_);
v___x_959_ = lean_apply_1(v_c_953_, v_a_954_);
{
struct lean_results_1 _res = l_Lean_Server_Snapshots_Snapshot_runTermElabM___redArg(v_snap_952_, v_meta_958_, v___x_959_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
if (lean_obj_tag(v___y_960_) == 0)
{
lean_object* v_a_962_; uint8_t v_tag_963_; 
v_a_962_ = lean_ctor_get(v___y_960_, 0);
lean_inc(v_a_962_);
lean_dec_ref_known(v___y_960_, 1);
v_tag_963_ = 1;
struct lean_results_1 _res = {v_a_962_, v_tag_963_};
return _res;
}
else
{
lean_object* v_a_964_; uint8_t v_tag_965_; 
v_a_964_ = lean_ctor_get(v___y_960_, 0);
lean_inc(v_a_964_);
lean_dec_ref_known(v___y_960_, 1);
v_tag_965_ = 0;
struct lean_results_1 _res = {v_a_964_, v_tag_965_};
return _res;
}
}
else
{
lean_object* v___y_966_; uint8_t v___y_967_; uint8_t v_tag_968_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestError_ofException(v___y_960_);
v___y_966_ = _res.v0;
v___y_967_ = _res.v1;
}
lean_dec(v___y_960_);
v_tag_968_ = 1;
struct lean_results_1 _res = {v___y_966_, v_tag_968_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runTermElabM___redArg___boxed(lean_object* v_snap_969_, lean_object* v_c_970_, lean_object* v_a_971_, lean_object* v_a_972_){
_start:
{
lean_object* v_res_973_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_runTermElabM___redArg(v_snap_969_, v_c_970_, v_a_971_);
v_res_973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_973_, 0, _res.v0);
}
lean_dec_ref(v_a_971_);
return v_res_973_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_runTermElabM(lean_object* v_00_u03b1_974_, lean_object* v_snap_975_, lean_object* v_c_976_, lean_object* v_a_977_){
_start:
{
return l_Lean_Server_RequestM_runTermElabM___redArg(v_snap_975_, v_c_976_, v_a_977_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_runTermElabM___boxed(lean_object* v_00_u03b1_981_, lean_object* v_snap_982_, lean_object* v_c_983_, lean_object* v_a_984_, lean_object* v_a_985_){
_start:
{
lean_object* v_res_986_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_runTermElabM(v_00_u03b1_981_, v_snap_982_, v_c_983_, v_a_984_);
v_res_986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_986_, 0, _res.v0);
}
lean_dec_ref(v_a_984_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage(lean_object* v_id_993_, lean_object* v_r_994_){
_start:
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___y_998_; 
v___x_995_ = ((lean_object*)(l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__0));
v___x_996_ = ((lean_object*)(l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__1));
switch(lean_obj_tag(v_id_993_))
{
case 0:
{
lean_object* v_s_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1019_; 
v_s_1012_ = lean_ctor_get(v_id_993_, 0);
v_isSharedCheck_1019_ = !lean_is_exclusive(v_id_993_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1014_ = v_id_993_;
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_s_1012_);
lean_dec(v_id_993_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1019_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1017_; 
if (v_isShared_1015_ == 0)
{
lean_ctor_set_tag(v___x_1014_, 3);
v___x_1017_ = v___x_1014_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_s_1012_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
v___y_998_ = v___x_1017_;
goto v___jp_997_;
}
}
}
case 1:
{
lean_object* v_n_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1027_; 
v_n_1020_ = lean_ctor_get(v_id_993_, 0);
v_isSharedCheck_1027_ = !lean_is_exclusive(v_id_993_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1022_ = v_id_993_;
v_isShared_1023_ = v_isSharedCheck_1027_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_n_1020_);
lean_dec(v_id_993_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1027_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___x_1025_; 
if (v_isShared_1023_ == 0)
{
lean_ctor_set_tag(v___x_1022_, 2);
v___x_1025_ = v___x_1022_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_n_1020_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
v___y_998_ = v___x_1025_;
goto v___jp_997_;
}
}
}
case 2:
{
lean_object* v___x_1028_; 
v___x_1028_ = lean_box(0);
v___y_998_ = v___x_1028_;
goto v___jp_997_;
}
default: LEAN_UNREACHABLE();
}
v___jp_997_:
{
lean_object* v_serialized_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v_serialized_999_ = lean_ctor_get(v_r_994_, 1);
v___x_1000_ = l_Lean_Json_compress(v___y_998_);
v___x_1001_ = lean_string_append(v___x_996_, v___x_1000_);
lean_dec_ref(v___x_1000_);
v___x_1002_ = ((lean_object*)(l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__2));
v___x_1003_ = lean_string_append(v___x_1001_, v___x_1002_);
v___x_1004_ = lean_string_append(v___x_995_, v___x_1003_);
lean_dec_ref(v___x_1003_);
v___x_1005_ = ((lean_object*)(l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__3));
v___x_1006_ = lean_string_append(v___x_1004_, v___x_1005_);
v___x_1007_ = ((lean_object*)(l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__4));
v___x_1008_ = lean_string_append(v___x_1007_, v_serialized_999_);
v___x_1009_ = lean_string_append(v___x_1006_, v___x_1008_);
lean_dec_ref(v___x_1008_);
v___x_1010_ = ((lean_object*)(l_Lean_Server_SerializedLspResponse_toSerializedMessage___closed__5));
v___x_1011_ = lean_string_append(v___x_1009_, v___x_1010_);
return v___x_1011_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_SerializedLspResponse_toSerializedMessage___boxed(lean_object* v_id_1029_, lean_object* v_r_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_Lean_Server_SerializedLspResponse_toSerializedMessage(v_id_1029_, v_r_1030_);
lean_dec_ref(v_r_1030_);
return v_res_1031_;
}
}
static lean_object* _init_l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1032_; 
v___x_1032_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1032_;
}
}
static lean_object* _init_l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__1_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = lean_obj_once(&l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_, &l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2__once, _init_l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_);
v___x_1034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; uint8_t v_tag_1038_; 
v___x_1036_ = lean_obj_once(&l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__1_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_, &l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__1_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2__once, _init_l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__1_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_);
v___x_1037_ = lean_st_mk_ref(v___x_1036_);
v_tag_1038_ = 0;
struct lean_results_1 _res = {v___x_1037_, v_tag_1038_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2____boxed(lean_object* v_a_1039_){
_start:
{
lean_object* v_res_1040_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_();
v_res_1040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1040_, 0, _res.v0);
}
return v_res_1040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerLspRequestHandler___redArg___lam__0(lean_object* v_inst_1041_, lean_object* v_inst_1042_, lean_object* v_j_1043_){
_start:
{
lean_object* v___y_1044_; uint8_t v___y_1045_; 
{
struct lean_results_1 _res = l_Lean_Server_parseRequestParams___redArg(v_inst_1041_, v_j_1043_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
if (v___y_1045_ == 0)
{
uint8_t v_tag_1046_; 
lean_dec_ref(v_inst_1042_);
v_tag_1046_ = 0;
struct lean_results_1 _res = {v___y_1044_, v_tag_1046_};
return _res;
}
else
{
lean_object* v___x_1047_; uint8_t v_tag_1048_; 
v___x_1047_ = lean_apply_1(v_inst_1042_, v___y_1044_);
v_tag_1048_ = 1;
struct lean_results_1 _res = {v___x_1047_, v_tag_1048_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___lam__0___boxed(lean_object* v_inst_1049_, lean_object* v_inst_1050_, lean_object* v_j_1051_){
_start:
{
lean_object* v_res_1052_; 
{
struct lean_results_1 _res = l_Lean_Server_registerLspRequestHandler___redArg___lam__0(v_inst_1049_, v_inst_1050_, v_j_1051_);
v_res_1052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1052_, 0, _res.v0);
}
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___lam__1(lean_object* v_serialize_x3f_1053_, uint8_t v_val_1054_, lean_object* v_inst_1055_, lean_object* v_r_1056_){
_start:
{
if (lean_obj_tag(v_serialize_x3f_1053_) == 1)
{
lean_object* v_val_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
lean_dec_ref(v_inst_1055_);
v_val_1057_ = lean_ctor_get(v_serialize_x3f_1053_, 0);
lean_inc(v_val_1057_);
lean_dec_ref_known(v_serialize_x3f_1053_, 1);
v___x_1058_ = lean_box(0);
v___x_1059_ = lean_apply_1(v_val_1057_, v_r_1056_);
v___x_1060_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1060_, 0, v___x_1058_);
lean_ctor_set(v___x_1060_, 1, v___x_1059_);
lean_ctor_set_uint8(v___x_1060_, sizeof(void*)*2, v_val_1054_);
return v___x_1060_;
}
else
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
lean_dec(v_serialize_x3f_1053_);
v___x_1061_ = lean_apply_1(v_inst_1055_, v_r_1056_);
lean_inc(v___x_1061_);
v___x_1062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
v___x_1063_ = l_Lean_Json_compress(v___x_1061_);
v___x_1064_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1064_, 0, v___x_1062_);
lean_ctor_set(v___x_1064_, 1, v___x_1063_);
lean_ctor_set_uint8(v___x_1064_, sizeof(void*)*2, v_val_1054_);
return v___x_1064_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___lam__1___boxed(lean_object* v_serialize_x3f_1065_, lean_object* v_val_1066_, lean_object* v_inst_1067_, lean_object* v_r_1068_){
_start:
{
uint8_t v_val_1236__boxed_1069_; lean_object* v_res_1070_; 
v_val_1236__boxed_1069_ = lean_unbox(v_val_1066_);
v_res_1070_ = l_Lean_Server_registerLspRequestHandler___redArg___lam__1(v_serialize_x3f_1065_, v_val_1236__boxed_1069_, v_inst_1067_, v_r_1068_);
return v_res_1070_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerLspRequestHandler___redArg___lam__2(lean_object* v_inst_1071_, lean_object* v_handler_1072_, lean_object* v___f_1073_, lean_object* v_j_1074_, lean_object* v___y_1075_){
_start:
{
lean_object* v___y_1077_; uint8_t v___y_1078_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_parseRequestParams___redArg(v_inst_1071_, v_j_1074_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
lean_object* v___x_1079_; 
lean_inc_ref(v___y_1075_);
v___x_1079_ = lean_apply_3(v_handler_1072_, v___y_1077_, v___y_1075_, lean_box(0));
if (lean_ptr_tag(v___x_1079_) == 0)
{
lean_object* v_a_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; uint8_t v_tag_1083_; 
v_a_1080_ = lean_ctor_get(v___x_1079_, 0);
lean_inc(v_a_1080_);
lean_dec_ref_known(v___x_1079_, 1);
v___x_1081_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_1081_, 0, lean_box(0));
lean_closure_set(v___x_1081_, 1, lean_box(0));
lean_closure_set(v___x_1081_, 2, lean_box(0));
lean_closure_set(v___x_1081_, 3, v___f_1073_);
v___x_1082_ = l_Lean_Server_ServerTask_mapCheap___redArg(v___x_1081_, v_a_1080_);
v_tag_1083_ = 0;
struct lean_results_1 _res = {v___x_1082_, v_tag_1083_};
return _res;
}
else
{
lean_object* v_a_1084_; uint8_t v_tag_1085_; 
lean_dec_ref(v___f_1073_);
v_a_1084_ = lean_ctor_get(v___x_1079_, 0);
lean_inc(v_a_1084_);
lean_dec_ref_known(v___x_1079_, 1);
v_tag_1085_ = 1;
struct lean_results_1 _res = {v_a_1084_, v_tag_1085_};
return _res;
}
}
else
{
uint8_t v_tag_1086_; 
lean_dec_ref(v___f_1073_);
lean_dec_ref(v_handler_1072_);
v_tag_1086_ = 1;
struct lean_results_1 _res = {v___y_1077_, v_tag_1086_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___lam__2___boxed(lean_object* v_inst_1087_, lean_object* v_handler_1088_, lean_object* v___f_1089_, lean_object* v_j_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v_res_1093_; 
{
struct lean_results_1 _res = l_Lean_Server_registerLspRequestHandler___redArg___lam__2(v_inst_1087_, v_handler_1088_, v___f_1089_, v_j_1090_, v___y_1091_);
v_res_1093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1093_, 0, _res.v0);
}
lean_dec_ref(v___y_1091_);
return v_res_1093_;
}
}
static lean_object* _init_l_Lean_Server_registerLspRequestHandler___redArg___closed__0(void){
_start:
{
lean_object* v___x_1094_; lean_object* v___f_1095_; 
v___x_1094_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
v___f_1095_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1095_, 0, v___x_1094_);
return v___f_1095_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerLspRequestHandler___redArg(lean_object* v_method_1100_, lean_object* v_inst_1101_, lean_object* v_inst_1102_, lean_object* v_inst_1103_, lean_object* v_handler_1104_, lean_object* v_serialize_x3f_1105_){
_start:
{
lean_object* v___f_1107_; lean_object* v___f_1108_; lean_object* v___x_1109_; uint8_t v___x_1110_; 
lean_inc_ref(v_inst_1101_);
v___f_1107_ = lean_alloc_closure((void*)(l_Lean_Server_registerLspRequestHandler___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1107_, 0, v_inst_1101_);
lean_closure_set(v___f_1107_, 1, v_inst_1102_);
v___f_1108_ = lean_obj_once(&l_Lean_Server_registerLspRequestHandler___redArg___closed__0, &l_Lean_Server_registerLspRequestHandler___redArg___closed__0_once, _init_l_Lean_Server_registerLspRequestHandler___redArg___closed__0);
v___x_1109_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__1));
v___x_1110_ = l_Lean_initializing();
if (v___x_1110_ == 0)
{
lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; uint8_t v_tag_1116_; 
lean_dec_ref(v___f_1107_);
lean_dec(v_serialize_x3f_1105_);
lean_dec_ref(v_handler_1104_);
lean_dec_ref(v_inst_1103_);
lean_dec_ref(v_inst_1101_);
v___x_1111_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__2));
v___x_1112_ = lean_string_append(v___x_1111_, v_method_1100_);
lean_dec_ref(v_method_1100_);
v___x_1113_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__3));
v___x_1114_ = lean_string_append(v___x_1112_, v___x_1113_);
v___x_1115_ = lean_mk_io_user_error(v___x_1114_);
v_tag_1116_ = 1;
struct lean_results_1 _res = {v___x_1115_, v_tag_1116_};
return _res;
}
else
{
lean_object* v___x_1117_; lean_object* v___f_1118_; lean_object* v___f_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; uint8_t v___x_1122_; 
v___x_1117_ = lean_box(v___x_1110_);
v___f_1118_ = lean_alloc_closure((void*)(l_Lean_Server_registerLspRequestHandler___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1118_, 0, v_serialize_x3f_1105_);
lean_closure_set(v___f_1118_, 1, v___x_1117_);
lean_closure_set(v___f_1118_, 2, v_inst_1103_);
v___f_1119_ = lean_alloc_closure((void*)(l_Lean_Server_registerLspRequestHandler___redArg___lam__2___boxed), 6, 3);
lean_closure_set(v___f_1119_, 0, v_inst_1101_);
lean_closure_set(v___f_1119_, 1, v_handler_1104_);
lean_closure_set(v___f_1119_, 2, v___f_1118_);
v___x_1120_ = l_Lean_Server_requestHandlers;
v___x_1121_ = lean_st_ref_get(v___x_1120_);
lean_inc_ref(v_method_1100_);
v___x_1122_ = l_Lean_PersistentHashMap_contains___redArg(v___f_1108_, v___x_1109_, v___x_1121_, v_method_1100_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; uint8_t v_tag_1127_; 
v___x_1123_ = lean_st_ref_take(v___x_1120_);
v___x_1124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1124_, 0, v___f_1107_);
lean_ctor_set(v___x_1124_, 1, v___f_1119_);
v___x_1125_ = l_Lean_PersistentHashMap_insert___redArg(v___f_1108_, v___x_1109_, v___x_1123_, v_method_1100_, v___x_1124_);
v___x_1126_ = lean_st_ref_put(v___x_1120_, v___x_1125_);
v_tag_1127_ = 0;
struct lean_results_1 _res = {v___x_1126_, v_tag_1127_};
return _res;
}
else
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; uint8_t v_tag_1133_; 
lean_dec_ref(v___f_1119_);
lean_dec_ref(v___f_1107_);
v___x_1128_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__2));
v___x_1129_ = lean_string_append(v___x_1128_, v_method_1100_);
lean_dec_ref(v_method_1100_);
v___x_1130_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__4));
v___x_1131_ = lean_string_append(v___x_1129_, v___x_1130_);
v___x_1132_ = lean_mk_io_user_error(v___x_1131_);
v_tag_1133_ = 1;
struct lean_results_1 _res = {v___x_1132_, v_tag_1133_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___redArg___boxed(lean_object* v_method_1134_, lean_object* v_inst_1135_, lean_object* v_inst_1136_, lean_object* v_inst_1137_, lean_object* v_handler_1138_, lean_object* v_serialize_x3f_1139_, lean_object* v_a_1140_){
_start:
{
lean_object* v_res_1141_; 
{
struct lean_results_1 _res = l_Lean_Server_registerLspRequestHandler___redArg(v_method_1134_, v_inst_1135_, v_inst_1136_, v_inst_1137_, v_handler_1138_, v_serialize_x3f_1139_);
v_res_1141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1141_, 0, _res.v0);
}
return v_res_1141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerLspRequestHandler(lean_object* v_method_1142_, lean_object* v_paramType_1143_, lean_object* v_inst_1144_, lean_object* v_inst_1145_, lean_object* v_respType_1146_, lean_object* v_inst_1147_, lean_object* v_handler_1148_, lean_object* v_serialize_x3f_1149_){
_start:
{
return l_Lean_Server_registerLspRequestHandler___redArg(v_method_1142_, v_inst_1144_, v_inst_1145_, v_inst_1147_, v_handler_1148_, v_serialize_x3f_1149_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerLspRequestHandler___boxed(lean_object* v_method_1153_, lean_object* v_paramType_1154_, lean_object* v_inst_1155_, lean_object* v_inst_1156_, lean_object* v_respType_1157_, lean_object* v_inst_1158_, lean_object* v_handler_1159_, lean_object* v_serialize_x3f_1160_, lean_object* v_a_1161_){
_start:
{
lean_object* v_res_1162_; 
{
struct lean_results_1 _res = l_Lean_Server_registerLspRequestHandler(v_method_1153_, v_paramType_1154_, v_inst_1155_, v_inst_1156_, v_respType_1157_, v_inst_1158_, v_handler_1159_, v_serialize_x3f_1160_);
v_res_1162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1162_, 0, _res.v0);
}
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1163_, lean_object* v_vals_1164_, lean_object* v_k_1165_, lean_object* v_miss_1166_, size_t v_i_1167_){
_start:
{
size_t v___x_1168_; uint8_t v___x_1169_; 
v___x_1168_ = lean_array_size(v_keys_1163_);
v___x_1169_ = lean_usize_dec_lt(v_i_1167_, v___x_1168_);
if (v___x_1169_ == 0)
{
lean_inc(v_miss_1166_);
return v_miss_1166_;
}
else
{
lean_object* v_key_1170_; uint8_t v___x_1171_; 
v_key_1170_ = lean_array_uget_borrowed(v_keys_1163_, v_i_1167_);
v___x_1171_ = lean_string_dec_eq(v_k_1165_, v_key_1170_);
if (v___x_1171_ == 0)
{
size_t v___x_1172_; size_t v___x_1173_; 
v___x_1172_ = ((size_t)1ULL);
v___x_1173_ = lean_usize_add(v_i_1167_, v___x_1172_);
v_i_1167_ = v___x_1173_;
goto _start;
}
else
{
lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1175_ = lean_array_uget_borrowed(v_vals_1164_, v_i_1167_);
lean_inc(v___x_1175_);
v___x_1176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1176_, 0, v___x_1175_);
return v___x_1176_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1177_, lean_object* v_vals_1178_, lean_object* v_k_1179_, lean_object* v_miss_1180_, lean_object* v_i_1181_){
_start:
{
size_t v_i_boxed_1182_; lean_object* v_res_1183_; 
v_i_boxed_1182_ = lean_unbox_usize(v_i_1181_);
lean_dec(v_i_1181_);
v_res_1183_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1___redArg(v_keys_1177_, v_vals_1178_, v_k_1179_, v_miss_1180_, v_i_boxed_1182_);
lean_dec(v_miss_1180_);
lean_dec_ref(v_k_1179_);
lean_dec_ref(v_vals_1178_);
lean_dec_ref(v_keys_1177_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0___redArg(lean_object* v_x_1184_, size_t v_x_1185_, lean_object* v_x_1186_){
_start:
{
if (lean_ptr_tag(v_x_1184_) == 0)
{
lean_object* v_es_1187_; lean_object* v___x_1188_; size_t v___x_1189_; size_t v___x_1190_; lean_object* v_j_1191_; lean_object* v___x_1192_; 
v_es_1187_ = lean_ctor_get(v_x_1184_, 0);
v___x_1188_ = lean_box(2);
v___x_1189_ = ((size_t)31ULL);
v___x_1190_ = lean_usize_land(v_x_1185_, v___x_1189_);
v_j_1191_ = lean_usize_to_nat(v___x_1190_);
v___x_1192_ = lean_array_get_borrowed(v___x_1188_, v_es_1187_, v_j_1191_);
lean_dec(v_j_1191_);
switch(lean_obj_tag(v___x_1192_))
{
case 0:
{
lean_object* v_key_1193_; lean_object* v_val_1194_; uint8_t v___x_1195_; 
v_key_1193_ = lean_ctor_get(v___x_1192_, 0);
v_val_1194_ = lean_ctor_get(v___x_1192_, 1);
v___x_1195_ = lean_string_dec_eq(v_x_1186_, v_key_1193_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; 
v___x_1196_ = lean_box(0);
return v___x_1196_;
}
else
{
lean_object* v___x_1197_; 
lean_inc(v_val_1194_);
v___x_1197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1197_, 0, v_val_1194_);
return v___x_1197_;
}
}
case 1:
{
lean_object* v_node_1198_; size_t v___x_1199_; size_t v___x_1200_; 
v_node_1198_ = lean_ctor_get(v___x_1192_, 0);
v___x_1199_ = ((size_t)5ULL);
v___x_1200_ = lean_usize_shift_right(v_x_1185_, v___x_1199_);
v_x_1184_ = v_node_1198_;
v_x_1185_ = v___x_1200_;
goto _start;
}
case 2:
{
lean_object* v___x_1202_; 
v___x_1202_ = lean_box(0);
return v___x_1202_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1203_; lean_object* v_vs_1204_; lean_object* v___x_1205_; size_t v_i_1206_; lean_object* v___x_1207_; 
v_ks_1203_ = lean_ctor_get(v_x_1184_, 0);
v_vs_1204_ = lean_ctor_get(v_x_1184_, 1);
v___x_1205_ = lean_box(0);
v_i_1206_ = ((size_t)0ULL);
v___x_1207_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1___redArg(v_ks_1203_, v_vs_1204_, v_x_1186_, v___x_1205_, v_i_1206_);
return v___x_1207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0___redArg___boxed(lean_object* v_x_1208_, lean_object* v_x_1209_, lean_object* v_x_1210_){
_start:
{
size_t v_x_289__boxed_1211_; lean_object* v_res_1212_; 
v_x_289__boxed_1211_ = lean_unbox_usize(v_x_1209_);
lean_dec(v_x_1209_);
v_res_1212_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0___redArg(v_x_1208_, v_x_289__boxed_1211_, v_x_1210_);
lean_dec_ref(v_x_1210_);
lean_dec_ref(v_x_1208_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___redArg(lean_object* v_x_1213_, lean_object* v_x_1214_){
_start:
{
uint64_t v___x_1215_; size_t v___x_1216_; lean_object* v___x_1217_; 
v___x_1215_ = lean_string_hash(v_x_1214_);
v___x_1216_ = lean_uint64_to_usize(v___x_1215_);
v___x_1217_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0___redArg(v_x_1213_, v___x_1216_, v_x_1214_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___redArg___boxed(lean_object* v_x_1218_, lean_object* v_x_1219_){
_start:
{
lean_object* v_res_1220_; 
v_res_1220_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___redArg(v_x_1218_, v_x_1219_);
lean_dec_ref(v_x_1219_);
lean_dec_ref(v_x_1218_);
return v_res_1220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_lookupLspRequestHandler(lean_object* v_method_1221_){
_start:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; uint8_t v_tag_1226_; 
v___x_1223_ = l_Lean_Server_requestHandlers;
v___x_1224_ = lean_st_ref_get(v___x_1223_);
v___x_1225_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___redArg(v___x_1224_, v_method_1221_);
lean_dec(v___x_1224_);
v_tag_1226_ = 0;
struct lean_results_1 _res = {v___x_1225_, v_tag_1226_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_lookupLspRequestHandler___boxed(lean_object* v_method_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_res_1229_; 
{
struct lean_results_1 _res = l_Lean_Server_lookupLspRequestHandler(v_method_1227_);
v_res_1229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1229_, 0, _res.v0);
}
lean_dec_ref(v_method_1227_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0(lean_object* v_00_u03b2_1230_, lean_object* v_x_1231_, lean_object* v_x_1232_){
_start:
{
lean_object* v___x_1233_; 
v___x_1233_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___redArg(v_x_1231_, v_x_1232_);
return v___x_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___boxed(lean_object* v_00_u03b2_1234_, lean_object* v_x_1235_, lean_object* v_x_1236_){
_start:
{
lean_object* v_res_1237_; 
v_res_1237_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0(v_00_u03b2_1234_, v_x_1235_, v_x_1236_);
lean_dec_ref(v_x_1236_);
lean_dec_ref(v_x_1235_);
return v_res_1237_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0(lean_object* v_00_u03b2_1238_, lean_object* v_x_1239_, size_t v_x_1240_, lean_object* v_x_1241_){
_start:
{
lean_object* v___x_1242_; 
v___x_1242_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0___redArg(v_x_1239_, v_x_1240_, v_x_1241_);
return v___x_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1243_, lean_object* v_x_1244_, lean_object* v_x_1245_, lean_object* v_x_1246_){
_start:
{
size_t v_x_368__boxed_1247_; lean_object* v_res_1248_; 
v_x_368__boxed_1247_ = lean_unbox_usize(v_x_1245_);
lean_dec(v_x_1245_);
v_res_1248_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0(v_00_u03b2_1243_, v_x_1244_, v_x_368__boxed_1247_, v_x_1246_);
lean_dec_ref(v_x_1246_);
lean_dec_ref(v_x_1244_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1249_, lean_object* v_keys_1250_, lean_object* v_vals_1251_, lean_object* v_heq_1252_, lean_object* v_k_1253_, lean_object* v_miss_1254_, size_t v_i_1255_){
_start:
{
lean_object* v___x_1256_; 
v___x_1256_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1___redArg(v_keys_1250_, v_vals_1251_, v_k_1253_, v_miss_1254_, v_i_1255_);
return v___x_1256_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1257_, lean_object* v_keys_1258_, lean_object* v_vals_1259_, lean_object* v_heq_1260_, lean_object* v_k_1261_, lean_object* v_miss_1262_, lean_object* v_i_1263_){
_start:
{
size_t v_i_boxed_1264_; lean_object* v_res_1265_; 
v_i_boxed_1264_ = lean_unbox_usize(v_i_1263_);
lean_dec(v_i_1263_);
v_res_1265_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0_spec__0_spec__1(v_00_u03b2_1257_, v_keys_1258_, v_vals_1259_, v_heq_1260_, v_k_1261_, v_miss_1262_, v_i_boxed_1264_);
lean_dec(v_miss_1262_);
lean_dec_ref(v_k_1261_);
lean_dec_ref(v_vals_1259_);
lean_dec_ref(v_keys_1258_);
return v_res_1265_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainLspRequestHandler___redArg___lam__0(lean_object* v_inst_1269_, lean_object* v_method_1270_, lean_object* v_x_1271_){
_start:
{
lean_object* v_response_1273_; 
if (lean_ptr_tag(v_x_1271_) == 0)
{
lean_object* v_a_1285_; uint8_t v_tag_1286_; 
lean_dec_ref(v_inst_1269_);
v_a_1285_ = lean_ctor_get(v_x_1271_, 0);
lean_inc(v_a_1285_);
lean_dec_ref_known(v_x_1271_, 1);
v_tag_1286_ = 0;
struct lean_results_1 _res = {v_a_1285_, v_tag_1286_};
return _res;
}
else
{
lean_object* v_a_1287_; lean_object* v_response_x3f_1288_; 
v_a_1287_ = lean_ctor_get(v_x_1271_, 0);
lean_inc(v_a_1287_);
lean_dec_ref_known(v_x_1271_, 1);
v_response_x3f_1288_ = lean_ctor_get(v_a_1287_, 0);
if (!lean_is_scalar(v_response_x3f_1288_))
{
lean_object* v_val_1299_; 
lean_inc_ref(v_response_x3f_1288_);
lean_dec(v_a_1287_);
v_val_1299_ = lean_ctor_get(v_response_x3f_1288_, 0);
lean_inc(v_val_1299_);
lean_dec_ref_known(v_response_x3f_1288_, 1);
v_response_1273_ = v_val_1299_;
goto v___jp_1272_;
}
else
{
lean_object* v_serialized_1289_; lean_object* v___y_1290_; uint8_t v___y_1291_; 
v_serialized_1289_ = lean_ctor_get(v_a_1287_, 1);
lean_inc_ref(v_serialized_1289_);
lean_dec(v_a_1287_);
{
struct lean_results_1 _res = l_Lean_Json_parse(v_serialized_1289_);
v___y_1290_ = _res.v0;
v___y_1291_ = _res.v1;
}
if (v___y_1291_ == 0)
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; uint8_t v_tag_1298_; 
lean_dec_ref(v_inst_1269_);
v___x_1292_ = ((lean_object*)(l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__2));
v___x_1293_ = lean_string_append(v___x_1292_, v_method_1270_);
v___x_1294_ = ((lean_object*)(l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__1));
v___x_1295_ = lean_string_append(v___x_1293_, v___x_1294_);
v___x_1296_ = lean_string_append(v___x_1295_, v___y_1290_);
lean_dec(v___y_1290_);
v___x_1297_ = l_Lean_Server_RequestError_internalError(v___x_1296_);
v_tag_1298_ = 0;
struct lean_results_1 _res = {v___x_1297_, v_tag_1298_};
return _res;
}
else
{
v_response_1273_ = v___y_1290_;
goto v___jp_1272_;
}
}
}
v___jp_1272_:
{
lean_object* v___x_1274_; 
v___x_1274_ = lean_apply_1(v_inst_1269_, v_response_1273_);
if (lean_ptr_tag(v___x_1274_) == 0)
{
lean_object* v_a_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; uint8_t v_tag_1282_; 
v_a_1275_ = lean_ctor_get(v___x_1274_, 0);
lean_inc(v_a_1275_);
lean_dec_ref_known(v___x_1274_, 1);
v___x_1276_ = ((lean_object*)(l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__0));
v___x_1277_ = lean_string_append(v___x_1276_, v_method_1270_);
v___x_1278_ = ((lean_object*)(l_Lean_Server_chainLspRequestHandler___redArg___lam__0___closed__1));
v___x_1279_ = lean_string_append(v___x_1277_, v___x_1278_);
v___x_1280_ = lean_string_append(v___x_1279_, v_a_1275_);
lean_dec(v_a_1275_);
v___x_1281_ = l_Lean_Server_RequestError_internalError(v___x_1280_);
v_tag_1282_ = 0;
struct lean_results_1 _res = {v___x_1281_, v_tag_1282_};
return _res;
}
else
{
lean_object* v_a_1283_; uint8_t v_tag_1284_; 
v_a_1283_ = lean_ctor_get(v___x_1274_, 0);
lean_inc(v_a_1283_);
lean_dec_ref_known(v___x_1274_, 1);
v_tag_1284_ = 1;
struct lean_results_1 _res = {v_a_1283_, v_tag_1284_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__0___boxed(lean_object* v_inst_1300_, lean_object* v_method_1301_, lean_object* v_x_1302_){
_start:
{
lean_object* v_res_1303_; 
{
struct lean_results_1 _res = l_Lean_Server_chainLspRequestHandler___redArg___lam__0(v_inst_1300_, v_method_1301_, v_x_1302_);
v_res_1303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1303_, 0, _res.v0);
}
lean_dec_ref(v_method_1301_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__1(lean_object* v_inst_1304_, uint8_t v_val_1305_, lean_object* v_r_1306_){
_start:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1307_ = lean_apply_1(v_inst_1304_, v_r_1306_);
lean_inc(v___x_1307_);
v___x_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1308_, 0, v___x_1307_);
v___x_1309_ = l_Lean_Json_compress(v___x_1307_);
v___x_1310_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1310_, 0, v___x_1308_);
lean_ctor_set(v___x_1310_, 1, v___x_1309_);
lean_ctor_set_uint8(v___x_1310_, sizeof(void*)*2, v_val_1305_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__1___boxed(lean_object* v_inst_1311_, lean_object* v_val_1312_, lean_object* v_r_1313_){
_start:
{
uint8_t v_val_1985__boxed_1314_; lean_object* v_res_1315_; 
v_val_1985__boxed_1314_ = lean_unbox(v_val_1312_);
v_res_1315_ = l_Lean_Server_chainLspRequestHandler___redArg___lam__1(v_inst_1311_, v_val_1985__boxed_1314_, v_r_1313_);
return v_res_1315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainLspRequestHandler___redArg___lam__2(lean_object* v_val_1316_, lean_object* v___f_1317_, lean_object* v_inst_1318_, lean_object* v_handler_1319_, lean_object* v___f_1320_, lean_object* v_j_1321_, lean_object* v___y_1322_){
_start:
{
lean_object* v_handle_1324_; lean_object* v___x_1325_; 
v_handle_1324_ = lean_ctor_get(v_val_1316_, 1);
lean_inc_ref(v_handle_1324_);
lean_dec_ref(v_val_1316_);
lean_inc_ref(v___y_1322_);
lean_inc(v_j_1321_);
v___x_1325_ = lean_apply_3(v_handle_1324_, v_j_1321_, v___y_1322_, lean_box(0));
if (lean_ptr_tag(v___x_1325_) == 0)
{
lean_object* v_a_1326_; lean_object* v___x_1327_; lean_object* v___y_1328_; uint8_t v___y_1329_; 
v_a_1326_ = lean_ctor_get(v___x_1325_, 0);
lean_inc(v_a_1326_);
lean_dec_ref_known(v___x_1325_, 1);
v___x_1327_ = l_Lean_Server_ServerTask_mapCheap___redArg(v___f_1317_, v_a_1326_);
{
struct lean_results_1 _res = l_Lean_Server_RequestM_parseRequestParams___redArg(v_inst_1318_, v_j_1321_);
v___y_1328_ = _res.v0;
v___y_1329_ = _res.v1;
}
if (v___y_1329_ == 0)
{
lean_object* v___x_1330_; 
lean_inc_ref(v___y_1322_);
v___x_1330_ = lean_apply_4(v_handler_1319_, v___y_1328_, v___x_1327_, v___y_1322_, lean_box(0));
if (lean_ptr_tag(v___x_1330_) == 0)
{
lean_object* v_a_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; uint8_t v_tag_1334_; 
v_a_1331_ = lean_ctor_get(v___x_1330_, 0);
lean_inc(v_a_1331_);
lean_dec_ref_known(v___x_1330_, 1);
v___x_1332_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_1332_, 0, lean_box(0));
lean_closure_set(v___x_1332_, 1, lean_box(0));
lean_closure_set(v___x_1332_, 2, lean_box(0));
lean_closure_set(v___x_1332_, 3, v___f_1320_);
v___x_1333_ = l_Lean_Server_ServerTask_mapCheap___redArg(v___x_1332_, v_a_1331_);
v_tag_1334_ = 0;
struct lean_results_1 _res = {v___x_1333_, v_tag_1334_};
return _res;
}
else
{
lean_object* v_a_1335_; uint8_t v_tag_1336_; 
lean_dec_ref(v___f_1320_);
v_a_1335_ = lean_ctor_get(v___x_1330_, 0);
lean_inc(v_a_1335_);
lean_dec_ref_known(v___x_1330_, 1);
v_tag_1336_ = 1;
struct lean_results_1 _res = {v_a_1335_, v_tag_1336_};
return _res;
}
}
else
{
uint8_t v_tag_1337_; 
lean_dec_ref(v___x_1327_);
lean_dec_ref(v___f_1320_);
lean_dec_ref(v_handler_1319_);
v_tag_1337_ = 1;
struct lean_results_1 _res = {v___y_1328_, v_tag_1337_};
return _res;
}
}
else
{
lean_dec(v_j_1321_);
lean_dec_ref(v___f_1320_);
lean_dec_ref(v_handler_1319_);
lean_dec_ref(v_inst_1318_);
lean_dec_ref(v___f_1317_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1325_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1325_);
lean_dec_ref(v___x_1325_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___lam__2___boxed(lean_object* v_val_1338_, lean_object* v___f_1339_, lean_object* v_inst_1340_, lean_object* v_handler_1341_, lean_object* v___f_1342_, lean_object* v_j_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
lean_object* v_res_1346_; 
{
struct lean_results_1 _res = l_Lean_Server_chainLspRequestHandler___redArg___lam__2(v_val_1338_, v___f_1339_, v_inst_1340_, v_handler_1341_, v___f_1342_, v_j_1343_, v___y_1344_);
v_res_1346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1346_, 0, _res.v0);
}
lean_dec_ref(v___y_1344_);
return v_res_1346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainLspRequestHandler___redArg(lean_object* v_method_1349_, lean_object* v_inst_1350_, lean_object* v_inst_1351_, lean_object* v_inst_1352_, lean_object* v_handler_1353_){
_start:
{
lean_object* v___f_1355_; lean_object* v___f_1356_; lean_object* v___x_1357_; uint8_t v___x_1358_; 
lean_inc_ref(v_method_1349_);
v___f_1355_ = lean_alloc_closure((void*)(l_Lean_Server_chainLspRequestHandler___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1355_, 0, v_inst_1351_);
lean_closure_set(v___f_1355_, 1, v_method_1349_);
v___f_1356_ = lean_obj_once(&l_Lean_Server_registerLspRequestHandler___redArg___closed__0, &l_Lean_Server_registerLspRequestHandler___redArg___closed__0_once, _init_l_Lean_Server_registerLspRequestHandler___redArg___closed__0);
v___x_1357_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__1));
v___x_1358_ = l_Lean_initializing();
if (v___x_1358_ == 0)
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; uint8_t v_tag_1364_; 
lean_dec_ref(v___f_1355_);
lean_dec_ref(v_handler_1353_);
lean_dec_ref(v_inst_1352_);
lean_dec_ref(v_inst_1350_);
v___x_1359_ = ((lean_object*)(l_Lean_Server_chainLspRequestHandler___redArg___closed__0));
v___x_1360_ = lean_string_append(v___x_1359_, v_method_1349_);
lean_dec_ref(v_method_1349_);
v___x_1361_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__3));
v___x_1362_ = lean_string_append(v___x_1360_, v___x_1361_);
v___x_1363_ = lean_mk_io_user_error(v___x_1362_);
v_tag_1364_ = 1;
struct lean_results_1 _res = {v___x_1363_, v_tag_1364_};
return _res;
}
else
{
lean_object* v___x_1365_; lean_object* v___f_1366_; lean_object* v___y_1367_; uint8_t v___y_1368_; 
v___x_1365_ = lean_box(v___x_1358_);
v___f_1366_ = lean_alloc_closure((void*)(l_Lean_Server_chainLspRequestHandler___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1366_, 0, v_inst_1352_);
lean_closure_set(v___f_1366_, 1, v___x_1365_);
{
struct lean_results_1 _res = l_Lean_Server_lookupLspRequestHandler(v_method_1349_);
v___y_1367_ = _res.v0;
v___y_1368_ = _res.v1;
}
if (lean_obj_tag(v___y_1367_) == 1)
{
lean_object* v_val_1369_; lean_object* v___f_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v_fileSource_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1383_; 
v_val_1369_ = lean_ctor_get(v___y_1367_, 0);
lean_inc_n(v_val_1369_, 2);
lean_dec_ref_known(v___y_1367_, 1);
v___f_1370_ = lean_alloc_closure((void*)(l_Lean_Server_chainLspRequestHandler___redArg___lam__2___boxed), 8, 5);
lean_closure_set(v___f_1370_, 0, v_val_1369_);
lean_closure_set(v___f_1370_, 1, v___f_1355_);
lean_closure_set(v___f_1370_, 2, v_inst_1350_);
lean_closure_set(v___f_1370_, 3, v_handler_1353_);
lean_closure_set(v___f_1370_, 4, v___f_1366_);
v___x_1371_ = l_Lean_Server_requestHandlers;
v___x_1372_ = lean_st_ref_take(v___x_1371_);
v_fileSource_1373_ = lean_ctor_get(v_val_1369_, 0);
v_isSharedCheck_1383_ = !lean_is_exclusive(v_val_1369_);
if (v_isSharedCheck_1383_ == 0)
{
lean_object* v_unused_1384_; 
v_unused_1384_ = lean_ctor_get(v_val_1369_, 1);
lean_dec(v_unused_1384_);
v___x_1375_ = v_val_1369_;
v_isShared_1376_ = v_isSharedCheck_1383_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_fileSource_1373_);
lean_dec(v_val_1369_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1383_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1378_; 
if (v_isShared_1376_ == 0)
{
lean_ctor_set(v___x_1375_, 1, v___f_1370_);
v___x_1378_ = v___x_1375_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v_fileSource_1373_);
lean_ctor_set(v_reuseFailAlloc_1382_, 1, v___f_1370_);
v___x_1378_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; uint8_t v_tag_1381_; 
v___x_1379_ = l_Lean_PersistentHashMap_insert___redArg(v___f_1356_, v___x_1357_, v___x_1372_, v_method_1349_, v___x_1378_);
v___x_1380_ = lean_st_ref_put(v___x_1371_, v___x_1379_);
v_tag_1381_ = 0;
struct lean_results_1 _res = {v___x_1380_, v_tag_1381_};
return _res;
}
}
}
else
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v_tag_1390_; 
lean_dec(v___y_1367_);
lean_dec_ref(v___f_1366_);
lean_dec_ref(v___f_1355_);
lean_dec_ref(v_handler_1353_);
lean_dec_ref(v_inst_1350_);
v___x_1385_ = ((lean_object*)(l_Lean_Server_chainLspRequestHandler___redArg___closed__0));
v___x_1386_ = lean_string_append(v___x_1385_, v_method_1349_);
lean_dec_ref(v_method_1349_);
v___x_1387_ = ((lean_object*)(l_Lean_Server_chainLspRequestHandler___redArg___closed__1));
v___x_1388_ = lean_string_append(v___x_1386_, v___x_1387_);
v___x_1389_ = lean_mk_io_user_error(v___x_1388_);
v_tag_1390_ = 1;
struct lean_results_1 _res = {v___x_1389_, v_tag_1390_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___redArg___boxed(lean_object* v_method_1391_, lean_object* v_inst_1392_, lean_object* v_inst_1393_, lean_object* v_inst_1394_, lean_object* v_handler_1395_, lean_object* v_a_1396_){
_start:
{
lean_object* v_res_1397_; 
{
struct lean_results_1 _res = l_Lean_Server_chainLspRequestHandler___redArg(v_method_1391_, v_inst_1392_, v_inst_1393_, v_inst_1394_, v_handler_1395_);
v_res_1397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1397_, 0, _res.v0);
}
return v_res_1397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainLspRequestHandler(lean_object* v_method_1398_, lean_object* v_paramType_1399_, lean_object* v_inst_1400_, lean_object* v_respType_1401_, lean_object* v_inst_1402_, lean_object* v_inst_1403_, lean_object* v_handler_1404_){
_start:
{
return l_Lean_Server_chainLspRequestHandler___redArg(v_method_1398_, v_inst_1400_, v_inst_1402_, v_inst_1403_, v_handler_1404_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainLspRequestHandler___boxed(lean_object* v_method_1408_, lean_object* v_paramType_1409_, lean_object* v_inst_1410_, lean_object* v_respType_1411_, lean_object* v_inst_1412_, lean_object* v_inst_1413_, lean_object* v_handler_1414_, lean_object* v_a_1415_){
_start:
{
lean_object* v_res_1416_; 
{
struct lean_results_1 _res = l_Lean_Server_chainLspRequestHandler(v_method_1408_, v_paramType_1409_, v_inst_1410_, v_respType_1411_, v_inst_1412_, v_inst_1413_, v_handler_1414_);
v_res_1416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1416_, 0, _res.v0);
}
return v_res_1416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorIdx___impl(lean_object* v_x_1417_){
_start:
{
lean_object* v___x_1418_; 
v___x_1418_ = lean_obj_tag_nat(v_x_1417_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorIdx___impl___boxed(lean_object* v_x_1419_){
_start:
{
lean_object* v_res_1420_; 
v_res_1420_ = l_Lean_Server_RequestHandlerCompleteness_ctorIdx___impl(v_x_1419_);
lean_dec(v_x_1419_);
return v_res_1420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorElim___redArg(lean_object* v_t_1421_, lean_object* v_k_1422_){
_start:
{
if (!lean_is_scalar(v_t_1421_))
{
lean_object* v_refreshMethod_1423_; lean_object* v_refreshIntervalMs_1424_; lean_object* v___x_1425_; 
v_refreshMethod_1423_ = lean_ctor_get(v_t_1421_, 0);
lean_inc_ref(v_refreshMethod_1423_);
v_refreshIntervalMs_1424_ = lean_ctor_get(v_t_1421_, 1);
lean_inc(v_refreshIntervalMs_1424_);
lean_dec_ref_known(v_t_1421_, 2);
v___x_1425_ = lean_apply_2(v_k_1422_, v_refreshMethod_1423_, v_refreshIntervalMs_1424_);
return v___x_1425_;
}
else
{
return v_k_1422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorElim(lean_object* v_motive_1426_, lean_object* v_ctorIdx_1427_, lean_object* v_t_1428_, lean_object* v_h_1429_, lean_object* v_k_1430_){
_start:
{
lean_object* v___x_1431_; 
v___x_1431_ = l_Lean_Server_RequestHandlerCompleteness_ctorElim___redArg(v_t_1428_, v_k_1430_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_ctorElim___boxed(lean_object* v_motive_1432_, lean_object* v_ctorIdx_1433_, lean_object* v_t_1434_, lean_object* v_h_1435_, lean_object* v_k_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_Lean_Server_RequestHandlerCompleteness_ctorElim(v_motive_1432_, v_ctorIdx_1433_, v_t_1434_, v_h_1435_, v_k_1436_);
lean_dec(v_ctorIdx_1433_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_complete_elim___redArg(lean_object* v_t_1438_, lean_object* v_complete_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Lean_Server_RequestHandlerCompleteness_ctorElim___redArg(v_t_1438_, v_complete_1439_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_complete_elim(lean_object* v_motive_1441_, lean_object* v_t_1442_, lean_object* v_h_1443_, lean_object* v_complete_1444_){
_start:
{
lean_object* v___x_1445_; 
v___x_1445_ = l_Lean_Server_RequestHandlerCompleteness_ctorElim___redArg(v_t_1442_, v_complete_1444_);
return v___x_1445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_partial_elim___redArg(lean_object* v_t_1446_, lean_object* v_partial_1447_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Lean_Server_RequestHandlerCompleteness_ctorElim___redArg(v_t_1446_, v_partial_1447_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestHandlerCompleteness_partial_elim(lean_object* v_motive_1449_, lean_object* v_t_1450_, lean_object* v_h_1451_, lean_object* v_partial_1452_){
_start:
{
lean_object* v___x_1453_; 
v___x_1453_ = l_Lean_Server_RequestHandlerCompleteness_ctorElim___redArg(v_t_1450_, v_partial_1452_);
return v___x_1453_;
}
}
static lean_object* _init_l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1454_ = lean_obj_once(&l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_, &l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2__once, _init_l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2_);
v___x_1455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; uint8_t v_tag_1459_; 
v___x_1457_ = lean_obj_once(&l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2_, &l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2__once, _init_l___private_Lean_Server_Requests_0__Lean_Server_initFn___closed__0_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2_);
v___x_1458_ = lean_st_mk_ref(v___x_1457_);
v_tag_1459_ = 0;
struct lean_results_1 _res = {v___x_1458_, v_tag_1459_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2____boxed(lean_object* v_a_1460_){
_start:
{
lean_object* v_res_1461_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2_();
v_res_1461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1461_, 0, _res.v0);
}
return v_res_1461_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg(lean_object* v_method_1463_, lean_object* v_state_1464_, lean_object* v_inst_1465_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_state_1464_, v_inst_1465_);
if (lean_obj_tag(v___x_1467_) == 1)
{
lean_object* v_val_1468_; uint8_t v_tag_1469_; 
v_val_1468_ = lean_ctor_get(v___x_1467_, 0);
lean_inc(v_val_1468_);
lean_dec_ref_known(v___x_1467_, 1);
v_tag_1469_ = 0;
struct lean_results_1 _res = {v_val_1468_, v_tag_1469_};
return _res;
}
else
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v_tag_1473_; 
lean_dec(v___x_1467_);
v___x_1470_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg___closed__0));
v___x_1471_ = lean_string_append(v___x_1470_, v_method_1463_);
v___x_1472_ = l_Lean_Server_RequestError_internalError(v___x_1471_);
v_tag_1473_ = 1;
struct lean_results_1 _res = {v___x_1472_, v_tag_1473_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg___boxed(lean_object* v_method_1474_, lean_object* v_state_1475_, lean_object* v_inst_1476_, lean_object* v_a_1477_){
_start:
{
lean_object* v_res_1478_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg(v_method_1474_, v_state_1475_, v_inst_1476_);
v_res_1478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1478_, 0, _res.v0);
}
lean_dec(v_inst_1476_);
lean_dec(v_state_1475_);
lean_dec_ref(v_method_1474_);
return v_res_1478_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_getState_x21(lean_object* v_method_1479_, lean_object* v_state_1480_, lean_object* v_stateType_1481_, lean_object* v_inst_1482_, lean_object* v_a_1483_){
_start:
{
return l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg(v_method_1479_, v_state_1480_, v_inst_1482_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___boxed(lean_object* v_method_1487_, lean_object* v_state_1488_, lean_object* v_stateType_1489_, lean_object* v_inst_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_){
_start:
{
lean_object* v_res_1493_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getState_x21(v_method_1487_, v_state_1488_, v_stateType_1489_, v_inst_1490_, v_a_1491_);
v_res_1493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1493_, 0, _res.v0);
}
lean_dec_ref(v_a_1491_);
lean_dec(v_inst_1490_);
lean_dec(v_state_1488_);
lean_dec_ref(v_method_1487_);
return v_res_1493_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21___redArg(lean_object* v_method_1494_, lean_object* v_state_1495_, lean_object* v_inst_1496_){
_start:
{
lean_object* v___x_1498_; 
v___x_1498_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_state_1495_, v_inst_1496_);
if (lean_obj_tag(v___x_1498_) == 1)
{
lean_object* v_val_1499_; uint8_t v_tag_1500_; 
v_val_1499_ = lean_ctor_get(v___x_1498_, 0);
lean_inc(v_val_1499_);
lean_dec_ref_known(v___x_1498_, 1);
v_tag_1500_ = 0;
struct lean_results_1 _res = {v_val_1499_, v_tag_1500_};
return _res;
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; uint8_t v_tag_1504_; 
lean_dec(v___x_1498_);
v___x_1501_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg___closed__0));
v___x_1502_ = lean_string_append(v___x_1501_, v_method_1494_);
v___x_1503_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1503_, 0, v___x_1502_);
v_tag_1504_ = 1;
struct lean_results_1 _res = {v___x_1503_, v_tag_1504_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21___redArg___boxed(lean_object* v_method_1505_, lean_object* v_state_1506_, lean_object* v_inst_1507_, lean_object* v_a_1508_){
_start:
{
lean_object* v_res_1509_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21___redArg(v_method_1505_, v_state_1506_, v_inst_1507_);
v_res_1509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1509_, 0, _res.v0);
}
lean_dec(v_inst_1507_);
lean_dec(v_state_1506_);
lean_dec_ref(v_method_1505_);
return v_res_1509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21(lean_object* v_method_1510_, lean_object* v_state_1511_, lean_object* v_stateType_1512_, lean_object* v_inst_1513_){
_start:
{
return l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21___redArg(v_method_1510_, v_state_1511_, v_inst_1513_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21___boxed(lean_object* v_method_1517_, lean_object* v_state_1518_, lean_object* v_stateType_1519_, lean_object* v_inst_1520_, lean_object* v_a_1521_){
_start:
{
lean_object* v_res_1522_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21(v_method_1517_, v_state_1518_, v_stateType_1519_, v_inst_1520_);
v_res_1522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1522_, 0, _res.v0);
}
lean_dec(v_inst_1520_);
lean_dec(v_state_1518_);
lean_dec_ref(v_method_1517_);
return v_res_1522_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__1(lean_object* v_inst_1523_, lean_object* v_method_1524_, lean_object* v_inst_1525_, lean_object* v_handler_1526_, lean_object* v_inst_1527_, lean_object* v_param_1528_, lean_object* v_state_1529_, lean_object* v___y_1530_){
_start:
{
lean_object* v___y_1532_; uint8_t v___y_1533_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_parseRequestParams___redArg(v_inst_1523_, v_param_1528_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
if (v___y_1533_ == 0)
{
lean_object* v___y_1534_; uint8_t v___y_1535_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg(v_method_1524_, v_state_1529_, v_inst_1525_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
if (v___y_1535_ == 0)
{
lean_object* v___x_1536_; 
lean_inc_ref(v___y_1530_);
v___x_1536_ = lean_apply_4(v_handler_1526_, v___y_1532_, v___y_1534_, v___y_1530_, lean_box(0));
if (lean_ptr_tag(v___x_1536_) == 0)
{
lean_object* v_a_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1560_; 
v_a_1537_ = lean_ctor_get(v___x_1536_, 0);
v_isSharedCheck_1560_ = !lean_is_exclusive(v___x_1536_);
if (v_isSharedCheck_1560_ == 0)
{
v___x_1539_ = v___x_1536_;
v_isShared_1540_ = v_isSharedCheck_1560_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_a_1537_);
lean_dec(v___x_1536_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1560_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v_fst_1541_; lean_object* v_snd_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1559_; 
v_fst_1541_ = lean_ctor_get(v_a_1537_, 0);
v_snd_1542_ = lean_ctor_get(v_a_1537_, 1);
v_isSharedCheck_1559_ = !lean_is_exclusive(v_a_1537_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1544_ = v_a_1537_;
v_isShared_1545_ = v_isSharedCheck_1559_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_snd_1542_);
lean_inc(v_fst_1541_);
lean_dec(v_a_1537_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1559_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v_response_1546_; uint8_t v_isComplete_1547_; lean_object* v___x_1548_; lean_object* v___x_1550_; 
v_response_1546_ = lean_ctor_get(v_fst_1541_, 0);
lean_inc(v_response_1546_);
v_isComplete_1547_ = lean_ctor_get_uint8(v_fst_1541_, sizeof(void*)*1);
lean_dec(v_fst_1541_);
v___x_1548_ = lean_apply_1(v_inst_1527_, v_response_1546_);
lean_inc(v___x_1548_);
if (v_isShared_1540_ == 0)
{
lean_ctor_set_tag(v___x_1539_, 1);
lean_ctor_set(v___x_1539_, 0, v___x_1548_);
v___x_1550_ = v___x_1539_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v___x_1548_);
v___x_1550_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1554_; 
v___x_1551_ = l_Lean_Json_compress(v___x_1548_);
v___x_1552_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1552_, 0, v___x_1550_);
lean_ctor_set(v___x_1552_, 1, v___x_1551_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*2, v_isComplete_1547_);
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 0, v_inst_1525_);
v___x_1554_ = v___x_1544_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_inst_1525_);
lean_ctor_set(v_reuseFailAlloc_1557_, 1, v_snd_1542_);
v___x_1554_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
lean_object* v___x_1555_; uint8_t v_tag_1556_; 
v___x_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1555_, 0, v___x_1552_);
lean_ctor_set(v___x_1555_, 1, v___x_1554_);
v_tag_1556_ = 0;
struct lean_results_1 _res = {v___x_1555_, v_tag_1556_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1561_; uint8_t v_tag_1562_; 
lean_dec_ref(v_inst_1527_);
lean_dec(v_inst_1525_);
v_a_1561_ = lean_ctor_get(v___x_1536_, 0);
lean_inc(v_a_1561_);
lean_dec_ref_known(v___x_1536_, 1);
v_tag_1562_ = 1;
struct lean_results_1 _res = {v_a_1561_, v_tag_1562_};
return _res;
}
}
else
{
uint8_t v_tag_1563_; 
lean_dec(v___y_1532_);
lean_dec_ref(v_inst_1527_);
lean_dec_ref(v_handler_1526_);
lean_dec(v_inst_1525_);
v_tag_1563_ = 1;
struct lean_results_1 _res = {v___y_1534_, v_tag_1563_};
return _res;
}
}
else
{
uint8_t v_tag_1564_; 
lean_dec_ref(v_inst_1527_);
lean_dec_ref(v_handler_1526_);
lean_dec(v_inst_1525_);
v_tag_1564_ = 1;
struct lean_results_1 _res = {v___y_1532_, v_tag_1564_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__1___boxed(lean_object* v_inst_1565_, lean_object* v_method_1566_, lean_object* v_inst_1567_, lean_object* v_handler_1568_, lean_object* v_inst_1569_, lean_object* v_param_1570_, lean_object* v_state_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
lean_object* v_res_1574_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__1(v_inst_1565_, v_method_1566_, v_inst_1567_, v_handler_1568_, v_inst_1569_, v_param_1570_, v_state_1571_, v___y_1572_);
v_res_1574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1574_, 0, _res.v0);
}
lean_dec_ref(v___y_1572_);
lean_dec(v_state_1571_);
lean_dec_ref(v_method_1566_);
return v_res_1574_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__0(lean_object* v_method_1575_, lean_object* v_inst_1576_, lean_object* v_onDidChange_1577_, lean_object* v_param_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
lean_object* v___y_1582_; uint8_t v___y_1583_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg(v_method_1575_, v___y_1579_, v_inst_1576_);
v___y_1582_ = _res.v0;
v___y_1583_ = _res.v1;
}
if (v___y_1583_ == 0)
{
lean_object* v___x_1584_; 
lean_inc_ref(v___y_1580_);
v___x_1584_ = lean_apply_4(v_onDidChange_1577_, v_param_1578_, v___y_1582_, v___y_1580_, lean_box(0));
if (lean_ptr_tag(v___x_1584_) == 0)
{
lean_object* v_a_1585_; lean_object* v_snd_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1596_; 
v_a_1585_ = lean_ctor_get(v___x_1584_, 0);
lean_inc(v_a_1585_);
lean_dec_ref_known(v___x_1584_, 1);
v_snd_1586_ = lean_ctor_get(v_a_1585_, 1);
v_isSharedCheck_1596_ = !lean_is_exclusive(v_a_1585_);
if (v_isSharedCheck_1596_ == 0)
{
lean_object* v_unused_1597_; 
v_unused_1597_ = lean_ctor_get(v_a_1585_, 0);
lean_dec(v_unused_1597_);
v___x_1588_ = v_a_1585_;
v_isShared_1589_ = v_isSharedCheck_1596_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_snd_1586_);
lean_dec(v_a_1585_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1596_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
lean_object* v___x_1591_; 
if (v_isShared_1589_ == 0)
{
lean_ctor_set(v___x_1588_, 0, v_inst_1576_);
v___x_1591_ = v___x_1588_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_inst_1576_);
lean_ctor_set(v_reuseFailAlloc_1595_, 1, v_snd_1586_);
v___x_1591_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v_tag_1594_; 
v___x_1592_ = lean_box(0);
v___x_1593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1592_);
lean_ctor_set(v___x_1593_, 1, v___x_1591_);
v_tag_1594_ = 0;
struct lean_results_1 _res = {v___x_1593_, v_tag_1594_};
return _res;
}
}
}
else
{
lean_object* v_a_1598_; uint8_t v_tag_1599_; 
lean_dec(v_inst_1576_);
v_a_1598_ = lean_ctor_get(v___x_1584_, 0);
lean_inc(v_a_1598_);
lean_dec_ref_known(v___x_1584_, 1);
v_tag_1599_ = 1;
struct lean_results_1 _res = {v_a_1598_, v_tag_1599_};
return _res;
}
}
else
{
uint8_t v_tag_1600_; 
lean_dec_ref(v_param_1578_);
lean_dec_ref(v_onDidChange_1577_);
lean_dec(v_inst_1576_);
v_tag_1600_ = 1;
struct lean_results_1 _res = {v___y_1582_, v_tag_1600_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__0___boxed(lean_object* v_method_1601_, lean_object* v_inst_1602_, lean_object* v_onDidChange_1603_, lean_object* v_param_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_){
_start:
{
lean_object* v_res_1608_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__0(v_method_1601_, v_inst_1602_, v_onDidChange_1603_, v_param_1604_, v___y_1605_, v___y_1606_);
v_res_1608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1608_, 0, _res.v0);
}
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v_method_1601_);
return v_res_1608_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__2(lean_object* v___x_1609_, lean_object* v_x_1610_){
_start:
{
return v___x_1609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__2___boxed(lean_object* v___x_1611_, lean_object* v_x_1612_){
_start:
{
lean_object* v_res_1613_; 
v_res_1613_ = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__2(v___x_1611_, v_x_1612_);
lean_dec_ref(v_x_1612_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__3(lean_object* v___x_1614_, lean_object* v_x_1615_){
_start:
{
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__3___boxed(lean_object* v___x_1616_, lean_object* v_x_1617_){
_start:
{
lean_object* v_res_1618_; 
v_res_1618_ = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__3(v___x_1616_, v_x_1617_);
lean_dec_ref(v_x_1617_);
return v_res_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__4(lean_object* v_val_1619_, lean_object* v___f_1620_, lean_object* v_param_1621_, lean_object* v_x_1622_, lean_object* v___y_1623_){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1625_ = lean_st_ref_get(v_val_1619_);
lean_inc_ref(v___y_1623_);
v___x_1626_ = lean_apply_4(v___f_1620_, v_param_1621_, v___x_1625_, v___y_1623_, lean_box(0));
if (lean_ptr_tag(v___x_1626_) == 0)
{
lean_object* v_a_1627_; lean_object* v_fst_1628_; lean_object* v_snd_1629_; lean_object* v___x_1630_; uint8_t v_tag_1631_; 
v_a_1627_ = lean_ctor_get(v___x_1626_, 0);
lean_inc(v_a_1627_);
lean_dec_ref_known(v___x_1626_, 1);
v_fst_1628_ = lean_ctor_get(v_a_1627_, 0);
lean_inc(v_fst_1628_);
v_snd_1629_ = lean_ctor_get(v_a_1627_, 1);
lean_inc(v_snd_1629_);
lean_dec(v_a_1627_);
v___x_1630_ = lean_st_ref_swap(v_val_1619_, v_snd_1629_);
lean_dec(v___x_1630_);
v_tag_1631_ = 0;
struct lean_results_1 _res = {v_fst_1628_, v_tag_1631_};
return _res;
}
else
{
lean_object* v_a_1632_; uint8_t v_tag_1633_; 
v_a_1632_ = lean_ctor_get(v___x_1626_, 0);
lean_inc(v_a_1632_);
lean_dec_ref_known(v___x_1626_, 1);
v_tag_1633_ = 1;
struct lean_results_1 _res = {v_a_1632_, v_tag_1633_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__4___boxed(lean_object* v_val_1634_, lean_object* v___f_1635_, lean_object* v_param_1636_, lean_object* v_x_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
lean_object* v_res_1640_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__4(v_val_1634_, v___f_1635_, v_param_1636_, v_x_1637_, v___y_1638_);
v_res_1640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1640_, 0, _res.v0);
}
lean_dec_ref(v___y_1638_);
lean_dec(v_val_1634_);
return v_res_1640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__5(lean_object* v___f_1641_, lean_object* v___f_1642_, lean_object* v_lastTask_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_){
_start:
{
lean_object* v___y_1647_; uint8_t v___y_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; uint8_t v_tag_1651_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapTaskCostly___redArg(v_lastTask_1643_, v___f_1641_, v___y_1645_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
lean_inc(v___y_1647_);
v___x_1649_ = l_Lean_Server_ServerTask_mapCheap___redArg(v___f_1642_, v___y_1647_);
v___x_1650_ = lean_st_ref_swap(v___y_1644_, v___x_1649_);
lean_dec(v___x_1650_);
v_tag_1651_ = 0;
struct lean_results_1 _res = {v___y_1647_, v_tag_1651_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__5___boxed(lean_object* v___f_1652_, lean_object* v___f_1653_, lean_object* v_lastTask_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
lean_object* v_res_1658_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__5(v___f_1652_, v___f_1653_, v_lastTask_1654_, v___y_1655_, v___y_1656_);
v_res_1658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1658_, 0, _res.v0);
}
lean_dec_ref(v___y_1656_);
lean_dec(v___y_1655_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__6(lean_object* v_val_1659_, lean_object* v___f_1660_, lean_object* v___f_1661_, lean_object* v___f_1662_, lean_object* v___x_1663_, lean_object* v___f_1664_, lean_object* v___f_1665_, lean_object* v_val_1666_, lean_object* v_param_1667_, lean_object* v___y_1668_){
_start:
{
lean_object* v___f_1670_; lean_object* v___f_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_5375__overap_1674_; lean_object* v___x_1675_; 
v___f_1670_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__4___boxed), 6, 3);
lean_closure_set(v___f_1670_, 0, v_val_1659_);
lean_closure_set(v___f_1670_, 1, v___f_1660_);
lean_closure_set(v___f_1670_, 2, v_param_1667_);
v___f_1671_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__5___boxed), 6, 2);
lean_closure_set(v___f_1671_, 0, v___f_1670_);
lean_closure_set(v___f_1671_, 1, v___f_1661_);
v___x_1672_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_1672_, 0, lean_box(0));
lean_closure_set(v___x_1672_, 1, lean_box(0));
lean_closure_set(v___x_1672_, 2, lean_box(0));
lean_closure_set(v___x_1672_, 3, v___f_1662_);
lean_inc_ref(v___x_1663_);
v___x_1673_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_1673_, 0, lean_box(0));
lean_closure_set(v___x_1673_, 1, lean_box(0));
lean_closure_set(v___x_1673_, 2, v___x_1663_);
lean_closure_set(v___x_1673_, 3, lean_box(0));
lean_closure_set(v___x_1673_, 4, lean_box(0));
lean_closure_set(v___x_1673_, 5, v___x_1672_);
lean_closure_set(v___x_1673_, 6, v___f_1671_);
v___x_5375__overap_1674_ = l_Std_Mutex_atomically___redArg(v___x_1663_, v___f_1664_, v___f_1665_, v_val_1666_, v___x_1673_);
lean_inc_ref(v___y_1668_);
v___x_1675_ = lean_apply_2(v___x_5375__overap_1674_, v___y_1668_, lean_box(0));
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__6___boxed(lean_object* v_val_1676_, lean_object* v___f_1677_, lean_object* v___f_1678_, lean_object* v___f_1679_, lean_object* v___x_1680_, lean_object* v___f_1681_, lean_object* v___f_1682_, lean_object* v_val_1683_, lean_object* v_param_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_){
_start:
{
lean_object* v_res_1687_; 
v_res_1687_ = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__6(v_val_1676_, v___f_1677_, v___f_1678_, v___f_1679_, v___x_1680_, v___f_1681_, v___f_1682_, v_val_1683_, v_param_1684_, v___y_1685_);
lean_dec_ref(v___y_1685_);
return v_res_1687_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__7(lean_object* v_val_1688_, lean_object* v___f_1689_, lean_object* v_param_1690_, lean_object* v___x_1691_, lean_object* v_x_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1695_ = lean_st_ref_get(v_val_1688_);
lean_inc_ref(v___y_1693_);
v___x_1696_ = lean_apply_4(v___f_1689_, v_param_1690_, v___x_1695_, v___y_1693_, lean_box(0));
if (lean_ptr_tag(v___x_1696_) == 0)
{
lean_object* v_a_1697_; lean_object* v_snd_1698_; lean_object* v___x_1699_; uint8_t v_tag_1700_; 
v_a_1697_ = lean_ctor_get(v___x_1696_, 0);
lean_inc(v_a_1697_);
lean_dec_ref_known(v___x_1696_, 1);
v_snd_1698_ = lean_ctor_get(v_a_1697_, 1);
lean_inc(v_snd_1698_);
lean_dec(v_a_1697_);
v___x_1699_ = lean_st_ref_swap(v_val_1688_, v_snd_1698_);
lean_dec(v___x_1699_);
v_tag_1700_ = 0;
struct lean_results_1 _res = {v___x_1691_, v_tag_1700_};
return _res;
}
else
{
lean_object* v_a_1701_; uint8_t v_tag_1702_; 
v_a_1701_ = lean_ctor_get(v___x_1696_, 0);
lean_inc(v_a_1701_);
lean_dec_ref_known(v___x_1696_, 1);
v_tag_1702_ = 1;
struct lean_results_1 _res = {v_a_1701_, v_tag_1702_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__7___boxed(lean_object* v_val_1703_, lean_object* v___f_1704_, lean_object* v_param_1705_, lean_object* v___x_1706_, lean_object* v_x_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_){
_start:
{
lean_object* v_res_1710_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__7(v_val_1703_, v___f_1704_, v_param_1705_, v___x_1706_, v_x_1707_, v___y_1708_);
v_res_1710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1710_, 0, _res.v0);
}
lean_dec_ref(v___y_1708_);
lean_dec(v_val_1703_);
return v_res_1710_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__8(lean_object* v___f_1711_, lean_object* v___f_1712_, lean_object* v___x_1713_, lean_object* v_lastTask_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_){
_start:
{
lean_object* v___y_1718_; uint8_t v___y_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; uint8_t v_tag_1722_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapTaskCostly___redArg(v_lastTask_1714_, v___f_1711_, v___y_1716_);
v___y_1718_ = _res.v0;
v___y_1719_ = _res.v1;
}
v___x_1720_ = l_Lean_Server_ServerTask_mapCheap___redArg(v___f_1712_, v___y_1718_);
v___x_1721_ = lean_st_ref_swap(v___y_1715_, v___x_1720_);
lean_dec(v___x_1721_);
v_tag_1722_ = 0;
struct lean_results_1 _res = {v___x_1713_, v_tag_1722_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__8___boxed(lean_object* v___f_1723_, lean_object* v___f_1724_, lean_object* v___x_1725_, lean_object* v_lastTask_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
lean_object* v_res_1730_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__8(v___f_1723_, v___f_1724_, v___x_1725_, v_lastTask_1726_, v___y_1727_, v___y_1728_);
v_res_1730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1730_, 0, _res.v0);
}
lean_dec_ref(v___y_1728_);
lean_dec(v___y_1727_);
return v_res_1730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__9(lean_object* v_val_1731_, lean_object* v___f_1732_, lean_object* v___x_1733_, lean_object* v___f_1734_, lean_object* v___f_1735_, lean_object* v___x_1736_, lean_object* v___f_1737_, lean_object* v___f_1738_, lean_object* v_val_1739_, lean_object* v_param_1740_, lean_object* v___y_1741_){
_start:
{
lean_object* v___f_1743_; lean_object* v___f_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_5429__overap_1747_; lean_object* v___x_1748_; 
v___f_1743_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__7___boxed), 7, 4);
lean_closure_set(v___f_1743_, 0, v_val_1731_);
lean_closure_set(v___f_1743_, 1, v___f_1732_);
lean_closure_set(v___f_1743_, 2, v_param_1740_);
lean_closure_set(v___f_1743_, 3, v___x_1733_);
v___f_1744_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__8___boxed), 7, 3);
lean_closure_set(v___f_1744_, 0, v___f_1743_);
lean_closure_set(v___f_1744_, 1, v___f_1734_);
lean_closure_set(v___f_1744_, 2, v___x_1733_);
v___x_1745_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_1745_, 0, lean_box(0));
lean_closure_set(v___x_1745_, 1, lean_box(0));
lean_closure_set(v___x_1745_, 2, lean_box(0));
lean_closure_set(v___x_1745_, 3, v___f_1735_);
lean_inc_ref(v___x_1736_);
v___x_1746_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_1746_, 0, lean_box(0));
lean_closure_set(v___x_1746_, 1, lean_box(0));
lean_closure_set(v___x_1746_, 2, v___x_1736_);
lean_closure_set(v___x_1746_, 3, lean_box(0));
lean_closure_set(v___x_1746_, 4, lean_box(0));
lean_closure_set(v___x_1746_, 5, v___x_1745_);
lean_closure_set(v___x_1746_, 6, v___f_1744_);
v___x_5429__overap_1747_ = l_Std_Mutex_atomically___redArg(v___x_1736_, v___f_1737_, v___f_1738_, v_val_1739_, v___x_1746_);
lean_inc_ref(v___y_1741_);
v___x_1748_ = lean_apply_2(v___x_5429__overap_1747_, v___y_1741_, lean_box(0));
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__9___boxed(lean_object* v_val_1749_, lean_object* v___f_1750_, lean_object* v___x_1751_, lean_object* v___f_1752_, lean_object* v___f_1753_, lean_object* v___x_1754_, lean_object* v___f_1755_, lean_object* v___f_1756_, lean_object* v_val_1757_, lean_object* v_param_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_){
_start:
{
lean_object* v_res_1761_; 
v_res_1761_ = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__9(v_val_1749_, v___f_1750_, v___x_1751_, v___f_1752_, v___f_1753_, v___x_1754_, v___f_1755_, v___f_1756_, v_val_1757_, v_param_1758_, v___y_1759_);
lean_dec_ref(v___y_1759_);
return v_res_1761_;
}
}
static lean_object* _init_l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__1(void){
_start:
{
lean_object* v___x_1763_; 
v___x_1763_ = l_instMonadEIO___redArg();
return v___x_1763_;
}
}
static lean_object* _init_l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__2(void){
_start:
{
lean_object* v___x_1764_; lean_object* v___x_1765_; 
v___x_1764_ = lean_obj_once(&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__1, &l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__1_once, _init_l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__1);
v___x_1765_ = l_ReaderT_instMonad___redArg(v___x_1764_);
return v___x_1765_;
}
}
static lean_object* _init_l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__15(void){
_start:
{
lean_object* v___x_1791_; lean_object* v___x_1792_; 
v___x_1791_ = lean_box(0);
v___x_1792_ = lean_task_pure(v___x_1791_);
return v___x_1792_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg(lean_object* v_method_1793_, lean_object* v_completeness_1794_, lean_object* v_inst_1795_, lean_object* v_inst_1796_, lean_object* v_inst_1797_, lean_object* v_inst_1798_, lean_object* v_initState_1799_, lean_object* v_handler_1800_, lean_object* v_onDidChange_1801_){
_start:
{
lean_object* v___f_1803_; lean_object* v___f_1804_; lean_object* v___f_1805_; lean_object* v___x_1806_; lean_object* v___f_1807_; lean_object* v___f_1808_; lean_object* v___f_1809_; lean_object* v___f_1810_; lean_object* v___x_1811_; uint8_t v___x_1812_; 
lean_inc_ref(v_inst_1795_);
v___f_1803_ = lean_alloc_closure((void*)(l_Lean_Server_registerLspRequestHandler___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1803_, 0, v_inst_1795_);
lean_closure_set(v___f_1803_, 1, v_inst_1796_);
lean_inc_n(v_inst_1798_, 2);
lean_inc_ref_n(v_method_1793_, 2);
v___f_1804_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__1___boxed), 9, 5);
lean_closure_set(v___f_1804_, 0, v_inst_1795_);
lean_closure_set(v___f_1804_, 1, v_method_1793_);
lean_closure_set(v___f_1804_, 2, v_inst_1798_);
lean_closure_set(v___f_1804_, 3, v_handler_1800_);
lean_closure_set(v___f_1804_, 4, v_inst_1797_);
v___f_1805_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__0___boxed), 7, 3);
lean_closure_set(v___f_1805_, 0, v_method_1793_);
lean_closure_set(v___f_1805_, 1, v_inst_1798_);
lean_closure_set(v___f_1805_, 2, v_onDidChange_1801_);
v___x_1806_ = lean_obj_once(&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__2, &l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__2_once, _init_l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__2);
v___f_1807_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__5));
v___f_1808_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__7));
v___f_1809_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__11));
v___f_1810_ = lean_obj_once(&l_Lean_Server_registerLspRequestHandler___redArg___closed__0, &l_Lean_Server_registerLspRequestHandler___redArg___closed__0_once, _init_l_Lean_Server_registerLspRequestHandler___redArg___closed__0);
v___x_1811_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__1));
v___x_1812_ = l_Lean_initializing();
if (v___x_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; uint8_t v_tag_1818_; 
lean_dec_ref(v___f_1805_);
lean_dec_ref(v___f_1804_);
lean_dec_ref(v___f_1803_);
lean_dec(v_initState_1799_);
lean_dec(v_inst_1798_);
lean_dec(v_completeness_1794_);
v___x_1813_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__12));
v___x_1814_ = lean_string_append(v___x_1813_, v_method_1793_);
lean_dec_ref(v_method_1793_);
v___x_1815_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__3));
v___x_1816_ = lean_string_append(v___x_1814_, v___x_1815_);
v___x_1817_ = lean_mk_io_user_error(v___x_1816_);
v_tag_1818_ = 1;
struct lean_results_1 _res = {v___x_1817_, v_tag_1818_};
return _res;
}
else
{
lean_object* v___x_1819_; lean_object* v___f_1820_; lean_object* v___f_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___f_1826_; lean_object* v___f_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; uint8_t v_tag_1833_; 
v___x_1819_ = lean_box(0);
v___f_1820_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__13));
v___f_1821_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__14));
v___x_1822_ = lean_obj_once(&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__15, &l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__15_once, _init_l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__15);
v___x_1823_ = l_Std_Mutex_new___redArg(v___x_1822_);
v___x_1824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1824_, 0, v_inst_1798_);
lean_ctor_set(v___x_1824_, 1, v_initState_1799_);
lean_inc_ref(v___x_1824_);
v___x_1825_ = lean_st_mk_ref(v___x_1824_);
lean_inc_ref_n(v___x_1823_, 2);
lean_inc_ref(v___f_1804_);
lean_inc_n(v___x_1825_, 2);
v___f_1826_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__6___boxed), 11, 8);
lean_closure_set(v___f_1826_, 0, v___x_1825_);
lean_closure_set(v___f_1826_, 1, v___f_1804_);
lean_closure_set(v___f_1826_, 2, v___f_1820_);
lean_closure_set(v___f_1826_, 3, v___f_1809_);
lean_closure_set(v___f_1826_, 4, v___x_1806_);
lean_closure_set(v___f_1826_, 5, v___f_1807_);
lean_closure_set(v___f_1826_, 6, v___f_1808_);
lean_closure_set(v___f_1826_, 7, v___x_1823_);
lean_inc_ref(v___f_1805_);
v___f_1827_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___lam__9___boxed), 12, 9);
lean_closure_set(v___f_1827_, 0, v___x_1825_);
lean_closure_set(v___f_1827_, 1, v___f_1805_);
lean_closure_set(v___f_1827_, 2, v___x_1819_);
lean_closure_set(v___f_1827_, 3, v___f_1821_);
lean_closure_set(v___f_1827_, 4, v___f_1809_);
lean_closure_set(v___f_1827_, 5, v___x_1806_);
lean_closure_set(v___f_1827_, 6, v___f_1807_);
lean_closure_set(v___f_1827_, 7, v___f_1808_);
lean_closure_set(v___f_1827_, 8, v___x_1823_);
v___x_1828_ = l_Lean_Server_statefulRequestHandlers;
v___x_1829_ = lean_st_ref_take(v___x_1828_);
v___x_1830_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1830_, 0, v___f_1803_);
lean_ctor_set(v___x_1830_, 1, v___f_1804_);
lean_ctor_set(v___x_1830_, 2, v___f_1826_);
lean_ctor_set(v___x_1830_, 3, v___f_1805_);
lean_ctor_set(v___x_1830_, 4, v___f_1827_);
lean_ctor_set(v___x_1830_, 5, v___x_1823_);
lean_ctor_set(v___x_1830_, 6, v___x_1824_);
lean_ctor_set(v___x_1830_, 7, v___x_1825_);
lean_ctor_set(v___x_1830_, 8, v_completeness_1794_);
v___x_1831_ = l_Lean_PersistentHashMap_insert___redArg(v___f_1810_, v___x_1811_, v___x_1829_, v_method_1793_, v___x_1830_);
v___x_1832_ = lean_st_ref_put(v___x_1828_, v___x_1831_);
v_tag_1833_ = 0;
struct lean_results_1 _res = {v___x_1832_, v_tag_1833_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___boxed(lean_object* v_method_1834_, lean_object* v_completeness_1835_, lean_object* v_inst_1836_, lean_object* v_inst_1837_, lean_object* v_inst_1838_, lean_object* v_inst_1839_, lean_object* v_initState_1840_, lean_object* v_handler_1841_, lean_object* v_onDidChange_1842_, lean_object* v_a_1843_){
_start:
{
lean_object* v_res_1844_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg(v_method_1834_, v_completeness_1835_, v_inst_1836_, v_inst_1837_, v_inst_1838_, v_inst_1839_, v_initState_1840_, v_handler_1841_, v_onDidChange_1842_);
v_res_1844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1844_, 0, _res.v0);
}
return v_res_1844_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler(lean_object* v_method_1845_, lean_object* v_completeness_1846_, lean_object* v_paramType_1847_, lean_object* v_inst_1848_, lean_object* v_inst_1849_, lean_object* v_respType_1850_, lean_object* v_inst_1851_, lean_object* v_stateType_1852_, lean_object* v_inst_1853_, lean_object* v_initState_1854_, lean_object* v_handler_1855_, lean_object* v_onDidChange_1856_){
_start:
{
return l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg(v_method_1845_, v_completeness_1846_, v_inst_1848_, v_inst_1849_, v_inst_1851_, v_inst_1853_, v_initState_1854_, v_handler_1855_, v_onDidChange_1856_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___boxed(lean_object* v_method_1860_, lean_object* v_completeness_1861_, lean_object* v_paramType_1862_, lean_object* v_inst_1863_, lean_object* v_inst_1864_, lean_object* v_respType_1865_, lean_object* v_inst_1866_, lean_object* v_stateType_1867_, lean_object* v_inst_1868_, lean_object* v_initState_1869_, lean_object* v_handler_1870_, lean_object* v_onDidChange_1871_, lean_object* v_a_1872_){
_start:
{
lean_object* v_res_1873_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler(v_method_1860_, v_completeness_1861_, v_paramType_1862_, v_inst_1863_, v_inst_1864_, v_respType_1865_, v_inst_1866_, v_stateType_1867_, v_inst_1868_, v_initState_1869_, v_handler_1870_, v_onDidChange_1871_);
v_res_1873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1873_, 0, _res.v0);
}
return v_res_1873_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___redArg(lean_object* v_method_1874_, lean_object* v_completeness_1875_, lean_object* v_inst_1876_, lean_object* v_inst_1877_, lean_object* v_inst_1878_, lean_object* v_inst_1879_, lean_object* v_initState_1880_, lean_object* v_handler_1881_, lean_object* v_onDidChange_1882_){
_start:
{
lean_object* v___f_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; uint8_t v___x_1888_; 
v___f_1884_ = lean_obj_once(&l_Lean_Server_registerLspRequestHandler___redArg___closed__0, &l_Lean_Server_registerLspRequestHandler___redArg___closed__0_once, _init_l_Lean_Server_registerLspRequestHandler___redArg___closed__0);
v___x_1885_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__1));
v___x_1886_ = l_Lean_Server_requestHandlers;
v___x_1887_ = lean_st_ref_get(v___x_1886_);
lean_inc_ref(v_method_1874_);
v___x_1888_ = l_Lean_PersistentHashMap_contains___redArg(v___f_1884_, v___x_1885_, v___x_1887_, v_method_1874_);
if (v___x_1888_ == 0)
{
return l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg(v_method_1874_, v_completeness_1875_, v_inst_1876_, v_inst_1877_, v_inst_1878_, v_inst_1879_, v_initState_1880_, v_handler_1881_, v_onDidChange_1882_);
}
else
{
lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; uint8_t v_tag_1896_; 
lean_dec_ref(v_onDidChange_1882_);
lean_dec_ref(v_handler_1881_);
lean_dec(v_initState_1880_);
lean_dec(v_inst_1879_);
lean_dec_ref(v_inst_1878_);
lean_dec_ref(v_inst_1877_);
lean_dec_ref(v_inst_1876_);
lean_dec(v_completeness_1875_);
v___x_1891_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg___closed__12));
v___x_1892_ = lean_string_append(v___x_1891_, v_method_1874_);
lean_dec_ref(v_method_1874_);
v___x_1893_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__4));
v___x_1894_ = lean_string_append(v___x_1892_, v___x_1893_);
v___x_1895_ = lean_mk_io_user_error(v___x_1894_);
v_tag_1896_ = 1;
struct lean_results_1 _res = {v___x_1895_, v_tag_1896_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___redArg___boxed(lean_object* v_method_1897_, lean_object* v_completeness_1898_, lean_object* v_inst_1899_, lean_object* v_inst_1900_, lean_object* v_inst_1901_, lean_object* v_inst_1902_, lean_object* v_initState_1903_, lean_object* v_handler_1904_, lean_object* v_onDidChange_1905_, lean_object* v_a_1906_){
_start:
{
lean_object* v_res_1907_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___redArg(v_method_1897_, v_completeness_1898_, v_inst_1899_, v_inst_1900_, v_inst_1901_, v_inst_1902_, v_initState_1903_, v_handler_1904_, v_onDidChange_1905_);
v_res_1907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1907_, 0, _res.v0);
}
return v_res_1907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler(lean_object* v_method_1908_, lean_object* v_completeness_1909_, lean_object* v_paramType_1910_, lean_object* v_inst_1911_, lean_object* v_inst_1912_, lean_object* v_respType_1913_, lean_object* v_inst_1914_, lean_object* v_stateType_1915_, lean_object* v_inst_1916_, lean_object* v_initState_1917_, lean_object* v_handler_1918_, lean_object* v_onDidChange_1919_){
_start:
{
return l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___redArg(v_method_1908_, v_completeness_1909_, v_inst_1911_, v_inst_1912_, v_inst_1914_, v_inst_1916_, v_initState_1917_, v_handler_1918_, v_onDidChange_1919_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___boxed(lean_object* v_method_1923_, lean_object* v_completeness_1924_, lean_object* v_paramType_1925_, lean_object* v_inst_1926_, lean_object* v_inst_1927_, lean_object* v_respType_1928_, lean_object* v_inst_1929_, lean_object* v_stateType_1930_, lean_object* v_inst_1931_, lean_object* v_initState_1932_, lean_object* v_handler_1933_, lean_object* v_onDidChange_1934_, lean_object* v_a_1935_){
_start:
{
lean_object* v_res_1936_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler(v_method_1923_, v_completeness_1924_, v_paramType_1925_, v_inst_1926_, v_inst_1927_, v_respType_1928_, v_inst_1929_, v_stateType_1930_, v_inst_1931_, v_initState_1932_, v_handler_1933_, v_onDidChange_1934_);
v_res_1936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1936_, 0, _res.v0);
}
return v_res_1936_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg___lam__0(lean_object* v_handler_1937_, lean_object* v_p_1938_, lean_object* v_s_1939_, lean_object* v___y_1940_){
_start:
{
lean_object* v___x_1942_; 
lean_inc_ref(v___y_1940_);
v___x_1942_ = lean_apply_4(v_handler_1937_, v_p_1938_, v_s_1939_, v___y_1940_, lean_box(0));
if (lean_ptr_tag(v___x_1942_) == 0)
{
lean_object* v_a_1943_; lean_object* v_fst_1944_; lean_object* v_snd_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1955_; 
v_a_1943_ = lean_ctor_get(v___x_1942_, 0);
lean_inc(v_a_1943_);
lean_dec_ref_known(v___x_1942_, 1);
v_fst_1944_ = lean_ctor_get(v_a_1943_, 0);
v_snd_1945_ = lean_ctor_get(v_a_1943_, 1);
v_isSharedCheck_1955_ = !lean_is_exclusive(v_a_1943_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1947_ = v_a_1943_;
v_isShared_1948_ = v_isSharedCheck_1955_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_snd_1945_);
lean_inc(v_fst_1944_);
lean_dec(v_a_1943_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1955_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
uint8_t v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1952_; 
v___x_1949_ = 1;
v___x_1950_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1950_, 0, v_fst_1944_);
lean_ctor_set_uint8(v___x_1950_, sizeof(void*)*1, v___x_1949_);
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 0, v___x_1950_);
v___x_1952_ = v___x_1947_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1950_);
lean_ctor_set(v_reuseFailAlloc_1954_, 1, v_snd_1945_);
v___x_1952_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
uint8_t v_tag_1953_; 
v_tag_1953_ = 0;
struct lean_results_1 _res = {v___x_1952_, v_tag_1953_};
return _res;
}
}
}
else
{
lean_object* v_a_1956_; uint8_t v_tag_1957_; 
v_a_1956_ = lean_ctor_get(v___x_1942_, 0);
lean_inc(v_a_1956_);
lean_dec_ref_known(v___x_1942_, 1);
v_tag_1957_ = 1;
struct lean_results_1 _res = {v_a_1956_, v_tag_1957_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg___lam__0___boxed(lean_object* v_handler_1958_, lean_object* v_p_1959_, lean_object* v_s_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_){
_start:
{
lean_object* v_res_1963_; 
{
struct lean_results_1 _res = l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg___lam__0(v_handler_1958_, v_p_1959_, v_s_1960_, v___y_1961_);
v_res_1963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1963_, 0, _res.v0);
}
lean_dec_ref(v___y_1961_);
return v_res_1963_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg(lean_object* v_method_1964_, lean_object* v_inst_1965_, lean_object* v_inst_1966_, lean_object* v_inst_1967_, lean_object* v_inst_1968_, lean_object* v_initState_1969_, lean_object* v_handler_1970_, lean_object* v_onDidChange_1971_){
_start:
{
lean_object* v_handler_1973_; lean_object* v___x_1974_; 
v_handler_1973_ = lean_alloc_closure((void*)(l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg___lam__0___boxed), 5, 1);
lean_closure_set(v_handler_1973_, 0, v_handler_1970_);
v___x_1974_ = lean_box(0);
return l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___redArg(v_method_1964_, v___x_1974_, v_inst_1965_, v_inst_1966_, v_inst_1967_, v_inst_1968_, v_initState_1969_, v_handler_1973_, v_onDidChange_1971_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg___boxed(lean_object* v_method_1977_, lean_object* v_inst_1978_, lean_object* v_inst_1979_, lean_object* v_inst_1980_, lean_object* v_inst_1981_, lean_object* v_initState_1982_, lean_object* v_handler_1983_, lean_object* v_onDidChange_1984_, lean_object* v_a_1985_){
_start:
{
lean_object* v_res_1986_; 
{
struct lean_results_1 _res = l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg(v_method_1977_, v_inst_1978_, v_inst_1979_, v_inst_1980_, v_inst_1981_, v_initState_1982_, v_handler_1983_, v_onDidChange_1984_);
v_res_1986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1986_, 0, _res.v0);
}
return v_res_1986_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerCompleteStatefulLspRequestHandler(lean_object* v_method_1987_, lean_object* v_paramType_1988_, lean_object* v_inst_1989_, lean_object* v_inst_1990_, lean_object* v_respType_1991_, lean_object* v_inst_1992_, lean_object* v_stateType_1993_, lean_object* v_inst_1994_, lean_object* v_initState_1995_, lean_object* v_handler_1996_, lean_object* v_onDidChange_1997_){
_start:
{
return l_Lean_Server_registerCompleteStatefulLspRequestHandler___redArg(v_method_1987_, v_inst_1989_, v_inst_1990_, v_inst_1992_, v_inst_1994_, v_initState_1995_, v_handler_1996_, v_onDidChange_1997_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerCompleteStatefulLspRequestHandler___boxed(lean_object* v_method_2001_, lean_object* v_paramType_2002_, lean_object* v_inst_2003_, lean_object* v_inst_2004_, lean_object* v_respType_2005_, lean_object* v_inst_2006_, lean_object* v_stateType_2007_, lean_object* v_inst_2008_, lean_object* v_initState_2009_, lean_object* v_handler_2010_, lean_object* v_onDidChange_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_res_2013_; 
{
struct lean_results_1 _res = l_Lean_Server_registerCompleteStatefulLspRequestHandler(v_method_2001_, v_paramType_2002_, v_inst_2003_, v_inst_2004_, v_respType_2005_, v_inst_2006_, v_stateType_2007_, v_inst_2008_, v_initState_2009_, v_handler_2010_, v_onDidChange_2011_);
v_res_2013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2013_, 0, _res.v0);
}
return v_res_2013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerPartialStatefulLspRequestHandler___redArg(lean_object* v_method_2014_, lean_object* v_refreshMethod_2015_, lean_object* v_refreshIntervalMs_2016_, lean_object* v_inst_2017_, lean_object* v_inst_2018_, lean_object* v_inst_2019_, lean_object* v_inst_2020_, lean_object* v_initState_2021_, lean_object* v_handler_2022_, lean_object* v_onDidChange_2023_){
_start:
{
lean_object* v___x_2025_; 
v___x_2025_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2025_, 0, v_refreshMethod_2015_);
lean_ctor_set(v___x_2025_, 1, v_refreshIntervalMs_2016_);
return l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___redArg(v_method_2014_, v___x_2025_, v_inst_2017_, v_inst_2018_, v_inst_2019_, v_inst_2020_, v_initState_2021_, v_handler_2022_, v_onDidChange_2023_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerPartialStatefulLspRequestHandler___redArg___boxed(lean_object* v_method_2028_, lean_object* v_refreshMethod_2029_, lean_object* v_refreshIntervalMs_2030_, lean_object* v_inst_2031_, lean_object* v_inst_2032_, lean_object* v_inst_2033_, lean_object* v_inst_2034_, lean_object* v_initState_2035_, lean_object* v_handler_2036_, lean_object* v_onDidChange_2037_, lean_object* v_a_2038_){
_start:
{
lean_object* v_res_2039_; 
{
struct lean_results_1 _res = l_Lean_Server_registerPartialStatefulLspRequestHandler___redArg(v_method_2028_, v_refreshMethod_2029_, v_refreshIntervalMs_2030_, v_inst_2031_, v_inst_2032_, v_inst_2033_, v_inst_2034_, v_initState_2035_, v_handler_2036_, v_onDidChange_2037_);
v_res_2039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2039_, 0, _res.v0);
}
return v_res_2039_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerPartialStatefulLspRequestHandler(lean_object* v_method_2040_, lean_object* v_refreshMethod_2041_, lean_object* v_refreshIntervalMs_2042_, lean_object* v_paramType_2043_, lean_object* v_inst_2044_, lean_object* v_inst_2045_, lean_object* v_respType_2046_, lean_object* v_inst_2047_, lean_object* v_stateType_2048_, lean_object* v_inst_2049_, lean_object* v_initState_2050_, lean_object* v_handler_2051_, lean_object* v_onDidChange_2052_){
_start:
{
return l_Lean_Server_registerPartialStatefulLspRequestHandler___redArg(v_method_2040_, v_refreshMethod_2041_, v_refreshIntervalMs_2042_, v_inst_2044_, v_inst_2045_, v_inst_2047_, v_inst_2049_, v_initState_2050_, v_handler_2051_, v_onDidChange_2052_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerPartialStatefulLspRequestHandler___boxed(lean_object* v_method_2056_, lean_object* v_refreshMethod_2057_, lean_object* v_refreshIntervalMs_2058_, lean_object* v_paramType_2059_, lean_object* v_inst_2060_, lean_object* v_inst_2061_, lean_object* v_respType_2062_, lean_object* v_inst_2063_, lean_object* v_stateType_2064_, lean_object* v_inst_2065_, lean_object* v_initState_2066_, lean_object* v_handler_2067_, lean_object* v_onDidChange_2068_, lean_object* v_a_2069_){
_start:
{
lean_object* v_res_2070_; 
{
struct lean_results_1 _res = l_Lean_Server_registerPartialStatefulLspRequestHandler(v_method_2056_, v_refreshMethod_2057_, v_refreshIntervalMs_2058_, v_paramType_2059_, v_inst_2060_, v_inst_2061_, v_respType_2062_, v_inst_2063_, v_stateType_2064_, v_inst_2065_, v_initState_2066_, v_handler_2067_, v_onDidChange_2068_);
v_res_2070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2070_, 0, _res.v0);
}
return v_res_2070_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_2071_, lean_object* v_k_2072_, uint8_t v_miss_2073_, size_t v_i_2074_){
_start:
{
size_t v___x_2075_; uint8_t v___x_2076_; 
v___x_2075_ = lean_array_size(v_keys_2071_);
v___x_2076_ = lean_usize_dec_lt(v_i_2074_, v___x_2075_);
if (v___x_2076_ == 0)
{
return v_miss_2073_;
}
else
{
lean_object* v_key_2077_; uint8_t v___x_2078_; 
v_key_2077_ = lean_array_uget_borrowed(v_keys_2071_, v_i_2074_);
v___x_2078_ = lean_string_dec_eq(v_k_2072_, v_key_2077_);
if (v___x_2078_ == 0)
{
size_t v___x_2079_; size_t v___x_2080_; 
v___x_2079_ = ((size_t)1ULL);
v___x_2080_ = lean_usize_add(v_i_2074_, v___x_2079_);
v_i_2074_ = v___x_2080_;
goto _start;
}
else
{
return v___x_2078_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_2082_, lean_object* v_k_2083_, lean_object* v_miss_2084_, lean_object* v_i_2085_){
_start:
{
uint8_t v_miss_boxed_2086_; size_t v_i_boxed_2087_; uint8_t v_res_2088_; lean_object* v_r_2089_; 
v_miss_boxed_2086_ = lean_unbox(v_miss_2084_);
v_i_boxed_2087_ = lean_unbox_usize(v_i_2085_);
lean_dec(v_i_2085_);
v_res_2088_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1___redArg(v_keys_2082_, v_k_2083_, v_miss_boxed_2086_, v_i_boxed_2087_);
lean_dec_ref(v_k_2083_);
lean_dec_ref(v_keys_2082_);
v_r_2089_ = lean_box(v_res_2088_);
return v_r_2089_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0___redArg(lean_object* v_x_2090_, size_t v_x_2091_, lean_object* v_x_2092_){
_start:
{
if (lean_ptr_tag(v_x_2090_) == 0)
{
lean_object* v_es_2093_; lean_object* v___x_2094_; size_t v___x_2095_; size_t v___x_2096_; lean_object* v_j_2097_; lean_object* v___x_2098_; 
v_es_2093_ = lean_ctor_get(v_x_2090_, 0);
v___x_2094_ = lean_box(2);
v___x_2095_ = ((size_t)31ULL);
v___x_2096_ = lean_usize_land(v_x_2091_, v___x_2095_);
v_j_2097_ = lean_usize_to_nat(v___x_2096_);
v___x_2098_ = lean_array_get_borrowed(v___x_2094_, v_es_2093_, v_j_2097_);
lean_dec(v_j_2097_);
switch(lean_obj_tag(v___x_2098_))
{
case 0:
{
lean_object* v_key_2099_; uint8_t v___x_2100_; 
v_key_2099_ = lean_ctor_get(v___x_2098_, 0);
v___x_2100_ = lean_string_dec_eq(v_x_2092_, v_key_2099_);
return v___x_2100_;
}
case 1:
{
lean_object* v_node_2101_; size_t v___x_2102_; size_t v___x_2103_; 
v_node_2101_ = lean_ctor_get(v___x_2098_, 0);
v___x_2102_ = ((size_t)5ULL);
v___x_2103_ = lean_usize_shift_right(v_x_2091_, v___x_2102_);
v_x_2090_ = v_node_2101_;
v_x_2091_ = v___x_2103_;
goto _start;
}
case 2:
{
uint8_t v___x_2105_; 
v___x_2105_ = 0;
return v___x_2105_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2106_; uint8_t v___x_2107_; size_t v_i_2108_; uint8_t v___x_2109_; 
v_ks_2106_ = lean_ctor_get(v_x_2090_, 0);
v___x_2107_ = 0;
v_i_2108_ = ((size_t)0ULL);
v___x_2109_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1___redArg(v_ks_2106_, v_x_2092_, v___x_2107_, v_i_2108_);
return v___x_2109_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0___redArg___boxed(lean_object* v_x_2110_, lean_object* v_x_2111_, lean_object* v_x_2112_){
_start:
{
size_t v_x_249__boxed_2113_; uint8_t v_res_2114_; lean_object* v_r_2115_; 
v_x_249__boxed_2113_ = lean_unbox_usize(v_x_2111_);
lean_dec(v_x_2111_);
v_res_2114_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0___redArg(v_x_2110_, v_x_249__boxed_2113_, v_x_2112_);
lean_dec_ref(v_x_2112_);
lean_dec_ref(v_x_2110_);
v_r_2115_ = lean_box(v_res_2114_);
return v_r_2115_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0___redArg(lean_object* v_x_2116_, lean_object* v_x_2117_){
_start:
{
uint64_t v___x_2118_; size_t v___x_2119_; uint8_t v___x_2120_; 
v___x_2118_ = lean_string_hash(v_x_2117_);
v___x_2119_ = lean_uint64_to_usize(v___x_2118_);
v___x_2120_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0___redArg(v_x_2116_, v___x_2119_, v_x_2117_);
return v___x_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0___redArg___boxed(lean_object* v_x_2121_, lean_object* v_x_2122_){
_start:
{
uint8_t v_res_2123_; lean_object* v_r_2124_; 
v_res_2123_ = l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0___redArg(v_x_2121_, v_x_2122_);
lean_dec_ref(v_x_2122_);
lean_dec_ref(v_x_2121_);
v_r_2124_ = lean_box(v_res_2123_);
return v_r_2124_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_isStatefulLspRequestMethod(lean_object* v_method_2125_){
_start:
{
lean_object* v___x_2127_; lean_object* v___x_2128_; uint8_t v___x_2129_; 
v___x_2127_ = l_Lean_Server_statefulRequestHandlers;
v___x_2128_ = lean_st_ref_get(v___x_2127_);
v___x_2129_ = l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0___redArg(v___x_2128_, v_method_2125_);
lean_dec(v___x_2128_);
return v___x_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_isStatefulLspRequestMethod___boxed(lean_object* v_method_2130_, lean_object* v_a_2131_){
_start:
{
uint8_t v_res_2132_; lean_object* v_r_2133_; 
v_res_2132_ = l_Lean_Server_isStatefulLspRequestMethod(v_method_2130_);
lean_dec_ref(v_method_2130_);
v_r_2133_ = lean_box(v_res_2132_);
return v_r_2133_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0(lean_object* v_00_u03b2_2134_, lean_object* v_x_2135_, lean_object* v_x_2136_){
_start:
{
uint8_t v___x_2137_; 
v___x_2137_ = l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0___redArg(v_x_2135_, v_x_2136_);
return v___x_2137_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0___boxed(lean_object* v_00_u03b2_2138_, lean_object* v_x_2139_, lean_object* v_x_2140_){
_start:
{
uint8_t v_res_2141_; lean_object* v_r_2142_; 
v_res_2141_ = l_Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0(v_00_u03b2_2138_, v_x_2139_, v_x_2140_);
lean_dec_ref(v_x_2140_);
lean_dec_ref(v_x_2139_);
v_r_2142_ = lean_box(v_res_2141_);
return v_r_2142_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0(lean_object* v_00_u03b2_2143_, lean_object* v_x_2144_, size_t v_x_2145_, lean_object* v_x_2146_){
_start:
{
uint8_t v___x_2147_; 
v___x_2147_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0___redArg(v_x_2144_, v_x_2145_, v_x_2146_);
return v___x_2147_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2148_, lean_object* v_x_2149_, lean_object* v_x_2150_, lean_object* v_x_2151_){
_start:
{
size_t v_x_319__boxed_2152_; uint8_t v_res_2153_; lean_object* v_r_2154_; 
v_x_319__boxed_2152_ = lean_unbox_usize(v_x_2150_);
lean_dec(v_x_2150_);
v_res_2153_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0(v_00_u03b2_2148_, v_x_2149_, v_x_319__boxed_2152_, v_x_2151_);
lean_dec_ref(v_x_2151_);
lean_dec_ref(v_x_2149_);
v_r_2154_ = lean_box(v_res_2153_);
return v_r_2154_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2155_, lean_object* v_keys_2156_, lean_object* v_vals_2157_, lean_object* v_heq_2158_, lean_object* v_k_2159_, uint8_t v_miss_2160_, size_t v_i_2161_){
_start:
{
uint8_t v___x_2162_; 
v___x_2162_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1___redArg(v_keys_2156_, v_k_2159_, v_miss_2160_, v_i_2161_);
return v___x_2162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2163_, lean_object* v_keys_2164_, lean_object* v_vals_2165_, lean_object* v_heq_2166_, lean_object* v_k_2167_, lean_object* v_miss_2168_, lean_object* v_i_2169_){
_start:
{
uint8_t v_miss_boxed_2170_; size_t v_i_boxed_2171_; uint8_t v_res_2172_; lean_object* v_r_2173_; 
v_miss_boxed_2170_ = lean_unbox(v_miss_2168_);
v_i_boxed_2171_ = lean_unbox_usize(v_i_2169_);
lean_dec(v_i_2169_);
v_res_2172_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_isStatefulLspRequestMethod_spec__0_spec__0_spec__1(v_00_u03b2_2163_, v_keys_2164_, v_vals_2165_, v_heq_2166_, v_k_2167_, v_miss_boxed_2170_, v_i_boxed_2171_);
lean_dec_ref(v_k_2167_);
lean_dec_ref(v_vals_2165_);
lean_dec_ref(v_keys_2164_);
v_r_2173_ = lean_box(v_res_2172_);
return v_r_2173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_lookupStatefulLspRequestHandler(lean_object* v_method_2174_){
_start:
{
lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2176_ = l_Lean_Server_statefulRequestHandlers;
v___x_2177_ = lean_st_ref_get(v___x_2176_);
v___x_2178_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Server_lookupLspRequestHandler_spec__0___redArg(v___x_2177_, v_method_2174_);
lean_dec(v___x_2177_);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_lookupStatefulLspRequestHandler___boxed(lean_object* v_method_2179_, lean_object* v_a_2180_){
_start:
{
lean_object* v_res_2181_; 
v_res_2181_ = l_Lean_Server_lookupStatefulLspRequestHandler(v_method_2179_);
lean_dec_ref(v_method_2179_);
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1_spec__2(lean_object* v_as_2182_, size_t v_i_2183_, size_t v_stop_2184_, lean_object* v_b_2185_){
_start:
{
lean_object* v___y_2187_; uint8_t v___x_2191_; 
v___x_2191_ = lean_usize_dec_eq(v_i_2183_, v_stop_2184_);
if (v___x_2191_ == 0)
{
lean_object* v___x_2192_; lean_object* v_snd_2193_; lean_object* v_completeness_2194_; 
v___x_2192_ = lean_array_uget(v_as_2182_, v_i_2183_);
v_snd_2193_ = lean_ctor_get(v___x_2192_, 1);
v_completeness_2194_ = lean_ctor_get(v_snd_2193_, 8);
lean_inc(v_completeness_2194_);
if (lean_obj_tag(v_completeness_2194_) == 1)
{
lean_object* v_fst_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2212_; 
v_fst_2195_ = lean_ctor_get(v___x_2192_, 0);
v_isSharedCheck_2212_ = !lean_is_exclusive(v___x_2192_);
if (v_isSharedCheck_2212_ == 0)
{
lean_object* v_unused_2213_; 
v_unused_2213_ = lean_ctor_get(v___x_2192_, 1);
lean_dec(v_unused_2213_);
v___x_2197_ = v___x_2192_;
v_isShared_2198_ = v_isSharedCheck_2212_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_fst_2195_);
lean_dec(v___x_2192_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2212_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v_refreshMethod_2199_; lean_object* v_refreshIntervalMs_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2211_; 
v_refreshMethod_2199_ = lean_ctor_get(v_completeness_2194_, 0);
v_refreshIntervalMs_2200_ = lean_ctor_get(v_completeness_2194_, 1);
v_isSharedCheck_2211_ = !lean_is_exclusive(v_completeness_2194_);
if (v_isSharedCheck_2211_ == 0)
{
v___x_2202_ = v_completeness_2194_;
v_isShared_2203_ = v_isSharedCheck_2211_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_refreshIntervalMs_2200_);
lean_inc(v_refreshMethod_2199_);
lean_dec(v_completeness_2194_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2211_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
lean_object* v___x_2205_; 
if (v_isShared_2198_ == 0)
{
lean_ctor_set(v___x_2197_, 1, v_refreshIntervalMs_2200_);
lean_ctor_set(v___x_2197_, 0, v_refreshMethod_2199_);
v___x_2205_ = v___x_2197_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v_refreshMethod_2199_);
lean_ctor_set(v_reuseFailAlloc_2210_, 1, v_refreshIntervalMs_2200_);
v___x_2205_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
lean_object* v___x_2207_; 
if (v_isShared_2203_ == 0)
{
lean_ctor_set_tag(v___x_2202_, 0);
lean_ctor_set(v___x_2202_, 1, v___x_2205_);
lean_ctor_set(v___x_2202_, 0, v_fst_2195_);
v___x_2207_ = v___x_2202_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v_fst_2195_);
lean_ctor_set(v_reuseFailAlloc_2209_, 1, v___x_2205_);
v___x_2207_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
lean_object* v___x_2208_; 
v___x_2208_ = lean_array_push(v_b_2185_, v___x_2207_);
v___y_2187_ = v___x_2208_;
goto v___jp_2186_;
}
}
}
}
}
else
{
lean_dec(v_completeness_2194_);
lean_dec(v___x_2192_);
v___y_2187_ = v_b_2185_;
goto v___jp_2186_;
}
}
else
{
return v_b_2185_;
}
v___jp_2186_:
{
size_t v___x_2188_; size_t v___x_2189_; 
v___x_2188_ = ((size_t)1ULL);
v___x_2189_ = lean_usize_add(v_i_2183_, v___x_2188_);
v_i_2183_ = v___x_2189_;
v_b_2185_ = v___y_2187_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1_spec__2___boxed(lean_object* v_as_2214_, lean_object* v_i_2215_, lean_object* v_stop_2216_, lean_object* v_b_2217_){
_start:
{
size_t v_i_boxed_2218_; size_t v_stop_boxed_2219_; lean_object* v_res_2220_; 
v_i_boxed_2218_ = lean_unbox_usize(v_i_2215_);
lean_dec(v_i_2215_);
v_stop_boxed_2219_ = lean_unbox_usize(v_stop_2216_);
lean_dec(v_stop_2216_);
v_res_2220_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1_spec__2(v_as_2214_, v_i_boxed_2218_, v_stop_boxed_2219_, v_b_2217_);
lean_dec_ref(v_as_2214_);
return v_res_2220_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1(lean_object* v_as_2223_, lean_object* v_start_2224_, lean_object* v_stop_2225_){
_start:
{
lean_object* v___x_2226_; uint8_t v___x_2227_; 
v___x_2226_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1___closed__0));
v___x_2227_ = lean_nat_dec_lt(v_start_2224_, v_stop_2225_);
if (v___x_2227_ == 0)
{
return v___x_2226_;
}
else
{
lean_object* v___x_2228_; uint8_t v___x_2229_; 
v___x_2228_ = lean_array_get_size(v_as_2223_);
v___x_2229_ = lean_nat_dec_le(v_stop_2225_, v___x_2228_);
if (v___x_2229_ == 0)
{
uint8_t v___x_2230_; 
v___x_2230_ = lean_nat_dec_lt(v_start_2224_, v___x_2228_);
if (v___x_2230_ == 0)
{
return v___x_2226_;
}
else
{
size_t v___x_2231_; size_t v___x_2232_; lean_object* v___x_2233_; 
v___x_2231_ = lean_usize_of_nat(v_start_2224_);
v___x_2232_ = lean_usize_of_nat(v___x_2228_);
v___x_2233_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1_spec__2(v_as_2223_, v___x_2231_, v___x_2232_, v___x_2226_);
return v___x_2233_;
}
}
else
{
size_t v___x_2234_; size_t v___x_2235_; lean_object* v___x_2236_; 
v___x_2234_ = lean_usize_of_nat(v_start_2224_);
v___x_2235_ = lean_usize_of_nat(v_stop_2225_);
v___x_2236_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1_spec__2(v_as_2223_, v___x_2234_, v___x_2235_, v___x_2226_);
return v___x_2236_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1___boxed(lean_object* v_as_2237_, lean_object* v_start_2238_, lean_object* v_stop_2239_){
_start:
{
lean_object* v_res_2240_; 
v_res_2240_ = l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1(v_as_2237_, v_start_2238_, v_stop_2239_);
lean_dec(v_stop_2239_);
lean_dec(v_start_2238_);
lean_dec_ref(v_as_2237_);
return v_res_2240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(lean_object* v_f_2241_, lean_object* v_keys_2242_, lean_object* v_vals_2243_, lean_object* v_i_2244_, lean_object* v_acc_2245_){
_start:
{
lean_object* v___x_2246_; uint8_t v___x_2247_; 
v___x_2246_ = lean_array_get_size(v_keys_2242_);
v___x_2247_ = lean_nat_dec_lt(v_i_2244_, v___x_2246_);
if (v___x_2247_ == 0)
{
lean_dec(v_i_2244_);
lean_dec(v_f_2241_);
return v_acc_2245_;
}
else
{
lean_object* v_k_2248_; lean_object* v_v_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; 
v_k_2248_ = lean_array_fget_borrowed(v_keys_2242_, v_i_2244_);
v_v_2249_ = lean_array_fget_borrowed(v_vals_2243_, v_i_2244_);
lean_inc(v_f_2241_);
lean_inc(v_v_2249_);
lean_inc(v_k_2248_);
v___x_2250_ = lean_apply_3(v_f_2241_, v_acc_2245_, v_k_2248_, v_v_2249_);
v___x_2251_ = lean_unsigned_to_nat(1u);
v___x_2252_ = lean_nat_add(v_i_2244_, v___x_2251_);
lean_dec(v_i_2244_);
v_i_2244_ = v___x_2252_;
v_acc_2245_ = v___x_2250_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_f_2254_, lean_object* v_keys_2255_, lean_object* v_vals_2256_, lean_object* v_i_2257_, lean_object* v_acc_2258_){
_start:
{
lean_object* v_res_2259_; 
v_res_2259_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_f_2254_, v_keys_2255_, v_vals_2256_, v_i_2257_, v_acc_2258_);
lean_dec_ref(v_vals_2256_);
lean_dec_ref(v_keys_2255_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_f_2260_, lean_object* v_as_2261_, size_t v_i_2262_, size_t v_stop_2263_, lean_object* v_b_2264_){
_start:
{
lean_object* v___y_2266_; uint8_t v___x_2270_; 
v___x_2270_ = lean_usize_dec_eq(v_i_2262_, v_stop_2263_);
if (v___x_2270_ == 0)
{
lean_object* v___x_2271_; 
v___x_2271_ = lean_array_uget_borrowed(v_as_2261_, v_i_2262_);
switch(lean_obj_tag(v___x_2271_))
{
case 0:
{
lean_object* v_key_2272_; lean_object* v_val_2273_; lean_object* v___x_2274_; 
v_key_2272_ = lean_ctor_get(v___x_2271_, 0);
v_val_2273_ = lean_ctor_get(v___x_2271_, 1);
lean_inc(v_f_2260_);
lean_inc(v_val_2273_);
lean_inc(v_key_2272_);
v___x_2274_ = lean_apply_3(v_f_2260_, v_b_2264_, v_key_2272_, v_val_2273_);
v___y_2266_ = v___x_2274_;
goto v___jp_2265_;
}
case 1:
{
lean_object* v_node_2275_; lean_object* v___x_2276_; 
v_node_2275_ = lean_ctor_get(v___x_2271_, 0);
lean_inc(v_f_2260_);
v___x_2276_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2260_, v_node_2275_, v_b_2264_);
v___y_2266_ = v___x_2276_;
goto v___jp_2265_;
}
case 2:
{
v___y_2266_ = v_b_2264_;
goto v___jp_2265_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_2260_);
return v_b_2264_;
}
v___jp_2265_:
{
size_t v___x_2267_; size_t v___x_2268_; 
v___x_2267_ = ((size_t)1ULL);
v___x_2268_ = lean_usize_add(v_i_2262_, v___x_2267_);
v_i_2262_ = v___x_2268_;
v_b_2264_ = v___y_2266_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_2277_, lean_object* v_x_2278_, lean_object* v_x_2279_){
_start:
{
if (lean_ptr_tag(v_x_2278_) == 0)
{
lean_object* v_es_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v_es_2280_ = lean_ctor_get(v_x_2278_, 0);
v___x_2281_ = lean_unsigned_to_nat(0u);
v___x_2282_ = lean_array_get_size(v_es_2280_);
v___x_2283_ = lean_nat_dec_lt(v___x_2281_, v___x_2282_);
if (v___x_2283_ == 0)
{
lean_dec(v_f_2277_);
return v_x_2279_;
}
else
{
size_t v___x_2284_; size_t v___x_2285_; lean_object* v___x_2286_; 
v___x_2284_ = ((size_t)0ULL);
v___x_2285_ = lean_usize_of_nat(v___x_2282_);
v___x_2286_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_f_2277_, v_es_2280_, v___x_2284_, v___x_2285_, v_x_2279_);
return v___x_2286_;
}
}
else
{
lean_object* v_ks_2287_; lean_object* v_vs_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; 
v_ks_2287_ = lean_ctor_get(v_x_2278_, 0);
v_vs_2288_ = lean_ctor_get(v_x_2278_, 1);
v___x_2289_ = lean_unsigned_to_nat(0u);
v___x_2290_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_f_2277_, v_ks_2287_, v_vs_2288_, v___x_2289_, v_x_2279_);
return v___x_2290_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_2291_, lean_object* v_x_2292_, lean_object* v_x_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2291_, v_x_2292_, v_x_2293_);
lean_dec_ref(v_x_2292_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_f_2295_, lean_object* v_as_2296_, lean_object* v_i_2297_, lean_object* v_stop_2298_, lean_object* v_b_2299_){
_start:
{
size_t v_i_boxed_2300_; size_t v_stop_boxed_2301_; lean_object* v_res_2302_; 
v_i_boxed_2300_ = lean_unbox_usize(v_i_2297_);
lean_dec(v_i_2297_);
v_stop_boxed_2301_ = lean_unbox_usize(v_stop_2298_);
lean_dec(v_stop_2298_);
v_res_2302_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_f_2295_, v_as_2296_, v_i_boxed_2300_, v_stop_boxed_2301_, v_b_2299_);
lean_dec_ref(v_as_2296_);
return v_res_2302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg___lam__0(lean_object* v_f_2303_, lean_object* v_x1_2304_, lean_object* v_x2_2305_, lean_object* v_x3_2306_){
_start:
{
lean_object* v___x_2307_; 
v___x_2307_ = lean_apply_3(v_f_2303_, v_x1_2304_, v_x2_2305_, v_x3_2306_);
return v___x_2307_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg(lean_object* v_map_2308_, lean_object* v_f_2309_, lean_object* v_init_2310_){
_start:
{
lean_object* v___f_2311_; lean_object* v___x_2312_; 
v___f_2311_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2311_, 0, v_f_2309_);
v___x_2312_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg(v___f_2311_, v_map_2308_, v_init_2310_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg___boxed(lean_object* v_map_2313_, lean_object* v_f_2314_, lean_object* v_init_2315_){
_start:
{
lean_object* v_res_2316_; 
v_res_2316_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg(v_map_2313_, v_f_2314_, v_init_2315_);
lean_dec_ref(v_map_2313_);
return v_res_2316_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___lam__0(lean_object* v_ps_2317_, lean_object* v_k_2318_, lean_object* v_v_2319_){
_start:
{
lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___x_2320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2320_, 0, v_k_2318_);
lean_ctor_set(v___x_2320_, 1, v_v_2319_);
v___x_2321_ = lean_array_push(v_ps_2317_, v___x_2320_);
return v___x_2321_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg(lean_object* v_m_2325_){
_start:
{
lean_object* v___f_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
v___f_2326_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___closed__0));
v___x_2327_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___closed__1));
v___x_2328_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg(v_m_2325_, v___f_2326_, v___x_2327_);
return v___x_2328_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg___boxed(lean_object* v_m_2329_){
_start:
{
lean_object* v_res_2330_; 
v_res_2330_ = l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg(v_m_2329_);
lean_dec_ref(v_m_2329_);
return v_res_2330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_partialLspRequestHandlerMethods(){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; uint8_t v_tag_2338_; 
v___x_2332_ = l_Lean_Server_statefulRequestHandlers;
v___x_2333_ = lean_st_ref_get(v___x_2332_);
v___x_2334_ = l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg(v___x_2333_);
lean_dec(v___x_2333_);
v___x_2335_ = lean_unsigned_to_nat(0u);
v___x_2336_ = lean_array_get_size(v___x_2334_);
v___x_2337_ = l_Array_filterMapM___at___00Lean_Server_partialLspRequestHandlerMethods_spec__1(v___x_2334_, v___x_2335_, v___x_2336_);
lean_dec_ref(v___x_2334_);
v_tag_2338_ = 0;
struct lean_results_1 _res = {v___x_2337_, v_tag_2338_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_partialLspRequestHandlerMethods___boxed(lean_object* v_a_2339_){
_start:
{
lean_object* v_res_2340_; 
{
struct lean_results_1 _res = l_Lean_Server_partialLspRequestHandlerMethods();
v_res_2340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2340_, 0, _res.v0);
}
return v_res_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0(lean_object* v_00_u03b2_2341_, lean_object* v_m_2342_){
_start:
{
lean_object* v___x_2343_; 
v___x_2343_ = l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___redArg(v_m_2342_);
return v___x_2343_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0___boxed(lean_object* v_00_u03b2_2344_, lean_object* v_m_2345_){
_start:
{
lean_object* v_res_2346_; 
v_res_2346_ = l_Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0(v_00_u03b2_2344_, v_m_2345_);
lean_dec_ref(v_m_2345_);
return v_res_2346_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0(lean_object* v_00_u03c3_2347_, lean_object* v_00_u03b2_2348_, lean_object* v_map_2349_, lean_object* v_f_2350_, lean_object* v_init_2351_){
_start:
{
lean_object* v___x_2352_; 
v___x_2352_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___redArg(v_map_2349_, v_f_2350_, v_init_2351_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0___boxed(lean_object* v_00_u03c3_2353_, lean_object* v_00_u03b2_2354_, lean_object* v_map_2355_, lean_object* v_f_2356_, lean_object* v_init_2357_){
_start:
{
lean_object* v_res_2358_; 
v_res_2358_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0(v_00_u03c3_2353_, v_00_u03b2_2354_, v_map_2355_, v_f_2356_, v_init_2357_);
lean_dec_ref(v_map_2355_);
return v_res_2358_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1___redArg(lean_object* v_map_2359_, lean_object* v_f_2360_, lean_object* v_init_2361_){
_start:
{
lean_object* v___x_2362_; 
v___x_2362_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2360_, v_map_2359_, v_init_2361_);
return v___x_2362_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_map_2363_, lean_object* v_f_2364_, lean_object* v_init_2365_){
_start:
{
lean_object* v_res_2366_; 
v_res_2366_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1___redArg(v_map_2363_, v_f_2364_, v_init_2365_);
lean_dec_ref(v_map_2363_);
return v_res_2366_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1(lean_object* v_00_u03c3_2367_, lean_object* v_00_u03b2_2368_, lean_object* v_map_2369_, lean_object* v_f_2370_, lean_object* v_init_2371_){
_start:
{
lean_object* v___x_2372_; 
v___x_2372_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2370_, v_map_2369_, v_init_2371_);
return v___x_2372_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_2373_, lean_object* v_00_u03b2_2374_, lean_object* v_map_2375_, lean_object* v_f_2376_, lean_object* v_init_2377_){
_start:
{
lean_object* v_res_2378_; 
v_res_2378_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1(v_00_u03c3_2373_, v_00_u03b2_2374_, v_map_2375_, v_f_2376_, v_init_2377_);
lean_dec_ref(v_map_2375_);
return v_res_2378_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03c3_2379_, lean_object* v_00_u03b1_2380_, lean_object* v_00_u03b2_2381_, lean_object* v_f_2382_, lean_object* v_x_2383_, lean_object* v_x_2384_){
_start:
{
lean_object* v___x_2385_; 
v___x_2385_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2382_, v_x_2383_, v_x_2384_);
return v___x_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03c3_2386_, lean_object* v_00_u03b1_2387_, lean_object* v_00_u03b2_2388_, lean_object* v_f_2389_, lean_object* v_x_2390_, lean_object* v_x_2391_){
_start:
{
lean_object* v_res_2392_; 
v_res_2392_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3(v_00_u03c3_2386_, v_00_u03b1_2387_, v_00_u03b2_2388_, v_f_2389_, v_x_2390_, v_x_2391_);
lean_dec_ref(v_x_2390_);
return v_res_2392_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_2393_, lean_object* v_00_u03b2_2394_, lean_object* v_00_u03c3_2395_, lean_object* v_f_2396_, lean_object* v_as_2397_, size_t v_i_2398_, size_t v_stop_2399_, lean_object* v_b_2400_){
_start:
{
lean_object* v___x_2401_; 
v___x_2401_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_f_2396_, v_as_2397_, v_i_2398_, v_stop_2399_, v_b_2400_);
return v___x_2401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_2402_, lean_object* v_00_u03b2_2403_, lean_object* v_00_u03c3_2404_, lean_object* v_f_2405_, lean_object* v_as_2406_, lean_object* v_i_2407_, lean_object* v_stop_2408_, lean_object* v_b_2409_){
_start:
{
size_t v_i_boxed_2410_; size_t v_stop_boxed_2411_; lean_object* v_res_2412_; 
v_i_boxed_2410_ = lean_unbox_usize(v_i_2407_);
lean_dec(v_i_2407_);
v_stop_boxed_2411_ = lean_unbox_usize(v_stop_2408_);
lean_dec(v_stop_2408_);
v_res_2412_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__5(v_00_u03b1_2402_, v_00_u03b2_2403_, v_00_u03c3_2404_, v_f_2405_, v_as_2406_, v_i_boxed_2410_, v_stop_boxed_2411_, v_b_2409_);
lean_dec_ref(v_as_2406_);
return v_res_2412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6(lean_object* v_00_u03c3_2413_, lean_object* v_00_u03b1_2414_, lean_object* v_00_u03b2_2415_, lean_object* v_f_2416_, lean_object* v_keys_2417_, lean_object* v_vals_2418_, lean_object* v_heq_2419_, lean_object* v_i_2420_, lean_object* v_acc_2421_){
_start:
{
lean_object* v___x_2422_; 
v___x_2422_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_f_2416_, v_keys_2417_, v_vals_2418_, v_i_2420_, v_acc_2421_);
return v___x_2422_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03c3_2423_, lean_object* v_00_u03b1_2424_, lean_object* v_00_u03b2_2425_, lean_object* v_f_2426_, lean_object* v_keys_2427_, lean_object* v_vals_2428_, lean_object* v_heq_2429_, lean_object* v_i_2430_, lean_object* v_acc_2431_){
_start:
{
lean_object* v_res_2432_; 
v_res_2432_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00Lean_Server_partialLspRequestHandlerMethods_spec__0_spec__0_spec__1_spec__3_spec__6(v_00_u03c3_2423_, v_00_u03b1_2424_, v_00_u03b2_2425_, v_f_2426_, v_keys_2427_, v_vals_2428_, v_heq_2429_, v_i_2430_, v_acc_2431_);
lean_dec_ref(v_vals_2428_);
lean_dec_ref(v_keys_2427_);
return v_res_2432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__0(lean_object* v_inst_2433_, lean_object* v_pureOnDidChange_2434_, lean_object* v_method_2435_, lean_object* v_onDidChange_2436_, lean_object* v_p_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_){
_start:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; 
lean_inc(v_inst_2433_);
v___x_2441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2441_, 0, v_inst_2433_);
lean_ctor_set(v___x_2441_, 1, v___y_2438_);
lean_inc_ref(v___y_2439_);
lean_inc_ref(v_p_2437_);
v___x_2442_ = lean_apply_4(v_pureOnDidChange_2434_, v_p_2437_, v___x_2441_, v___y_2439_, lean_box(0));
if (lean_ptr_tag(v___x_2442_) == 0)
{
lean_object* v_a_2443_; lean_object* v_snd_2444_; lean_object* v___y_2445_; uint8_t v___y_2446_; 
v_a_2443_ = lean_ctor_get(v___x_2442_, 0);
lean_inc(v_a_2443_);
lean_dec_ref_known(v___x_2442_, 1);
v_snd_2444_ = lean_ctor_get(v_a_2443_, 1);
lean_inc(v_snd_2444_);
lean_dec(v_a_2443_);
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg(v_method_2435_, v_snd_2444_, v_inst_2433_);
v___y_2445_ = _res.v0;
v___y_2446_ = _res.v1;
}
lean_dec(v_inst_2433_);
lean_dec(v_snd_2444_);
if (v___y_2446_ == 0)
{
lean_object* v___x_2447_; 
lean_inc_ref(v___y_2439_);
v___x_2447_ = lean_apply_4(v_onDidChange_2436_, v_p_2437_, v___y_2445_, v___y_2439_, lean_box(0));
if (lean_ptr_tag(v___x_2447_) == 0)
{
lean_object* v_a_2448_; lean_object* v_snd_2449_; lean_object* v___x_2451_; uint8_t v_isShared_2452_; uint8_t v_isSharedCheck_2458_; 
v_a_2448_ = lean_ctor_get(v___x_2447_, 0);
lean_inc(v_a_2448_);
lean_dec_ref_known(v___x_2447_, 1);
v_snd_2449_ = lean_ctor_get(v_a_2448_, 1);
v_isSharedCheck_2458_ = !lean_is_exclusive(v_a_2448_);
if (v_isSharedCheck_2458_ == 0)
{
lean_object* v_unused_2459_; 
v_unused_2459_ = lean_ctor_get(v_a_2448_, 0);
lean_dec(v_unused_2459_);
v___x_2451_ = v_a_2448_;
v_isShared_2452_ = v_isSharedCheck_2458_;
goto v_resetjp_2450_;
}
else
{
lean_inc(v_snd_2449_);
lean_dec(v_a_2448_);
v___x_2451_ = lean_box(0);
v_isShared_2452_ = v_isSharedCheck_2458_;
goto v_resetjp_2450_;
}
v_resetjp_2450_:
{
lean_object* v___x_2453_; lean_object* v___x_2455_; 
v___x_2453_ = lean_box(0);
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 0, v___x_2453_);
v___x_2455_ = v___x_2451_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v___x_2453_);
lean_ctor_set(v_reuseFailAlloc_2457_, 1, v_snd_2449_);
v___x_2455_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
uint8_t v_tag_2456_; 
v_tag_2456_ = 0;
struct lean_results_1 _res = {v___x_2455_, v_tag_2456_};
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2447_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2447_);
lean_dec_ref(v___x_2447_);
return _res;
}
}
else
{
uint8_t v_tag_2460_; 
lean_dec_ref(v_p_2437_);
lean_dec_ref(v_onDidChange_2436_);
v_tag_2460_ = 1;
struct lean_results_1 _res = {v___y_2445_, v_tag_2460_};
return _res;
}
}
else
{
lean_object* v_a_2461_; uint8_t v_tag_2462_; 
lean_dec_ref(v_p_2437_);
lean_dec_ref(v_onDidChange_2436_);
lean_dec(v_inst_2433_);
v_a_2461_ = lean_ctor_get(v___x_2442_, 0);
lean_inc(v_a_2461_);
lean_dec_ref_known(v___x_2442_, 1);
v_tag_2462_ = 1;
struct lean_results_1 _res = {v_a_2461_, v_tag_2462_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__0___boxed(lean_object* v_inst_2463_, lean_object* v_pureOnDidChange_2464_, lean_object* v_method_2465_, lean_object* v_onDidChange_2466_, lean_object* v_p_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
lean_object* v_res_2471_; 
{
struct lean_results_1 _res = l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__0(v_inst_2463_, v_pureOnDidChange_2464_, v_method_2465_, v_onDidChange_2466_, v_p_2467_, v___y_2468_, v___y_2469_);
v_res_2471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2471_, 0, _res.v0);
}
lean_dec_ref(v___y_2469_);
lean_dec_ref(v_method_2465_);
return v_res_2471_;
}
}
static lean_object* _init_l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2473_; lean_object* v___x_2474_; 
v___x_2473_ = ((lean_object*)(l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__0));
v___x_2474_ = l_Lean_Server_RequestError_internalError(v___x_2473_);
return v___x_2474_;
}
}
static lean_object* _init_l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2476_ = ((lean_object*)(l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__2));
v___x_2477_ = l_Lean_Server_RequestError_internalError(v___x_2476_);
return v___x_2477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1(lean_object* v_inst_2478_, lean_object* v_inst_2479_, lean_object* v_pureHandle_2480_, lean_object* v_inst_2481_, lean_object* v_method_2482_, lean_object* v_handler_2483_, lean_object* v_p_2484_, lean_object* v_s_2485_, lean_object* v___y_2486_){
_start:
{
lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; 
lean_inc(v_p_2484_);
v___x_2488_ = lean_apply_1(v_inst_2478_, v_p_2484_);
lean_inc(v_inst_2479_);
v___x_2489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2489_, 0, v_inst_2479_);
lean_ctor_set(v___x_2489_, 1, v_s_2485_);
lean_inc_ref(v___y_2486_);
v___x_2490_ = lean_apply_4(v_pureHandle_2480_, v___x_2488_, v___x_2489_, v___y_2486_, lean_box(0));
if (lean_ptr_tag(v___x_2490_) == 0)
{
lean_object* v_a_2491_; lean_object* v_fst_2492_; lean_object* v_snd_2493_; lean_object* v_response_x3f_2494_; lean_object* v_serialized_2495_; uint8_t v_isComplete_2496_; lean_object* v_a_2498_; 
v_a_2491_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_a_2491_);
lean_dec_ref_known(v___x_2490_, 1);
v_fst_2492_ = lean_ctor_get(v_a_2491_, 0);
lean_inc(v_fst_2492_);
v_snd_2493_ = lean_ctor_get(v_a_2491_, 1);
lean_inc(v_snd_2493_);
lean_dec(v_a_2491_);
v_response_x3f_2494_ = lean_ctor_get(v_fst_2492_, 0);
lean_inc(v_response_x3f_2494_);
v_serialized_2495_ = lean_ctor_get(v_fst_2492_, 1);
lean_inc_ref(v_serialized_2495_);
v_isComplete_2496_ = lean_ctor_get_uint8(v_fst_2492_, sizeof(void*)*2);
lean_dec(v_fst_2492_);
if (!lean_is_scalar(v_response_x3f_2494_))
{
lean_object* v_val_2512_; 
lean_dec_ref(v_serialized_2495_);
v_val_2512_ = lean_ctor_get(v_response_x3f_2494_, 0);
lean_inc(v_val_2512_);
lean_dec_ref_known(v_response_x3f_2494_, 1);
v_a_2498_ = v_val_2512_;
goto v___jp_2497_;
}
else
{
lean_object* v___y_2508_; uint8_t v___y_2509_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v_serialized_2495_);
v___y_2508_ = _res.v0;
v___y_2509_ = _res.v1;
}
if (v___y_2509_ == 1)
{
v_a_2498_ = v___y_2508_;
goto v___jp_2497_;
}
else
{
lean_object* v___x_2510_; uint8_t v_tag_2511_; 
lean_dec(v___y_2508_);
lean_dec(v_snd_2493_);
lean_dec(v_p_2484_);
lean_dec_ref(v_handler_2483_);
lean_dec_ref(v_inst_2481_);
lean_dec(v_inst_2479_);
v___x_2510_ = lean_obj_once(&l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__3, &l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__3_once, _init_l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__3);
v_tag_2511_ = 1;
struct lean_results_1 _res = {v___x_2510_, v_tag_2511_};
return _res;
}
}
v___jp_2497_:
{
lean_object* v___x_2499_; 
v___x_2499_ = lean_apply_1(v_inst_2481_, v_a_2498_);
if (lean_ptr_tag(v___x_2499_) == 1)
{
lean_object* v_a_2500_; lean_object* v___x_2501_; lean_object* v___y_2502_; uint8_t v___y_2503_; 
v_a_2500_ = lean_ctor_get(v___x_2499_, 0);
lean_inc(v_a_2500_);
lean_dec_ref_known(v___x_2499_, 1);
v___x_2501_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2501_, 0, v_a_2500_);
lean_ctor_set_uint8(v___x_2501_, sizeof(void*)*1, v_isComplete_2496_);
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getState_x21___redArg(v_method_2482_, v_snd_2493_, v_inst_2479_);
v___y_2502_ = _res.v0;
v___y_2503_ = _res.v1;
}
lean_dec(v_inst_2479_);
lean_dec(v_snd_2493_);
if (v___y_2503_ == 0)
{
lean_object* v___x_2504_; 
lean_inc_ref(v___y_2486_);
v___x_2504_ = lean_apply_5(v_handler_2483_, v_p_2484_, v___x_2501_, v___y_2502_, v___y_2486_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2504_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2504_);
lean_dec_ref(v___x_2504_);
return _res;
}
else
{
uint8_t v_tag_2505_; 
lean_dec_ref_known(v___x_2501_, 1);
lean_dec(v_p_2484_);
lean_dec_ref(v_handler_2483_);
v_tag_2505_ = 1;
struct lean_results_1 _res = {v___y_2502_, v_tag_2505_};
return _res;
}
}
else
{
lean_object* v___x_2506_; uint8_t v_tag_2507_; 
lean_dec_ref(v___x_2499_);
lean_dec(v_snd_2493_);
lean_dec(v_p_2484_);
lean_dec_ref(v_handler_2483_);
lean_dec(v_inst_2479_);
v___x_2506_ = lean_obj_once(&l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__1, &l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__1_once, _init_l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___closed__1);
v_tag_2507_ = 1;
struct lean_results_1 _res = {v___x_2506_, v_tag_2507_};
return _res;
}
}
}
else
{
lean_object* v_a_2513_; uint8_t v_tag_2514_; 
lean_dec(v_p_2484_);
lean_dec_ref(v_handler_2483_);
lean_dec_ref(v_inst_2481_);
lean_dec(v_inst_2479_);
v_a_2513_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_a_2513_);
lean_dec_ref_known(v___x_2490_, 1);
v_tag_2514_ = 1;
struct lean_results_1 _res = {v_a_2513_, v_tag_2514_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___boxed(lean_object* v_inst_2515_, lean_object* v_inst_2516_, lean_object* v_pureHandle_2517_, lean_object* v_inst_2518_, lean_object* v_method_2519_, lean_object* v_handler_2520_, lean_object* v_p_2521_, lean_object* v_s_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_){
_start:
{
lean_object* v_res_2525_; 
{
struct lean_results_1 _res = l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1(v_inst_2515_, v_inst_2516_, v_pureHandle_2517_, v_inst_2518_, v_method_2519_, v_handler_2520_, v_p_2521_, v_s_2522_, v___y_2523_);
v_res_2525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2525_, 0, _res.v0);
}
lean_dec_ref(v___y_2523_);
lean_dec_ref(v_method_2519_);
return v_res_2525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainStatefulLspRequestHandler___redArg(lean_object* v_method_2527_, lean_object* v_inst_2528_, lean_object* v_inst_2529_, lean_object* v_inst_2530_, lean_object* v_inst_2531_, lean_object* v_inst_2532_, lean_object* v_inst_2533_, lean_object* v_handler_2534_, lean_object* v_onDidChange_2535_){
_start:
{
uint8_t v___x_2537_; 
v___x_2537_ = l_Lean_initializing();
if (v___x_2537_ == 0)
{
lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; uint8_t v_tag_2543_; 
lean_dec_ref(v_onDidChange_2535_);
lean_dec_ref(v_handler_2534_);
lean_dec(v_inst_2533_);
lean_dec_ref(v_inst_2532_);
lean_dec_ref(v_inst_2531_);
lean_dec_ref(v_inst_2530_);
lean_dec_ref(v_inst_2529_);
lean_dec_ref(v_inst_2528_);
v___x_2538_ = ((lean_object*)(l_Lean_Server_chainStatefulLspRequestHandler___redArg___closed__0));
v___x_2539_ = lean_string_append(v___x_2538_, v_method_2527_);
lean_dec_ref(v_method_2527_);
v___x_2540_ = ((lean_object*)(l_Lean_Server_registerLspRequestHandler___redArg___closed__3));
v___x_2541_ = lean_string_append(v___x_2539_, v___x_2540_);
v___x_2542_ = lean_mk_io_user_error(v___x_2541_);
v_tag_2543_ = 1;
struct lean_results_1 _res = {v___x_2542_, v_tag_2543_};
return _res;
}
else
{
lean_object* v___x_2544_; 
v___x_2544_ = l_Lean_Server_lookupStatefulLspRequestHandler(v_method_2527_);
if (lean_obj_tag(v___x_2544_) == 1)
{
lean_object* v_val_2545_; lean_object* v_pureHandle_2546_; lean_object* v_pureOnDidChange_2547_; lean_object* v_initState_2548_; lean_object* v_completeness_2549_; lean_object* v___f_2550_; lean_object* v___f_2551_; lean_object* v___y_2552_; uint8_t v___y_2553_; 
v_val_2545_ = lean_ctor_get(v___x_2544_, 0);
lean_inc(v_val_2545_);
lean_dec_ref_known(v___x_2544_, 1);
v_pureHandle_2546_ = lean_ctor_get(v_val_2545_, 1);
lean_inc_ref(v_pureHandle_2546_);
v_pureOnDidChange_2547_ = lean_ctor_get(v_val_2545_, 3);
lean_inc_ref(v_pureOnDidChange_2547_);
v_initState_2548_ = lean_ctor_get(v_val_2545_, 6);
lean_inc(v_initState_2548_);
v_completeness_2549_ = lean_ctor_get(v_val_2545_, 8);
lean_inc(v_completeness_2549_);
lean_dec(v_val_2545_);
lean_inc_ref_n(v_method_2527_, 2);
lean_inc_n(v_inst_2533_, 2);
v___f_2550_ = lean_alloc_closure((void*)(l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__0___boxed), 8, 4);
lean_closure_set(v___f_2550_, 0, v_inst_2533_);
lean_closure_set(v___f_2550_, 1, v_pureOnDidChange_2547_);
lean_closure_set(v___f_2550_, 2, v_method_2527_);
lean_closure_set(v___f_2550_, 3, v_onDidChange_2535_);
v___f_2551_ = lean_alloc_closure((void*)(l_Lean_Server_chainStatefulLspRequestHandler___redArg___lam__1___boxed), 10, 6);
lean_closure_set(v___f_2551_, 0, v_inst_2529_);
lean_closure_set(v___f_2551_, 1, v_inst_2533_);
lean_closure_set(v___f_2551_, 2, v_pureHandle_2546_);
lean_closure_set(v___f_2551_, 3, v_inst_2531_);
lean_closure_set(v___f_2551_, 4, v_method_2527_);
lean_closure_set(v___f_2551_, 5, v_handler_2534_);
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getIOState_x21___redArg(v_method_2527_, v_initState_2548_, v_inst_2533_);
v___y_2552_ = _res.v0;
v___y_2553_ = _res.v1;
}
lean_dec(v_initState_2548_);
if (v___y_2553_ == 0)
{
return l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___redArg(v_method_2527_, v_completeness_2549_, v_inst_2528_, v_inst_2530_, v_inst_2532_, v_inst_2533_, v___y_2552_, v___f_2551_, v___f_2550_);
}
else
{
uint8_t v_tag_2556_; 
lean_dec_ref(v___f_2551_);
lean_dec_ref(v___f_2550_);
lean_dec(v_completeness_2549_);
lean_dec(v_inst_2533_);
lean_dec_ref(v_inst_2532_);
lean_dec_ref(v_inst_2530_);
lean_dec_ref(v_inst_2528_);
lean_dec_ref(v_method_2527_);
v_tag_2556_ = 1;
struct lean_results_1 _res = {v___y_2552_, v_tag_2556_};
return _res;
}
}
else
{
lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; uint8_t v_tag_2562_; 
lean_dec(v___x_2544_);
lean_dec_ref(v_onDidChange_2535_);
lean_dec_ref(v_handler_2534_);
lean_dec(v_inst_2533_);
lean_dec_ref(v_inst_2532_);
lean_dec_ref(v_inst_2531_);
lean_dec_ref(v_inst_2530_);
lean_dec_ref(v_inst_2529_);
lean_dec_ref(v_inst_2528_);
v___x_2557_ = ((lean_object*)(l_Lean_Server_chainStatefulLspRequestHandler___redArg___closed__0));
v___x_2558_ = lean_string_append(v___x_2557_, v_method_2527_);
lean_dec_ref(v_method_2527_);
v___x_2559_ = ((lean_object*)(l_Lean_Server_chainLspRequestHandler___redArg___closed__1));
v___x_2560_ = lean_string_append(v___x_2558_, v___x_2559_);
v___x_2561_ = lean_mk_io_user_error(v___x_2560_);
v_tag_2562_ = 1;
struct lean_results_1 _res = {v___x_2561_, v_tag_2562_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainStatefulLspRequestHandler___redArg___boxed(lean_object* v_method_2563_, lean_object* v_inst_2564_, lean_object* v_inst_2565_, lean_object* v_inst_2566_, lean_object* v_inst_2567_, lean_object* v_inst_2568_, lean_object* v_inst_2569_, lean_object* v_handler_2570_, lean_object* v_onDidChange_2571_, lean_object* v_a_2572_){
_start:
{
lean_object* v_res_2573_; 
{
struct lean_results_1 _res = l_Lean_Server_chainStatefulLspRequestHandler___redArg(v_method_2563_, v_inst_2564_, v_inst_2565_, v_inst_2566_, v_inst_2567_, v_inst_2568_, v_inst_2569_, v_handler_2570_, v_onDidChange_2571_);
v_res_2573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2573_, 0, _res.v0);
}
return v_res_2573_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_chainStatefulLspRequestHandler(lean_object* v_method_2574_, lean_object* v_paramType_2575_, lean_object* v_inst_2576_, lean_object* v_inst_2577_, lean_object* v_inst_2578_, lean_object* v_respType_2579_, lean_object* v_inst_2580_, lean_object* v_inst_2581_, lean_object* v_stateType_2582_, lean_object* v_inst_2583_, lean_object* v_handler_2584_, lean_object* v_onDidChange_2585_){
_start:
{
return l_Lean_Server_chainStatefulLspRequestHandler___redArg(v_method_2574_, v_inst_2576_, v_inst_2577_, v_inst_2578_, v_inst_2580_, v_inst_2581_, v_inst_2583_, v_handler_2584_, v_onDidChange_2585_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_chainStatefulLspRequestHandler___boxed(lean_object* v_method_2589_, lean_object* v_paramType_2590_, lean_object* v_inst_2591_, lean_object* v_inst_2592_, lean_object* v_inst_2593_, lean_object* v_respType_2594_, lean_object* v_inst_2595_, lean_object* v_inst_2596_, lean_object* v_stateType_2597_, lean_object* v_inst_2598_, lean_object* v_handler_2599_, lean_object* v_onDidChange_2600_, lean_object* v_a_2601_){
_start:
{
lean_object* v_res_2602_; 
{
struct lean_results_1 _res = l_Lean_Server_chainStatefulLspRequestHandler(v_method_2589_, v_paramType_2590_, v_inst_2591_, v_inst_2592_, v_inst_2593_, v_respType_2594_, v_inst_2595_, v_inst_2596_, v_stateType_2597_, v_inst_2598_, v_handler_2599_, v_onDidChange_2600_);
v_res_2602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2602_, 0, _res.v0);
}
return v_res_2602_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_handleOnDidChange___lam__0(lean_object* v_p_2603_, lean_object* v_x_2604_, lean_object* v_handler_2605_, lean_object* v___y_2606_){
_start:
{
lean_object* v_onDidChange_2608_; lean_object* v___x_2609_; 
v_onDidChange_2608_ = lean_ctor_get(v_handler_2605_, 4);
lean_inc_ref(v_onDidChange_2608_);
lean_dec_ref(v_handler_2605_);
lean_inc_ref(v___y_2606_);
v___x_2609_ = lean_apply_3(v_onDidChange_2608_, v_p_2603_, v___y_2606_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2609_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2609_);
lean_dec_ref(v___x_2609_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_handleOnDidChange___lam__0___boxed(lean_object* v_p_2610_, lean_object* v_x_2611_, lean_object* v_handler_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_){
_start:
{
lean_object* v_res_2615_; 
{
struct lean_results_1 _res = l_Lean_Server_handleOnDidChange___lam__0(v_p_2610_, v_x_2611_, v_handler_2612_, v___y_2613_);
v_res_2615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2615_, 0, _res.v0);
}
lean_dec_ref(v___y_2613_);
lean_dec_ref(v_x_2611_);
return v_res_2615_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg___lam__0(lean_object* v_f_2616_, lean_object* v_x_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
lean_object* v___x_2622_; 
lean_inc_ref(v___y_2620_);
v___x_2622_ = lean_apply_4(v_f_2616_, v___y_2618_, v___y_2619_, v___y_2620_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2622_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2622_);
lean_dec_ref(v___x_2622_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg___lam__0___boxed(lean_object* v_f_2623_, lean_object* v_x_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_){
_start:
{
lean_object* v_res_2629_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg___lam__0(v_f_2623_, v_x_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
v_res_2629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2629_, 0, _res.v0);
}
lean_dec_ref(v___y_2627_);
return v_res_2629_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_2630_, lean_object* v_keys_2631_, lean_object* v_vals_2632_, lean_object* v_i_2633_, lean_object* v_acc_2634_, lean_object* v___y_2635_){
_start:
{
lean_object* v___x_2637_; uint8_t v___x_2638_; 
v___x_2637_ = lean_array_get_size(v_keys_2631_);
v___x_2638_ = lean_nat_dec_lt(v_i_2633_, v___x_2637_);
if (v___x_2638_ == 0)
{
uint8_t v_tag_2639_; 
lean_dec(v_i_2633_);
lean_dec_ref(v_f_2630_);
v_tag_2639_ = 0;
struct lean_results_1 _res = {v_acc_2634_, v_tag_2639_};
return _res;
}
else
{
lean_object* v_k_2640_; lean_object* v_v_2641_; lean_object* v___x_2642_; 
v_k_2640_ = lean_array_fget_borrowed(v_keys_2631_, v_i_2633_);
v_v_2641_ = lean_array_fget_borrowed(v_vals_2632_, v_i_2633_);
lean_inc_ref(v_f_2630_);
lean_inc_ref(v___y_2635_);
lean_inc(v_v_2641_);
lean_inc(v_k_2640_);
v___x_2642_ = lean_apply_5(v_f_2630_, v_acc_2634_, v_k_2640_, v_v_2641_, v___y_2635_, lean_box(0));
if (lean_ptr_tag(v___x_2642_) == 0)
{
lean_object* v_a_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v_a_2643_ = lean_ctor_get(v___x_2642_, 0);
lean_inc(v_a_2643_);
lean_dec_ref_known(v___x_2642_, 1);
v___x_2644_ = lean_unsigned_to_nat(1u);
v___x_2645_ = lean_nat_add(v_i_2633_, v___x_2644_);
lean_dec(v_i_2633_);
v_i_2633_ = v___x_2645_;
v_acc_2634_ = v_a_2643_;
goto _start;
}
else
{
lean_dec(v_i_2633_);
lean_dec_ref(v_f_2630_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2642_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2642_);
lean_dec_ref(v___x_2642_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_2648_, lean_object* v_keys_2649_, lean_object* v_vals_2650_, lean_object* v_i_2651_, lean_object* v_acc_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_){
_start:
{
lean_object* v_res_2655_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2648_, v_keys_2649_, v_vals_2650_, v_i_2651_, v_acc_2652_, v___y_2653_);
v_res_2655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2655_, 0, _res.v0);
}
lean_dec_ref(v___y_2653_);
lean_dec_ref(v_vals_2650_);
lean_dec_ref(v_keys_2649_);
return v_res_2655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_2656_, lean_object* v_as_2657_, size_t v_i_2658_, size_t v_stop_2659_, lean_object* v_b_2660_, lean_object* v___y_2661_){
_start:
{
lean_object* v_a_2664_; lean_object* v___y_2670_; uint8_t v___x_2672_; 
v___x_2672_ = lean_usize_dec_eq(v_i_2658_, v_stop_2659_);
if (v___x_2672_ == 0)
{
lean_object* v___x_2673_; 
v___x_2673_ = lean_array_uget_borrowed(v_as_2657_, v_i_2658_);
switch(lean_obj_tag(v___x_2673_))
{
case 0:
{
lean_object* v_key_2674_; lean_object* v_val_2675_; lean_object* v___x_2676_; 
v_key_2674_ = lean_ctor_get(v___x_2673_, 0);
v_val_2675_ = lean_ctor_get(v___x_2673_, 1);
lean_inc_ref(v_f_2656_);
lean_inc_ref(v___y_2661_);
lean_inc(v_val_2675_);
lean_inc(v_key_2674_);
v___x_2676_ = lean_apply_5(v_f_2656_, v_b_2660_, v_key_2674_, v_val_2675_, v___y_2661_, lean_box(0));
v___y_2670_ = v___x_2676_;
goto v___jp_2669_;
}
case 1:
{
lean_object* v_node_2677_; lean_object* v___x_2678_; 
v_node_2677_ = lean_ctor_get(v___x_2673_, 0);
lean_inc_ref(v_f_2656_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg(v_f_2656_, v_node_2677_, v_b_2660_, v___y_2661_);
v___x_2678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2678_, 0, _res.v0);
}
v___y_2670_ = v___x_2678_;
goto v___jp_2669_;
}
case 2:
{
v_a_2664_ = v_b_2660_;
goto v___jp_2663_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2679_; 
lean_dec_ref(v_f_2656_);
v_tag_2679_ = 0;
struct lean_results_1 _res = {v_b_2660_, v_tag_2679_};
return _res;
}
v___jp_2663_:
{
size_t v___x_2665_; size_t v___x_2666_; 
v___x_2665_ = ((size_t)1ULL);
v___x_2666_ = lean_usize_add(v_i_2658_, v___x_2665_);
v_i_2658_ = v___x_2666_;
v_b_2660_ = v_a_2664_;
goto _start;
}
v___jp_2669_:
{
if (lean_ptr_tag(v___y_2670_) == 0)
{
lean_object* v_a_2671_; 
v_a_2671_ = lean_ctor_get(v___y_2670_, 0);
lean_inc(v_a_2671_);
lean_dec_ref_known(v___y_2670_, 1);
v_a_2664_ = v_a_2671_;
goto v___jp_2663_;
}
else
{
lean_dec_ref(v_f_2656_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2670_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2670_);
lean_dec_ref(v___y_2670_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg(lean_object* v_f_2680_, lean_object* v_x_2681_, lean_object* v_x_2682_, lean_object* v___y_2683_){
_start:
{
if (lean_ptr_tag(v_x_2681_) == 0)
{
lean_object* v_es_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; uint8_t v___x_2688_; 
v_es_2685_ = lean_ctor_get(v_x_2681_, 0);
v___x_2686_ = lean_unsigned_to_nat(0u);
v___x_2687_ = lean_array_get_size(v_es_2685_);
v___x_2688_ = lean_nat_dec_lt(v___x_2686_, v___x_2687_);
if (v___x_2688_ == 0)
{
uint8_t v_tag_2689_; 
lean_dec_ref(v_f_2680_);
v_tag_2689_ = 0;
struct lean_results_1 _res = {v_x_2682_, v_tag_2689_};
return _res;
}
else
{
size_t v___x_2690_; size_t v___x_2691_; 
v___x_2690_ = ((size_t)0ULL);
v___x_2691_ = lean_usize_of_nat(v___x_2687_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2680_, v_es_2685_, v___x_2690_, v___x_2691_, v_x_2682_, v___y_2683_);
}
}
else
{
lean_object* v_ks_2694_; lean_object* v_vs_2695_; lean_object* v___x_2696_; 
v_ks_2694_ = lean_ctor_get(v_x_2681_, 0);
v_vs_2695_ = lean_ctor_get(v_x_2681_, 1);
v___x_2696_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2680_, v_ks_2694_, v_vs_2695_, v___x_2696_, v_x_2682_, v___y_2683_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_2699_, lean_object* v_x_2700_, lean_object* v_x_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
lean_object* v_res_2704_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg(v_f_2699_, v_x_2700_, v_x_2701_, v___y_2702_);
v_res_2704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2704_, 0, _res.v0);
}
lean_dec_ref(v___y_2702_);
lean_dec_ref(v_x_2700_);
return v_res_2704_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_2705_, lean_object* v_as_2706_, lean_object* v_i_2707_, lean_object* v_stop_2708_, lean_object* v_b_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_){
_start:
{
size_t v_i_boxed_2712_; size_t v_stop_boxed_2713_; lean_object* v_res_2714_; 
v_i_boxed_2712_ = lean_unbox_usize(v_i_2707_);
lean_dec(v_i_2707_);
v_stop_boxed_2713_ = lean_unbox_usize(v_stop_2708_);
lean_dec(v_stop_2708_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2705_, v_as_2706_, v_i_boxed_2712_, v_stop_boxed_2713_, v_b_2709_, v___y_2710_);
v_res_2714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2714_, 0, _res.v0);
}
lean_dec_ref(v___y_2710_);
lean_dec_ref(v_as_2706_);
return v_res_2714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg(lean_object* v_map_2715_, lean_object* v_f_2716_, lean_object* v___y_2717_){
_start:
{
lean_object* v___f_2719_; lean_object* v___x_2720_; 
v___f_2719_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_2719_, 0, v_f_2716_);
v___x_2720_ = lean_box(0);
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg(v___f_2719_, v_map_2715_, v___x_2720_, v___y_2717_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg___boxed(lean_object* v_map_2723_, lean_object* v_f_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_){
_start:
{
lean_object* v_res_2727_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg(v_map_2723_, v_f_2724_, v___y_2725_);
v_res_2727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2727_, 0, _res.v0);
}
lean_dec_ref(v___y_2725_);
lean_dec_ref(v_map_2723_);
return v_res_2727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_handleOnDidChange(lean_object* v_p_2728_, lean_object* v_a_2729_){
_start:
{
lean_object* v___f_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___y_2734_; uint8_t v___y_2735_; 
v___f_2731_ = lean_alloc_closure((void*)(l_Lean_Server_handleOnDidChange___lam__0___boxed), 5, 1);
lean_closure_set(v___f_2731_, 0, v_p_2728_);
v___x_2732_ = l_Lean_Server_statefulRequestHandlers;
v___x_2733_ = lean_st_ref_get(v___x_2732_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg(v___x_2733_, v___f_2731_, v_a_2729_);
v___y_2734_ = _res.v0;
v___y_2735_ = _res.v1;
}
lean_dec(v___x_2733_);
struct lean_results_1 _res = {v___y_2734_, v___y_2735_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_handleOnDidChange___boxed(lean_object* v_p_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_){
_start:
{
lean_object* v_res_2739_; 
{
struct lean_results_1 _res = l_Lean_Server_handleOnDidChange(v_p_2736_, v_a_2737_);
v_res_2739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2739_, 0, _res.v0);
}
lean_dec_ref(v_a_2737_);
return v_res_2739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0(lean_object* v_00_u03b2_2740_, lean_object* v_map_2741_, lean_object* v_f_2742_, lean_object* v___y_2743_){
_start:
{
return l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___redArg(v_map_2741_, v_f_2742_, v___y_2743_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0___boxed(lean_object* v_00_u03b2_2747_, lean_object* v_map_2748_, lean_object* v_f_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_){
_start:
{
lean_object* v_res_2752_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0(v_00_u03b2_2747_, v_map_2748_, v_f_2749_, v___y_2750_);
v_res_2752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2752_, 0, _res.v0);
}
lean_dec_ref(v___y_2750_);
lean_dec_ref(v_map_2748_);
return v_res_2752_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0___redArg(lean_object* v_map_2753_, lean_object* v_f_2754_, lean_object* v_init_2755_, lean_object* v___y_2756_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg(v_f_2754_, v_map_2753_, v_init_2755_, v___y_2756_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0___redArg___boxed(lean_object* v_map_2760_, lean_object* v_f_2761_, lean_object* v_init_2762_, lean_object* v___y_2763_, lean_object* v___y_2764_){
_start:
{
lean_object* v_res_2765_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0___redArg(v_map_2760_, v_f_2761_, v_init_2762_, v___y_2763_);
v_res_2765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2765_, 0, _res.v0);
}
lean_dec_ref(v___y_2763_);
lean_dec_ref(v_map_2760_);
return v_res_2765_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0(lean_object* v_00_u03c3_2766_, lean_object* v_00_u03b2_2767_, lean_object* v_map_2768_, lean_object* v_f_2769_, lean_object* v_init_2770_, lean_object* v___y_2771_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg(v_f_2769_, v_map_2768_, v_init_2770_, v___y_2771_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0___boxed(lean_object* v_00_u03c3_2775_, lean_object* v_00_u03b2_2776_, lean_object* v_map_2777_, lean_object* v_f_2778_, lean_object* v_init_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_){
_start:
{
lean_object* v_res_2782_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0(v_00_u03c3_2775_, v_00_u03b2_2776_, v_map_2777_, v_f_2778_, v_init_2779_, v___y_2780_);
v_res_2782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2782_, 0, _res.v0);
}
lean_dec_ref(v___y_2780_);
lean_dec_ref(v_map_2777_);
return v_res_2782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1(lean_object* v_00_u03c3_2783_, lean_object* v_00_u03b1_2784_, lean_object* v_00_u03b2_2785_, lean_object* v_f_2786_, lean_object* v_x_2787_, lean_object* v_x_2788_, lean_object* v___y_2789_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___redArg(v_f_2786_, v_x_2787_, v_x_2788_, v___y_2789_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_2793_, lean_object* v_00_u03b1_2794_, lean_object* v_00_u03b2_2795_, lean_object* v_f_2796_, lean_object* v_x_2797_, lean_object* v_x_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_){
_start:
{
lean_object* v_res_2801_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1(v_00_u03c3_2793_, v_00_u03b1_2794_, v_00_u03b2_2795_, v_f_2796_, v_x_2797_, v_x_2798_, v___y_2799_);
v_res_2801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2801_, 0, _res.v0);
}
lean_dec_ref(v___y_2799_);
lean_dec_ref(v_x_2797_);
return v_res_2801_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_2802_, lean_object* v_00_u03b2_2803_, lean_object* v_00_u03c3_2804_, lean_object* v_f_2805_, lean_object* v_as_2806_, size_t v_i_2807_, size_t v_stop_2808_, lean_object* v_b_2809_, lean_object* v___y_2810_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2805_, v_as_2806_, v_i_2807_, v_stop_2808_, v_b_2809_, v___y_2810_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2814_, lean_object* v_00_u03b2_2815_, lean_object* v_00_u03c3_2816_, lean_object* v_f_2817_, lean_object* v_as_2818_, lean_object* v_i_2819_, lean_object* v_stop_2820_, lean_object* v_b_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_){
_start:
{
size_t v_i_boxed_2824_; size_t v_stop_boxed_2825_; lean_object* v_res_2826_; 
v_i_boxed_2824_ = lean_unbox_usize(v_i_2819_);
lean_dec(v_i_2819_);
v_stop_boxed_2825_ = lean_unbox_usize(v_stop_2820_);
lean_dec(v_stop_2820_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_2814_, v_00_u03b2_2815_, v_00_u03c3_2816_, v_f_2817_, v_as_2818_, v_i_boxed_2824_, v_stop_boxed_2825_, v_b_2821_, v___y_2822_);
v_res_2826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2826_, 0, _res.v0);
}
lean_dec_ref(v___y_2822_);
lean_dec_ref(v_as_2818_);
return v_res_2826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03c3_2827_, lean_object* v_00_u03b1_2828_, lean_object* v_00_u03b2_2829_, lean_object* v_f_2830_, lean_object* v_keys_2831_, lean_object* v_vals_2832_, lean_object* v_heq_2833_, lean_object* v_i_2834_, lean_object* v_acc_2835_, lean_object* v___y_2836_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2830_, v_keys_2831_, v_vals_2832_, v_i_2834_, v_acc_2835_, v___y_2836_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03c3_2840_, lean_object* v_00_u03b1_2841_, lean_object* v_00_u03b2_2842_, lean_object* v_f_2843_, lean_object* v_keys_2844_, lean_object* v_vals_2845_, lean_object* v_heq_2846_, lean_object* v_i_2847_, lean_object* v_acc_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_){
_start:
{
lean_object* v_res_2851_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forM___at___00Lean_Server_handleOnDidChange_spec__0_spec__0_spec__1_spec__3(v_00_u03c3_2840_, v_00_u03b1_2841_, v_00_u03b2_2842_, v_f_2843_, v_keys_2844_, v_vals_2845_, v_heq_2846_, v_i_2847_, v_acc_2848_, v___y_2849_);
v_res_2851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2851_, 0, _res.v0);
}
lean_dec_ref(v___y_2849_);
lean_dec_ref(v_vals_2845_);
lean_dec_ref(v_keys_2844_);
return v_res_2851_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_handleLspRequest(lean_object* v_method_2854_, lean_object* v_params_2855_, lean_object* v_a_2856_){
_start:
{
uint8_t v___x_2858_; 
v___x_2858_ = l_Lean_Server_isStatefulLspRequestMethod(v_method_2854_);
if (v___x_2858_ == 0)
{
lean_object* v___y_2859_; uint8_t v___y_2860_; 
{
struct lean_results_1 _res = l_Lean_Server_lookupLspRequestHandler(v_method_2854_);
v___y_2859_ = _res.v0;
v___y_2860_ = _res.v1;
}
if (!lean_is_scalar(v___y_2859_))
{
lean_object* v_val_2867_; lean_object* v_handle_2868_; lean_object* v___x_2869_; 
v_val_2867_ = lean_ctor_get(v___y_2859_, 0);
lean_inc(v_val_2867_);
lean_dec_ref_known(v___y_2859_, 1);
v_handle_2868_ = lean_ctor_get(v_val_2867_, 1);
lean_inc_ref(v_handle_2868_);
lean_dec(v_val_2867_);
lean_inc_ref(v_a_2856_);
v___x_2869_ = lean_apply_3(v_handle_2868_, v_params_2855_, v_a_2856_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2869_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2869_);
lean_dec_ref(v___x_2869_);
return _res;
}
else
{
lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; uint8_t v_tag_2866_; 
lean_dec(v_params_2855_);
v___x_2861_ = ((lean_object*)(l_Lean_Server_handleLspRequest___closed__0));
v___x_2862_ = lean_string_append(v___x_2861_, v_method_2854_);
v___x_2863_ = ((lean_object*)(l_Lean_Server_handleLspRequest___closed__1));
v___x_2864_ = lean_string_append(v___x_2862_, v___x_2863_);
v___x_2865_ = l_Lean_Server_RequestError_internalError(v___x_2864_);
v_tag_2866_ = 1;
struct lean_results_1 _res = {v___x_2865_, v_tag_2866_};
return _res;
}
}
else
{
lean_object* v___x_2870_; 
v___x_2870_ = l_Lean_Server_lookupStatefulLspRequestHandler(v_method_2854_);
if (!lean_is_scalar(v___x_2870_))
{
lean_object* v_val_2877_; lean_object* v_handle_2878_; lean_object* v___x_2879_; 
v_val_2877_ = lean_ctor_get(v___x_2870_, 0);
lean_inc(v_val_2877_);
lean_dec_ref_known(v___x_2870_, 1);
v_handle_2878_ = lean_ctor_get(v_val_2877_, 2);
lean_inc_ref(v_handle_2878_);
lean_dec(v_val_2877_);
lean_inc_ref(v_a_2856_);
v___x_2879_ = lean_apply_3(v_handle_2878_, v_params_2855_, v_a_2856_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2879_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2879_);
lean_dec_ref(v___x_2879_);
return _res;
}
else
{
lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; uint8_t v_tag_2876_; 
lean_dec(v_params_2855_);
v___x_2871_ = ((lean_object*)(l_Lean_Server_handleLspRequest___closed__0));
v___x_2872_ = lean_string_append(v___x_2871_, v_method_2854_);
v___x_2873_ = ((lean_object*)(l_Lean_Server_handleLspRequest___closed__1));
v___x_2874_ = lean_string_append(v___x_2872_, v___x_2873_);
v___x_2875_ = l_Lean_Server_RequestError_internalError(v___x_2874_);
v_tag_2876_ = 1;
struct lean_results_1 _res = {v___x_2875_, v_tag_2876_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_handleLspRequest___boxed(lean_object* v_method_2880_, lean_object* v_params_2881_, lean_object* v_a_2882_, lean_object* v_a_2883_){
_start:
{
lean_object* v_res_2884_; 
{
struct lean_results_1 _res = l_Lean_Server_handleLspRequest(v_method_2880_, v_params_2881_, v_a_2882_);
v_res_2884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2884_, 0, _res.v0);
}
lean_dec_ref(v_a_2882_);
lean_dec_ref(v_method_2880_);
return v_res_2884_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_routeLspRequest(lean_object* v_method_2885_, lean_object* v_params_2886_){
_start:
{
uint8_t v___x_2888_; 
v___x_2888_ = l_Lean_Server_isStatefulLspRequestMethod(v_method_2885_);
if (v___x_2888_ == 0)
{
lean_object* v___y_2889_; uint8_t v___y_2890_; 
{
struct lean_results_1 _res = l_Lean_Server_lookupLspRequestHandler(v_method_2885_);
v___y_2889_ = _res.v0;
v___y_2890_ = _res.v1;
}
if (!lean_is_scalar(v___y_2889_))
{
lean_object* v_val_2894_; lean_object* v_fileSource_2895_; lean_object* v___x_2896_; uint8_t v_tag_2897_; 
v_val_2894_ = lean_ctor_get(v___y_2889_, 0);
lean_inc(v_val_2894_);
lean_dec_ref_known(v___y_2889_, 1);
v_fileSource_2895_ = lean_ctor_get(v_val_2894_, 0);
lean_inc_ref(v_fileSource_2895_);
lean_dec(v_val_2894_);
v___x_2896_ = lean_apply_1(v_fileSource_2895_, v_params_2886_);
v_tag_2897_ = 0;
struct lean_results_1 _res = {v___x_2896_, v_tag_2897_};
return _res;
}
else
{
lean_object* v___x_2891_; lean_object* v___x_2892_; uint8_t v_tag_2893_; 
lean_dec(v_params_2886_);
v___x_2891_ = l_Lean_Server_RequestError_methodNotFound(v_method_2885_);
v___x_2892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2892_, 0, v___x_2891_);
v_tag_2893_ = 0;
struct lean_results_1 _res = {v___x_2892_, v_tag_2893_};
return _res;
}
}
else
{
lean_object* v___x_2898_; 
v___x_2898_ = l_Lean_Server_lookupStatefulLspRequestHandler(v_method_2885_);
if (!lean_is_scalar(v___x_2898_))
{
lean_object* v_val_2902_; lean_object* v_fileSource_2903_; lean_object* v___x_2904_; uint8_t v_tag_2905_; 
v_val_2902_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_val_2902_);
lean_dec_ref_known(v___x_2898_, 1);
v_fileSource_2903_ = lean_ctor_get(v_val_2902_, 0);
lean_inc_ref(v_fileSource_2903_);
lean_dec(v_val_2902_);
v___x_2904_ = lean_apply_1(v_fileSource_2903_, v_params_2886_);
v_tag_2905_ = 0;
struct lean_results_1 _res = {v___x_2904_, v_tag_2905_};
return _res;
}
else
{
lean_object* v___x_2899_; lean_object* v___x_2900_; uint8_t v_tag_2901_; 
lean_dec(v_params_2886_);
v___x_2899_ = l_Lean_Server_RequestError_methodNotFound(v_method_2885_);
v___x_2900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2900_, 0, v___x_2899_);
v_tag_2901_ = 0;
struct lean_results_1 _res = {v___x_2900_, v_tag_2901_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_routeLspRequest___boxed(lean_object* v_method_2906_, lean_object* v_params_2907_, lean_object* v_a_2908_){
_start:
{
lean_object* v_res_2909_; 
{
struct lean_results_1 _res = l_Lean_Server_routeLspRequest(v_method_2906_, v_params_2907_);
v_res_2909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2909_, 0, _res.v0);
}
lean_dec_ref(v_method_2906_);
return v_res_2909_;
}
}
lean_object* runtime_initialize_Lean_Server_RequestCancellation(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_FileSource(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_FileWorker_Utils(uint8_t builtin);
lean_object* runtime_initialize_Std_Sync_Mutex(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Requests(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_RequestCancellation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_FileSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_FileWorker_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_Mutex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_3846811639____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Server_requestHandlers = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Server_requestHandlers);
lean_dec_ref(res);
res = l___private_Lean_Server_Requests_0__Lean_Server_initFn_00___x40_Lean_Server_Requests_2517033524____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Server_statefulRequestHandlers = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Server_statefulRequestHandlers);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Requests(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_RequestCancellation(uint8_t builtin);
lean_object* initialize_Lean_Server_FileSource(uint8_t builtin);
lean_object* initialize_Lean_Server_FileWorker_Utils(uint8_t builtin);
lean_object* initialize_Std_Sync_Mutex(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Requests(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_RequestCancellation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_FileSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_FileWorker_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Sync_Mutex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Requests(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Requests(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Requests(builtin);
}
#ifdef __cplusplus
}
#endif
