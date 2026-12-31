// Lean compiler output
// Module: Std.Http.Server.Connection
// Imports: public import Std.Async.TCP public import Std.Async.ContextAsync public import Std.Http.Transport public import Std.Http.Transport.Outbox public import Std.Http.Protocol.H1 public import Std.Http.Server.Config public import Std.Http.Server.Driver public import Std.Http.Server.Handler import Std.Async.Watchdog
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
extern lean_object* l_instMonadBaseIO;
lean_object* l_Std_Http_Internal_Outbox_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_IO_Error_isCanceled(lean_object*);
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___redArg(lean_object*);
lean_object* l_Std_Http_Internal_Outbox_awaitWritten___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_Http_Internal_Outbox_failed___redArg(lean_object*);
lean_object* l_Std_Http_Internal_Outbox_awaitIdle___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Async_EAsync_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_Functor_discard(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Channel_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Function_comp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Async_BaseAsync_toRawBaseIO___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_as_task(lean_object*, lean_object*);
lean_object* lean_task_bind(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Channel_send___redArg(lean_object*, lean_object*);
lean_object* l_Std_CloseableChannel_new___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Std_Async_EAsync_instMonad___redArg();
lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
lean_object* l_Std_Async_BaseAsync_lift___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Mutex_atomically___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_Body_Stream_offer(lean_object*, lean_object*, uint8_t, uint8_t);
uint8_t l_Std_Http_Body_instBEqLength_beq(lean_object*, lean_object*);
lean_object* l_Std_Http_Body_Stream_closeWithError(lean_object*, lean_object*);
lean_object* l_Std_Http_Body_Stream_close(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_io_basemutex_unlock(lean_object*);
lean_object* lean_io_basemutex_lock(lean_object*);
lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Http_Body_mkStream();
lean_object* l_Std_Async_Async_ofTask___boxed(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Std_CancellationToken_selector(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Std_Async_Selectable_one___redArg(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Std_Async_Selector_sleep(lean_object*);
lean_object* lean_io_mono_ms_now();
lean_object* l_Std_Async_EAsync_forInCursorSync___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Std_Http_Server_Driver_writesBody(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Channel_recvSelector___redArg(lean_object*, lean_object*);
extern lean_object* l_Std_Http_Headers_empty;
uint8_t l_Std_Http_Server_Driver_State_asksContinue(lean_object*);
lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg(lean_object*);
uint8_t l_Std_Async_Watchdog_hasFired(lean_object*);
lean_object* l_Std_CancellationToken_getCancellationReason(lean_object*);
uint8_t l_Std_Async_Watchdog_disarm(lean_object*);
lean_object* l_Std_Http_Server_Driver_sources(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Function_const___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* l_Std_Http_Body_Stream_interestSelector(lean_object*);
lean_object* l_Std_Http_Internal_Outbox_lateSelector___redArg(lean_object*);
lean_object* l_Std_Async_Watchdog_armUntil(lean_object*, lean_object*);
lean_object* l_Std_Async_Watchdog_arm(lean_object*, lean_object*);
lean_object* l_Std_Http_Internal_Outbox_idle_x3f___redArg(lean_object*);
lean_object* l_Std_Async_Watchdog_armAfter___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_Http_Server_Driver_State_readsBodyState(lean_object*);
lean_object* l_Std_Http_Body_Stream_hasInterest(lean_object*);
lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Http_Server_Driver_init(lean_object*);
lean_object* l_Std_Http_Server_Driver_step(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Std_Http_Server_Driver_State_isClosed(lean_object*);
uint8_t l_Std_Http_Server_Driver_State_waits(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_get_current_time();
lean_object* l_Std_Http_Internal_Outbox_stop___redArg(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_Http_Internal_Outbox_new___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_CancellationContext_cancel(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_mk_empty_byte_array(lean_object*);
lean_object* l_ByteArray_mkIterator(lean_object*);
lean_object* l_Std_Http_Config_toH1Config(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Std_Async_Watchdog_new(lean_object*);
lean_object* l_Std_CancellationContext_fork(lean_object*);
lean_object* lean_uv_ntop_v4(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_uint16_to_nat(uint16_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_uv_ntop_v6(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Server_instImpl___closed__0_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Std_Http_Server_instImpl___closed__0_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_ = (const lean_object*)&l_Std_Http_Server_instImpl___closed__0_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value;
static const lean_string_object l_Std_Http_Server_instImpl___closed__1_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Http"};
static const lean_object* l_Std_Http_Server_instImpl___closed__1_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_ = (const lean_object*)&l_Std_Http_Server_instImpl___closed__1_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value;
static const lean_string_object l_Std_Http_Server_instImpl___closed__2_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Server"};
static const lean_object* l_Std_Http_Server_instImpl___closed__2_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_ = (const lean_object*)&l_Std_Http_Server_instImpl___closed__2_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value;
static const lean_string_object l_Std_Http_Server_instImpl___closed__3_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "RemoteAddr"};
static const lean_object* l_Std_Http_Server_instImpl___closed__3_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_ = (const lean_object*)&l_Std_Http_Server_instImpl___closed__3_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value;
static const lean_ctor_object l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Server_instImpl___closed__0_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value_aux_0),((lean_object*)&l_Std_Http_Server_instImpl___closed__1_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(62, 74, 245, 198, 196, 207, 141, 173)}};
static const lean_ctor_object l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value_aux_1),((lean_object*)&l_Std_Http_Server_instImpl___closed__2_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(3, 137, 82, 156, 27, 230, 60, 168)}};
static const lean_ctor_object l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value_aux_2),((lean_object*)&l_Std_Http_Server_instImpl___closed__3_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(136, 13, 149, 223, 202, 48, 50, 45)}};
static const lean_object* l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_ = (const lean_object*)&l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value;
LEAN_EXPORT const lean_object* l_Std_Http_Server_instImpl_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8_ = (const lean_object*)&l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value;
LEAN_EXPORT const lean_object* l_Std_Http_Server_instTypeNameRemoteAddr = (const lean_object*)&l_Std_Http_Server_instImpl___closed__4_00___x40_Std_Http_Server_Connection_3058719504____hygCtx___hyg_8__value;
static const lean_string_object l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__0 = (const lean_object*)&l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__0_value;
static const lean_string_object l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__1 = (const lean_object*)&l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__1_value;
static const lean_string_object l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "]:"};
static const lean_object* l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__2 = (const lean_object*)&l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Http_Server_instToStringRemoteAddr___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_instToStringRemoteAddr___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_Server_instToStringRemoteAddr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Server_instToStringRemoteAddr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Server_instToStringRemoteAddr___closed__0 = (const lean_object*)&l_Std_Http_Server_instToStringRemoteAddr___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Server_instToStringRemoteAddr = (const lean_object*)&l_Std_Http_Server_instToStringRemoteAddr___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_input_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_input_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_response_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_response_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_writeDue_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_writeDue_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_cancelled_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_cancelled_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___closed__0 = (const lean_object*)&l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__0_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__1_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5___boxed, .m_arity = 5, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__1_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4(uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__0_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger(lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__5(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__1_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__5, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__2_value;
static lean_once_cell_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3;
static lean_once_cell_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_lift___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__5 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__5_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__6 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__6_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__6_value),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__5_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__7 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__7_value;
static lean_once_cell_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadFinally___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__9 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__9_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__0_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__8(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(10) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__0_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__1_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_const___boxed, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map___boxed, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__0_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__2_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__3 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__3_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__3_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__4 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__4_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__19(lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__1_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__2_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__3, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__3 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__3_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__4 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__4_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__5 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__5_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__8, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__6 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__6_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__7 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__7_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__8 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__8_value;
static lean_once_cell_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__19, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__10 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__10_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_comp, .m_arity = 6, .m_num_fixed = 5, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__3_value),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__10_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_comp, .m_arity = 6, .m_num_fixed = 5, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__4_value),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__12 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__12_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 8}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9(uint8_t, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__6_value),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__0_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__1_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__1_value),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__5_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__2_value;
static lean_once_cell_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3;
static lean_once_cell_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13___boxed(lean_object**);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__1_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_Http_Server_serveConnection___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1;
static lean_once_cell_t l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2;
static const lean_ctor_object l_Std_Http_Server_serveConnection___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__3 = (const lean_object*)&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__3_value;
static lean_once_cell_t l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4;
static const lean_array_object l_Std_Http_Server_serveConnection___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__5 = (const lean_object*)&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__5_value;
static const lean_ctor_object l_Std_Http_Server_serveConnection___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__6 = (const lean_object*)&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__6_value;
static lean_once_cell_t l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7;
static const lean_ctor_object l_Std_Http_Server_serveConnection___redArg___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 8, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__8 = (const lean_object*)&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__8_value;
static lean_once_cell_t l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9;
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_instToStringRemoteAddr___lam__0(lean_object* v_addr_15_){
_start:
{
if (lean_ptr_tag(v_addr_15_) == 0)
{
lean_object* v_addr_16_; lean_object* v_addr_17_; uint16_t v_port_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v_addr_16_ = lean_ctor_get(v_addr_15_, 0);
v_addr_17_ = lean_ctor_get(v_addr_16_, 0);
v_port_18_ = lean_ctor_get_uint16(v_addr_16_, sizeof(void*)*1);
v___x_19_ = lean_uv_ntop_v4(v_addr_17_);
v___x_20_ = ((lean_object*)(l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__0));
v___x_21_ = lean_string_append(v___x_19_, v___x_20_);
v___x_22_ = lean_uint16_to_nat(v_port_18_);
v___x_23_ = l_Nat_reprFast(v___x_22_);
v___x_24_ = lean_string_append(v___x_21_, v___x_23_);
lean_dec_ref(v___x_23_);
return v___x_24_;
}
else
{
lean_object* v_addr_25_; lean_object* v_addr_26_; uint16_t v_port_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v_addr_25_ = lean_ctor_get(v_addr_15_, 0);
v_addr_26_ = lean_ctor_get(v_addr_25_, 0);
v_port_27_ = lean_ctor_get_uint16(v_addr_25_, sizeof(void*)*1);
v___x_28_ = ((lean_object*)(l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__1));
v___x_29_ = lean_uv_ntop_v6(v_addr_26_);
v___x_30_ = lean_string_append(v___x_28_, v___x_29_);
lean_dec_ref(v___x_29_);
v___x_31_ = ((lean_object*)(l_Std_Http_Server_instToStringRemoteAddr___lam__0___closed__2));
v___x_32_ = lean_string_append(v___x_30_, v___x_31_);
v___x_33_ = lean_uint16_to_nat(v_port_27_);
v___x_34_ = l_Nat_reprFast(v___x_33_);
v___x_35_ = lean_string_append(v___x_32_, v___x_34_);
lean_dec_ref(v___x_34_);
return v___x_35_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_instToStringRemoteAddr___lam__0___boxed(lean_object* v_addr_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Std_Http_Server_instToStringRemoteAddr___lam__0(v_addr_36_);
lean_dec_ref(v_addr_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl___redArg(lean_object* v_x_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = lean_obj_tag_nat(v_x_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl___redArg___boxed(lean_object* v_x_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl___redArg(v_x_42_);
lean_dec(v_x_42_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl(lean_object* v_00_u03b2_44_, lean_object* v_x_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = lean_obj_tag_nat(v_x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl___boxed(lean_object* v_00_u03b2_47_, lean_object* v_x_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorIdx___impl(v_00_u03b2_47_, v_x_48_);
lean_dec(v_x_48_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(lean_object* v_t_50_, lean_object* v_k_51_){
_start:
{
switch(lean_obj_tag(v_t_50_))
{
case 0:
{
lean_object* v_input_52_; lean_object* v___x_53_; 
v_input_52_ = lean_ctor_get(v_t_50_, 0);
lean_inc(v_input_52_);
lean_dec_ref_known(v_t_50_, 1);
v___x_53_ = lean_apply_1(v_k_51_, v_input_52_);
return v___x_53_;
}
case 1:
{
lean_object* v_result_54_; lean_object* v___x_55_; 
v_result_54_ = lean_ctor_get(v_t_50_, 0);
lean_inc_ref(v_result_54_);
lean_dec_ref_known(v_t_50_, 1);
v___x_55_ = lean_apply_1(v_k_51_, v_result_54_);
return v___x_55_;
}
default: 
{
lean_dec(v_t_50_);
return v_k_51_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim(lean_object* v_00_u03b2_56_, lean_object* v_motive_57_, lean_object* v_ctorIdx_58_, lean_object* v_t_59_, lean_object* v_h_60_, lean_object* v_k_61_){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(v_t_59_, v_k_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___boxed(lean_object* v_00_u03b2_63_, lean_object* v_motive_64_, lean_object* v_ctorIdx_65_, lean_object* v_t_66_, lean_object* v_h_67_, lean_object* v_k_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim(v_00_u03b2_63_, v_motive_64_, v_ctorIdx_65_, v_t_66_, v_h_67_, v_k_68_);
lean_dec(v_ctorIdx_65_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_input_elim___redArg(lean_object* v_t_70_, lean_object* v_input_71_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(v_t_70_, v_input_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_input_elim(lean_object* v_00_u03b2_73_, lean_object* v_motive_74_, lean_object* v_t_75_, lean_object* v_h_76_, lean_object* v_input_77_){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(v_t_75_, v_input_77_);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_response_elim___redArg(lean_object* v_t_79_, lean_object* v_response_80_){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(v_t_79_, v_response_80_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_response_elim(lean_object* v_00_u03b2_82_, lean_object* v_motive_83_, lean_object* v_t_84_, lean_object* v_h_85_, lean_object* v_response_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(v_t_84_, v_response_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_writeDue_elim___redArg(lean_object* v_t_88_, lean_object* v_writeDue_89_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(v_t_88_, v_writeDue_89_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_writeDue_elim(lean_object* v_00_u03b2_91_, lean_object* v_motive_92_, lean_object* v_t_93_, lean_object* v_h_94_, lean_object* v_writeDue_95_){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(v_t_93_, v_writeDue_95_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_cancelled_elim___redArg(lean_object* v_t_97_, lean_object* v_cancelled_98_){
_start:
{
lean_object* v___x_99_; 
v___x_99_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(v_t_97_, v_cancelled_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_cancelled_elim(lean_object* v_00_u03b2_100_, lean_object* v_motive_101_, lean_object* v_t_102_, lean_object* v_h_103_, lean_object* v_cancelled_104_){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_Woke_ctorElim___redArg(v_t_102_, v_cancelled_104_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0(lean_object* v_x_110_){
_start:
{
if (lean_ptr_tag(v_x_110_) == 0)
{
lean_object* v___x_112_; 
lean_dec_ref_known(v_x_110_, 1);
v___x_112_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_112_;
}
else
{
lean_object* v___x_113_; 
v___x_113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_113_, 0, v_x_110_);
return v___x_113_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___boxed(lean_object* v_x_114_, lean_object* v___y_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0(v_x_114_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(lean_object* v_inst_118_, lean_object* v_handler_119_, lean_object* v_error_120_){
_start:
{
uint8_t v___x_122_; 
v___x_122_ = l_IO_Error_isCanceled(v_error_120_);
if (v___x_122_ == 0)
{
lean_object* v_onFailure_123_; lean_object* v___f_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v_onFailure_123_ = lean_ctor_get(v_inst_118_, 2);
lean_inc_ref(v_onFailure_123_);
lean_dec_ref(v_inst_118_);
v___f_124_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___closed__0));
v___x_125_ = lean_unsigned_to_nat(0u);
v___x_126_ = lean_apply_3(v_onFailure_123_, v_handler_119_, v_error_120_, lean_box(0));
v___x_127_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_125_, v___x_122_, v___x_126_, v___f_124_);
return v___x_127_;
}
else
{
lean_object* v___x_128_; 
lean_dec(v_error_120_);
lean_dec(v_handler_119_);
lean_dec_ref(v_inst_118_);
v___x_128_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_128_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___boxed(lean_object* v_inst_129_, lean_object* v_handler_130_, lean_object* v_error_131_, lean_object* v_a_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_129_, v_handler_130_, v_error_131_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure(lean_object* v_00_u03c3_134_, lean_object* v_inst_135_, lean_object* v_handler_136_, lean_object* v_error_137_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_135_, v_handler_136_, v_error_137_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___boxed(lean_object* v_00_u03c3_140_, lean_object* v_inst_141_, lean_object* v_handler_142_, lean_object* v_error_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure(v_00_u03c3_140_, v_inst_141_, v_handler_142_, v_error_143_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0(lean_object* v_inst_146_, lean_object* v_handler_147_, lean_object* v_x_148_){
_start:
{
if (lean_ptr_tag(v_x_148_) == 0)
{
lean_object* v_a_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_158_; 
lean_dec(v_handler_147_);
lean_dec_ref(v_inst_146_);
v_a_150_ = lean_ctor_get(v_x_148_, 0);
v_isSharedCheck_158_ = !lean_is_exclusive(v_x_148_);
if (v_isSharedCheck_158_ == 0)
{
v___x_152_ = v_x_148_;
v_isShared_153_ = v_isSharedCheck_158_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_a_150_);
lean_dec(v_x_148_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_158_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v___x_155_; 
if (v_isShared_153_ == 0)
{
v___x_155_ = v___x_152_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v_a_150_);
v___x_155_ = v_reuseFailAlloc_157_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
lean_object* v___x_156_; 
v___x_156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
return v___x_156_;
}
}
}
else
{
lean_object* v_a_159_; 
v_a_159_ = lean_ctor_get(v_x_148_, 0);
lean_inc(v_a_159_);
lean_dec_ref_known(v_x_148_, 1);
if (lean_obj_tag(v_a_159_) == 1)
{
lean_object* v_val_160_; lean_object* v___x_161_; 
v_val_160_ = lean_ctor_get(v_a_159_, 0);
lean_inc(v_val_160_);
lean_dec_ref_known(v_a_159_, 1);
v___x_161_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_146_, v_handler_147_, v_val_160_);
return v___x_161_;
}
else
{
lean_object* v___x_162_; 
lean_dec(v_a_159_);
lean_dec(v_handler_147_);
lean_dec_ref(v_inst_146_);
v___x_162_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_162_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0___boxed(lean_object* v_inst_163_, lean_object* v_handler_164_, lean_object* v_x_165_, lean_object* v___y_166_){
_start:
{
lean_object* v_res_167_; 
v_res_167_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0(v_inst_163_, v_handler_164_, v_x_165_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(lean_object* v_inst_168_, lean_object* v_handler_169_, lean_object* v_outbox_170_){
_start:
{
lean_object* v___f_172_; lean_object* v___x_173_; uint8_t v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___f_172_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_172_, 0, v_inst_168_);
lean_closure_set(v___f_172_, 1, v_handler_169_);
v___x_173_ = lean_unsigned_to_nat(0u);
v___x_174_ = 0;
v___x_175_ = l_Std_Http_Internal_Outbox_takeError_x3f___redArg(v_outbox_170_);
v___x_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
v___x_177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_177_, 0, v___x_176_);
v___x_178_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_173_, v___x_174_, v___x_177_, v___f_172_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___boxed(lean_object* v_inst_179_, lean_object* v_handler_180_, lean_object* v_outbox_181_, lean_object* v_a_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(v_inst_179_, v_handler_180_, v_outbox_181_);
lean_dec_ref(v_outbox_181_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure(lean_object* v_00_u03c3_184_, lean_object* v_00_u03b1_185_, lean_object* v_inst_186_, lean_object* v_handler_187_, lean_object* v_outbox_188_){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(v_inst_186_, v_handler_187_, v_outbox_188_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___boxed(lean_object* v_00_u03c3_191_, lean_object* v_00_u03b1_192_, lean_object* v_inst_193_, lean_object* v_handler_194_, lean_object* v_outbox_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure(v_00_u03c3_191_, v_00_u03b1_192_, v_inst_193_, v_handler_194_, v_outbox_195_);
lean_dec_ref(v_outbox_195_);
return v_res_197_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0(lean_object* v_x_198_, lean_object* v_x_199_){
_start:
{
if (!lean_is_scalar(v_x_198_))
{
if (!lean_is_scalar(v_x_199_))
{
lean_object* v_val_203_; lean_object* v_val_204_; uint8_t v___x_205_; 
v_val_203_ = lean_ctor_get(v_x_198_, 0);
v_val_204_ = lean_ctor_get(v_x_199_, 0);
v___x_205_ = l_Std_Http_Body_instBEqLength_beq(v_val_203_, v_val_204_);
return v___x_205_;
}
else
{
uint8_t v___x_202_; 
v___x_202_ = 0;
return v___x_202_;
}
}
else
{
if (!lean_is_scalar(v_x_199_))
{
uint8_t v___x_201_; 
v___x_201_ = 0;
return v___x_201_;
}
else
{
uint8_t v___x_200_; 
v___x_200_ = 1;
return v___x_200_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0___boxed(lean_object* v_x_206_, lean_object* v_x_207_){
_start:
{
uint8_t v_res_208_; lean_object* v_r_209_; 
v_res_208_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0(v_x_206_, v_x_207_);
lean_dec(v_x_207_);
lean_dec(v_x_206_);
v_r_209_ = lean_box(v_res_208_);
return v_r_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0(lean_object* v___y_210_){
_start:
{
if (lean_ptr_tag(v___y_210_) == 0)
{
lean_object* v_a_211_; uint8_t v_tag_212_; 
v_a_211_ = lean_ctor_get(v___y_210_, 0);
v_tag_212_ = 0;
lean_inc(v_a_211_);
struct lean_results_1 _res = {v_a_211_, v_tag_212_};
return _res;
}
else
{
lean_object* v_a_213_; lean_object* v_fst_214_; uint8_t v_tag_215_; 
v_a_213_ = lean_ctor_get(v___y_210_, 0);
v_fst_214_ = lean_ctor_get(v_a_213_, 0);
v_tag_215_ = 1;
lean_inc(v_fst_214_);
struct lean_results_1 _res = {v_fst_214_, v_tag_215_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0___boxed(lean_object* v___y_216_){
_start:
{
lean_object* v_res_217_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0(v___y_216_);
v_res_217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_217_, 0, _res.v0);
}
lean_dec_ref(v___y_216_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1(lean_object* v_mutex_218_, lean_object* v_x_219_){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_221_ = lean_io_basemutex_unlock(v_mutex_218_);
v___x_222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_222_, 0, v___x_221_);
v___x_223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1___boxed(lean_object* v_mutex_224_, lean_object* v_x_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1(v_mutex_224_, v_x_225_);
lean_dec(v_x_225_);
lean_dec(v_mutex_224_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2(lean_object* v_k_228_, lean_object* v_ref_229_, lean_object* v_x_230_){
_start:
{
if (lean_ptr_tag(v_x_230_) == 0)
{
lean_object* v_a_232_; lean_object* v___x_234_; uint8_t v_isShared_235_; uint8_t v_isSharedCheck_240_; 
lean_dec(v_ref_229_);
lean_dec_ref(v_k_228_);
v_a_232_ = lean_ctor_get(v_x_230_, 0);
v_isSharedCheck_240_ = !lean_is_exclusive(v_x_230_);
if (v_isSharedCheck_240_ == 0)
{
v___x_234_ = v_x_230_;
v_isShared_235_ = v_isSharedCheck_240_;
goto v_resetjp_233_;
}
else
{
lean_inc(v_a_232_);
lean_dec(v_x_230_);
v___x_234_ = lean_box(0);
v_isShared_235_ = v_isSharedCheck_240_;
goto v_resetjp_233_;
}
v_resetjp_233_:
{
lean_object* v___x_237_; 
if (v_isShared_235_ == 0)
{
v___x_237_ = v___x_234_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v_a_232_);
v___x_237_ = v_reuseFailAlloc_239_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
lean_object* v___x_238_; 
v___x_238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
return v___x_238_;
}
}
}
else
{
lean_object* v___x_241_; 
lean_dec_ref_known(v_x_230_, 1);
v___x_241_ = lean_apply_2(v_k_228_, v_ref_229_, lean_box(0));
return v___x_241_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2___boxed(lean_object* v_k_242_, lean_object* v_ref_243_, lean_object* v_x_244_, lean_object* v___y_245_){
_start:
{
lean_object* v_res_246_; 
v_res_246_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2(v_k_242_, v_ref_243_, v_x_244_);
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3(lean_object* v_mutex_247_, lean_object* v___f_248_){
_start:
{
lean_object* v___x_250_; uint8_t v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_250_ = lean_unsigned_to_nat(0u);
v___x_251_ = 0;
v___x_252_ = lean_io_basemutex_lock(v_mutex_247_);
v___x_253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
v___x_254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
v___x_255_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_250_, v___x_251_, v___x_254_, v___f_248_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3___boxed(lean_object* v_mutex_256_, lean_object* v___f_257_, lean_object* v___y_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3(v_mutex_256_, v___f_257_);
lean_dec(v_mutex_256_);
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(lean_object* v_mutex_261_, lean_object* v_k_262_){
_start:
{
lean_object* v_ref_264_; lean_object* v_mutex_265_; lean_object* v___f_266_; lean_object* v___f_267_; lean_object* v___f_268_; lean_object* v___f_269_; lean_object* v___x_270_; uint8_t v___x_271_; lean_object* v___x_272_; lean_object* v___y_274_; 
v_ref_264_ = lean_ctor_get(v_mutex_261_, 0);
lean_inc(v_ref_264_);
v_mutex_265_ = lean_ctor_get(v_mutex_261_, 1);
lean_inc_n(v_mutex_265_, 2);
lean_dec_ref(v_mutex_261_);
v___f_266_ = ((lean_object*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___closed__0));
v___f_267_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_267_, 0, v_mutex_265_);
v___f_268_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_268_, 0, v_k_262_);
lean_closure_set(v___f_268_, 1, v_ref_264_);
v___f_269_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_269_, 0, v_mutex_265_);
lean_closure_set(v___f_269_, 1, v___f_268_);
v___x_270_ = lean_unsigned_to_nat(0u);
v___x_271_ = 0;
v___x_272_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_269_, v___f_267_, v___x_270_, v___x_271_);
if (lean_ptr_tag(v___x_272_) == 0)
{
lean_object* v_a_276_; 
v_a_276_ = lean_ctor_get(v___x_272_, 0);
lean_inc(v_a_276_);
lean_dec_ref_known(v___x_272_, 1);
if (lean_obj_tag(v_a_276_) == 0)
{
lean_object* v_a_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_284_; 
v_a_277_ = lean_ctor_get(v_a_276_, 0);
v_isSharedCheck_284_ = !lean_is_exclusive(v_a_276_);
if (v_isSharedCheck_284_ == 0)
{
v___x_279_ = v_a_276_;
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_a_277_);
lean_dec(v_a_276_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_282_; 
if (v_isShared_280_ == 0)
{
v___x_282_ = v___x_279_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_a_277_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
v___y_274_ = v___x_282_;
goto v___jp_273_;
}
}
}
else
{
lean_object* v_a_285_; lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_293_; 
v_a_285_ = lean_ctor_get(v_a_276_, 0);
v_isSharedCheck_293_ = !lean_is_exclusive(v_a_276_);
if (v_isSharedCheck_293_ == 0)
{
v___x_287_ = v_a_276_;
v_isShared_288_ = v_isSharedCheck_293_;
goto v_resetjp_286_;
}
else
{
lean_inc(v_a_285_);
lean_dec(v_a_276_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_293_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v_fst_289_; lean_object* v___x_291_; 
v_fst_289_ = lean_ctor_get(v_a_285_, 0);
lean_inc(v_fst_289_);
lean_dec(v_a_285_);
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 0, v_fst_289_);
v___x_291_ = v___x_287_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v_fst_289_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
v___y_274_ = v___x_291_;
goto v___jp_273_;
}
}
}
}
else
{
lean_object* v_a_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_302_; 
v_a_294_ = lean_ctor_get(v___x_272_, 0);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_272_);
if (v_isSharedCheck_302_ == 0)
{
v___x_296_ = v___x_272_;
v_isShared_297_ = v_isSharedCheck_302_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_a_294_);
lean_dec(v___x_272_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_302_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v___x_298_; lean_object* v___x_300_; 
v___x_298_ = lean_task_map(v___f_266_, v_a_294_, v___x_270_, v___x_271_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 0, v___x_298_);
v___x_300_ = v___x_296_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
}
}
}
v___jp_273_:
{
lean_object* v___x_275_; 
v___x_275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_275_, 0, v___y_274_);
return v___x_275_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___boxed(lean_object* v_mutex_303_, lean_object* v_k_304_, lean_object* v___y_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_mutex_303_, v_k_304_);
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1(lean_object* v_00_u03b1_307_, lean_object* v_00_u03b2_308_, lean_object* v_mutex_309_, lean_object* v_k_310_){
_start:
{
lean_object* v___x_312_; 
v___x_312_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_mutex_309_, v_k_310_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___boxed(lean_object* v_00_u03b1_313_, lean_object* v_00_u03b2_314_, lean_object* v_mutex_315_, lean_object* v_k_316_, lean_object* v___y_317_){
_start:
{
lean_object* v_res_318_; 
v_res_318_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1(v_00_u03b1_313_, v_00_u03b2_314_, v_mutex_315_, v_k_316_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0(lean_object* v_x_319_){
_start:
{
if (lean_ptr_tag(v_x_319_) == 0)
{
lean_object* v_a_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_329_; 
v_a_321_ = lean_ctor_get(v_x_319_, 0);
v_isSharedCheck_329_ = !lean_is_exclusive(v_x_319_);
if (v_isSharedCheck_329_ == 0)
{
v___x_323_ = v_x_319_;
v_isShared_324_ = v_isSharedCheck_329_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_a_321_);
lean_dec(v_x_319_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_329_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_326_; 
if (v_isShared_324_ == 0)
{
v___x_326_ = v___x_323_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v_a_321_);
v___x_326_ = v_reuseFailAlloc_328_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_327_; 
v___x_327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
return v___x_327_;
}
}
}
else
{
lean_object* v_a_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_339_; 
v_a_330_ = lean_ctor_get(v_x_319_, 0);
v_isSharedCheck_339_ = !lean_is_exclusive(v_x_319_);
if (v_isSharedCheck_339_ == 0)
{
v___x_332_ = v_x_319_;
v_isShared_333_ = v_isSharedCheck_339_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_a_330_);
lean_dec(v_x_319_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_339_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v_knownSize_334_; lean_object* v___x_336_; 
v_knownSize_334_ = lean_ctor_get(v_a_330_, 5);
lean_inc(v_knownSize_334_);
lean_dec(v_a_330_);
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 0, v_knownSize_334_);
v___x_336_ = v___x_332_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_knownSize_334_);
v___x_336_ = v_reuseFailAlloc_338_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
lean_object* v___x_337_; 
v___x_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
return v___x_337_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0___boxed(lean_object* v_x_340_, lean_object* v___y_341_){
_start:
{
lean_object* v_res_342_; 
v_res_342_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0(v_x_340_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1(lean_object* v_reason_347_, lean_object* v_stream_348_, lean_object* v_x_349_){
_start:
{
if (lean_ptr_tag(v_x_349_) == 0)
{
lean_object* v_a_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_359_; 
lean_dec_ref(v_stream_348_);
lean_dec_ref(v_reason_347_);
v_a_351_ = lean_ctor_get(v_x_349_, 0);
v_isSharedCheck_359_ = !lean_is_exclusive(v_x_349_);
if (v_isSharedCheck_359_ == 0)
{
v___x_353_ = v_x_349_;
v_isShared_354_ = v_isSharedCheck_359_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_a_351_);
lean_dec(v_x_349_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_359_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_356_; 
if (v_isShared_354_ == 0)
{
v___x_356_ = v___x_353_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_a_351_);
v___x_356_ = v_reuseFailAlloc_358_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
lean_object* v___x_357_; 
v___x_357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
return v___x_357_;
}
}
}
else
{
lean_object* v_a_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v_a_360_ = lean_ctor_get(v_x_349_, 0);
lean_inc(v_a_360_);
lean_dec_ref_known(v_x_349_, 1);
v___x_361_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__1));
v___x_362_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0(v_a_360_, v___x_361_);
lean_dec(v_a_360_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_363_, 0, v_reason_347_);
v___x_364_ = l_Std_Http_Body_Stream_closeWithError(v_stream_348_, v___x_363_);
return v___x_364_;
}
else
{
lean_object* v___x_365_; 
lean_dec_ref(v_reason_347_);
v___x_365_ = l_Std_Http_Body_Stream_close(v_stream_348_);
return v___x_365_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___boxed(lean_object* v_reason_366_, lean_object* v_stream_367_, lean_object* v_x_368_, lean_object* v___y_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1(v_reason_366_, v_stream_367_, v_x_368_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2(lean_object* v___x_371_, uint8_t v_a_372_, lean_object* v___f_373_, lean_object* v___y_374_){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_376_ = lean_st_ref_get(v___y_374_);
v___x_377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
v___x_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
v___x_379_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_371_, v_a_372_, v___x_378_, v___f_373_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2___boxed(lean_object* v___x_380_, lean_object* v_a_381_, lean_object* v___f_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
uint8_t v_a_1350__boxed_385_; lean_object* v_res_386_; 
v_a_1350__boxed_385_ = lean_unbox(v_a_381_);
v_res_386_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2(v___x_380_, v_a_1350__boxed_385_, v___f_382_, v___y_383_);
lean_dec(v___y_383_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3(lean_object* v___f_387_, lean_object* v_stream_388_, lean_object* v___f_389_, lean_object* v_x_390_){
_start:
{
if (lean_ptr_tag(v_x_390_) == 0)
{
lean_object* v_a_392_; lean_object* v___x_394_; uint8_t v_isShared_395_; uint8_t v_isSharedCheck_400_; 
lean_dec_ref(v___f_389_);
lean_dec_ref(v_stream_388_);
lean_dec_ref(v___f_387_);
v_a_392_ = lean_ctor_get(v_x_390_, 0);
v_isSharedCheck_400_ = !lean_is_exclusive(v_x_390_);
if (v_isSharedCheck_400_ == 0)
{
v___x_394_ = v_x_390_;
v_isShared_395_ = v_isSharedCheck_400_;
goto v_resetjp_393_;
}
else
{
lean_inc(v_a_392_);
lean_dec(v_x_390_);
v___x_394_ = lean_box(0);
v_isShared_395_ = v_isSharedCheck_400_;
goto v_resetjp_393_;
}
v_resetjp_393_:
{
lean_object* v___x_397_; 
if (v_isShared_395_ == 0)
{
v___x_397_ = v___x_394_;
goto v_reusejp_396_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v_a_392_);
v___x_397_ = v_reuseFailAlloc_399_;
goto v_reusejp_396_;
}
v_reusejp_396_:
{
lean_object* v___x_398_; 
v___x_398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
return v___x_398_;
}
}
}
else
{
lean_object* v_a_401_; uint8_t v___x_402_; 
v_a_401_ = lean_ctor_get(v_x_390_, 0);
lean_inc(v_a_401_);
lean_dec_ref_known(v_x_390_, 1);
v___x_402_ = lean_unbox(v_a_401_);
if (v___x_402_ == 0)
{
lean_object* v___x_403_; lean_object* v___f_404_; lean_object* v___x_405_; uint8_t v___x_406_; lean_object* v___x_407_; 
v___x_403_ = lean_unsigned_to_nat(0u);
lean_inc(v_a_401_);
v___f_404_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2___boxed), 5, 3);
lean_closure_set(v___f_404_, 0, v___x_403_);
lean_closure_set(v___f_404_, 1, v_a_401_);
lean_closure_set(v___f_404_, 2, v___f_387_);
v___x_405_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_stream_388_, v___f_404_);
v___x_406_ = lean_unbox(v_a_401_);
lean_dec(v_a_401_);
v___x_407_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_403_, v___x_406_, v___x_405_, v___f_389_);
return v___x_407_;
}
else
{
lean_object* v___x_408_; 
lean_dec(v_a_401_);
lean_dec_ref(v___f_389_);
lean_dec_ref(v_stream_388_);
lean_dec_ref(v___f_387_);
v___x_408_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_408_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3___boxed(lean_object* v___f_409_, lean_object* v_stream_410_, lean_object* v___f_411_, lean_object* v_x_412_, lean_object* v___y_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3(v___f_409_, v_stream_410_, v___f_411_, v_x_412_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4(uint8_t v___x_415_, lean_object* v_x_416_){
_start:
{
uint8_t v___y_419_; 
if (lean_ptr_tag(v_x_416_) == 0)
{
lean_object* v_a_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_431_; 
v_a_423_ = lean_ctor_get(v_x_416_, 0);
v_isSharedCheck_431_ = !lean_is_exclusive(v_x_416_);
if (v_isSharedCheck_431_ == 0)
{
v___x_425_ = v_x_416_;
v_isShared_426_ = v_isSharedCheck_431_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_a_423_);
lean_dec(v_x_416_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_431_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_428_; 
if (v_isShared_426_ == 0)
{
v___x_428_ = v___x_425_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_a_423_);
v___x_428_ = v_reuseFailAlloc_430_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
lean_object* v___x_429_; 
v___x_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_429_, 0, v___x_428_);
return v___x_429_;
}
}
}
else
{
lean_object* v_a_432_; lean_object* v_ended_433_; 
v_a_432_ = lean_ctor_get(v_x_416_, 0);
lean_inc(v_a_432_);
lean_dec_ref_known(v_x_416_, 1);
v_ended_433_ = lean_ctor_get(v_a_432_, 4);
lean_inc(v_ended_433_);
lean_dec(v_a_432_);
if (!lean_is_scalar(v_ended_433_))
{
uint8_t v___x_434_; 
lean_dec_ref_known(v_ended_433_, 1);
v___x_434_ = 1;
v___y_419_ = v___x_434_;
goto v___jp_418_;
}
else
{
v___y_419_ = v___x_415_;
goto v___jp_418_;
}
}
v___jp_418_:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_420_ = lean_box(v___y_419_);
v___x_421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_421_, 0, v___x_420_);
v___x_422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
return v___x_422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4___boxed(lean_object* v___x_435_, lean_object* v_x_436_, lean_object* v___y_437_){
_start:
{
uint8_t v___x_1424__boxed_438_; lean_object* v_res_439_; 
v___x_1424__boxed_438_ = lean_unbox(v___x_435_);
v_res_439_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4(v___x_1424__boxed_438_, v_x_436_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5(lean_object* v___x_440_, uint8_t v___x_441_, lean_object* v___f_442_, lean_object* v___y_443_){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_445_ = lean_st_ref_get(v___y_443_);
v___x_446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_446_, 0, v___x_445_);
v___x_447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
v___x_448_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_440_, v___x_441_, v___x_447_, v___f_442_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5___boxed(lean_object* v___x_449_, lean_object* v___x_450_, lean_object* v___f_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
uint8_t v___x_1467__boxed_454_; lean_object* v_res_455_; 
v___x_1467__boxed_454_ = lean_unbox(v___x_450_);
v_res_455_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5(v___x_449_, v___x_1467__boxed_454_, v___f_451_, v___y_452_);
lean_dec(v___y_452_);
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(lean_object* v_stream_465_, lean_object* v_reason_466_){
_start:
{
lean_object* v___f_468_; lean_object* v___f_469_; lean_object* v___f_470_; lean_object* v___x_471_; uint8_t v___x_472_; lean_object* v___f_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___f_468_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__0));
lean_inc_ref_n(v_stream_465_, 2);
v___f_469_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___boxed), 4, 2);
lean_closure_set(v___f_469_, 0, v_reason_466_);
lean_closure_set(v___f_469_, 1, v_stream_465_);
v___f_470_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3___boxed), 5, 3);
lean_closure_set(v___f_470_, 0, v___f_468_);
lean_closure_set(v___f_470_, 1, v_stream_465_);
lean_closure_set(v___f_470_, 2, v___f_469_);
v___x_471_ = lean_unsigned_to_nat(0u);
v___x_472_ = 0;
v___f_473_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__2));
v___x_474_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_stream_465_, v___f_473_);
v___x_475_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_471_, v___x_472_, v___x_474_, v___f_470_);
return v___x_475_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___boxed(lean_object* v_stream_476_, lean_object* v_reason_477_, lean_object* v_a_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(v_stream_476_, v_reason_477_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0(lean_object* v_x_480_){
_start:
{
if (lean_ptr_tag(v_x_480_) == 0)
{
lean_object* v___x_482_; 
v___x_482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_482_, 0, v_x_480_);
return v___x_482_;
}
else
{
lean_object* v___x_483_; 
lean_dec_ref_known(v_x_480_, 1);
v___x_483_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_483_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0___boxed(lean_object* v_x_484_, lean_object* v___y_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0(v_x_484_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__1(lean_object* v___x_487_, lean_object* v_x_488_){
_start:
{
lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_489_, 0, v___x_487_);
lean_ctor_set(v___x_489_, 1, v___x_487_);
v___x_490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_490_, 0, v___x_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2(lean_object* v___x_491_, lean_object* v_x_492_){
_start:
{
if (lean_ptr_tag(v_x_492_) == 0)
{
lean_object* v_a_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_502_; 
v_a_494_ = lean_ctor_get(v_x_492_, 0);
v_isSharedCheck_502_ = !lean_is_exclusive(v_x_492_);
if (v_isSharedCheck_502_ == 0)
{
v___x_496_ = v_x_492_;
v_isShared_497_ = v_isSharedCheck_502_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_a_494_);
lean_dec(v_x_492_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_502_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_499_; 
if (v_isShared_497_ == 0)
{
v___x_499_ = v___x_496_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_a_494_);
v___x_499_ = v_reuseFailAlloc_501_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
lean_object* v___x_500_; 
v___x_500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_500_, 0, v___x_499_);
return v___x_500_;
}
}
}
else
{
lean_object* v_a_503_; lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_518_; 
v_a_503_ = lean_ctor_get(v_x_492_, 0);
v_isSharedCheck_518_ = !lean_is_exclusive(v_x_492_);
if (v_isSharedCheck_518_ == 0)
{
v___x_505_ = v_x_492_;
v_isShared_506_ = v_isSharedCheck_518_;
goto v_resetjp_504_;
}
else
{
lean_inc(v_a_503_);
lean_dec(v_x_492_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_518_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
uint8_t v___x_507_; 
v___x_507_ = lean_unbox(v_a_503_);
lean_dec(v_a_503_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_510_; 
v___x_508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_508_, 0, v___x_491_);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 0, v___x_508_);
v___x_510_ = v___x_505_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_508_);
v___x_510_ = v_reuseFailAlloc_512_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; 
v___x_511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
return v___x_511_;
}
}
else
{
lean_object* v___x_513_; lean_object* v___x_515_; 
v___x_513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_513_, 0, v___x_491_);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 0, v___x_513_);
v___x_515_ = v___x_505_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_513_);
v___x_515_ = v_reuseFailAlloc_517_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v___x_516_; 
v___x_516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_516_, 0, v___x_515_);
return v___x_516_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2___boxed(lean_object* v___x_519_, lean_object* v_x_520_, lean_object* v___y_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2(v___x_519_, v_x_520_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3(uint8_t v___x_523_, lean_object* v_x_524_){
_start:
{
if (lean_ptr_tag(v_x_524_) == 0)
{
lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_534_; 
v_isSharedCheck_534_ = !lean_is_exclusive(v_x_524_);
if (v_isSharedCheck_534_ == 0)
{
lean_object* v_unused_535_; 
v_unused_535_ = lean_ctor_get(v_x_524_, 0);
lean_dec(v_unused_535_);
v___x_527_ = v_x_524_;
v_isShared_528_ = v_isSharedCheck_534_;
goto v_resetjp_526_;
}
else
{
lean_dec(v_x_524_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_534_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
lean_object* v___x_529_; lean_object* v___x_531_; 
v___x_529_ = lean_box(v___x_523_);
if (v_isShared_528_ == 0)
{
lean_ctor_set_tag(v___x_527_, 1);
lean_ctor_set(v___x_527_, 0, v___x_529_);
v___x_531_ = v___x_527_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v___x_529_);
v___x_531_ = v_reuseFailAlloc_533_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
lean_object* v___x_532_; 
v___x_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_532_, 0, v___x_531_);
return v___x_532_;
}
}
}
else
{
lean_object* v___x_536_; 
v___x_536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_536_, 0, v_x_524_);
return v___x_536_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3___boxed(lean_object* v___x_537_, lean_object* v_x_538_, lean_object* v___y_539_){
_start:
{
uint8_t v___x_1434__boxed_540_; lean_object* v_res_541_; 
v___x_1434__boxed_540_ = lean_unbox(v___x_537_);
v_res_541_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3(v___x_1434__boxed_540_, v_x_538_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4(uint8_t v___x_542_, uint8_t v_a_543_, lean_object* v_data_544_){
_start:
{
uint8_t v___y_547_; 
if (!lean_is_scalar(v_data_544_))
{
v___y_547_ = v_a_543_;
goto v___jp_546_;
}
else
{
v___y_547_ = v___x_542_;
goto v___jp_546_;
}
v___jp_546_:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_548_ = lean_box(v___y_547_);
v___x_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_549_, 0, v___x_548_);
v___x_550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_550_, 0, v___x_549_);
return v___x_550_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4___boxed(lean_object* v___x_551_, lean_object* v_a_552_, lean_object* v_data_553_, lean_object* v___y_554_){
_start:
{
uint8_t v___x_1467__boxed_555_; uint8_t v_a_1468__boxed_556_; lean_object* v_res_557_; 
v___x_1467__boxed_555_ = lean_unbox(v___x_551_);
v_a_1468__boxed_556_ = lean_unbox(v_a_552_);
v_res_557_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4(v___x_1467__boxed_555_, v_a_1468__boxed_556_, v_data_553_);
lean_dec(v_data_553_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5(uint8_t v___x_558_, lean_object* v_x_559_){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_561_ = lean_box(v___x_558_);
v___x_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_562_, 0, v___x_561_);
v___x_563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5___boxed(lean_object* v___x_564_, lean_object* v_x_565_, lean_object* v___y_566_){
_start:
{
uint8_t v___x_1487__boxed_567_; lean_object* v_res_568_; 
v___x_1487__boxed_567_ = lean_unbox(v___x_564_);
v_res_568_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5(v___x_1487__boxed_567_, v_x_565_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6(lean_object* v_connectionContext_569_, lean_object* v_recvSelector_570_, lean_object* v_socket_571_, uint64_t v_readSize_572_, lean_object* v___f_573_, lean_object* v___f_574_, lean_object* v_x_575_){
_start:
{
if (lean_ptr_tag(v_x_575_) == 0)
{
lean_object* v_a_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_585_; 
lean_dec_ref(v___f_574_);
lean_dec_ref(v___f_573_);
lean_dec(v_socket_571_);
lean_dec_ref(v_recvSelector_570_);
lean_dec_ref(v_connectionContext_569_);
v_a_577_ = lean_ctor_get(v_x_575_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v_x_575_);
if (v_isSharedCheck_585_ == 0)
{
v___x_579_ = v_x_575_;
v_isShared_580_ = v_isSharedCheck_585_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_a_577_);
lean_dec(v_x_575_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_585_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_582_; 
if (v_isShared_580_ == 0)
{
v___x_582_ = v___x_579_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v_a_577_);
v___x_582_ = v_reuseFailAlloc_584_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_object* v___x_583_; 
v___x_583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_583_, 0, v___x_582_);
return v___x_583_;
}
}
}
else
{
lean_object* v_a_586_; lean_object* v_token_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; 
v_a_586_ = lean_ctor_get(v_x_575_, 0);
lean_inc(v_a_586_);
lean_dec_ref_known(v_x_575_, 1);
v_token_587_ = lean_ctor_get(v_connectionContext_569_, 1);
lean_inc_ref(v_token_587_);
lean_dec_ref(v_connectionContext_569_);
v___x_588_ = lean_box_uint64(v_readSize_572_);
v___x_589_ = lean_apply_2(v_recvSelector_570_, v_socket_571_, v___x_588_);
v___x_590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_589_);
lean_ctor_set(v___x_590_, 1, v___f_573_);
v___x_591_ = l_Std_CancellationToken_selector(v_token_587_);
lean_inc_ref(v___f_574_);
v___x_592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_592_, 0, v___x_591_);
lean_ctor_set(v___x_592_, 1, v___f_574_);
v___x_593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_593_, 0, v_a_586_);
lean_ctor_set(v___x_593_, 1, v___f_574_);
v___x_594_ = lean_unsigned_to_nat(3u);
v___x_595_ = lean_mk_empty_array_with_capacity(v___x_594_);
v___x_596_ = lean_array_push(v___x_595_, v___x_590_);
v___x_597_ = lean_array_push(v___x_596_, v___x_592_);
v___x_598_ = lean_array_push(v___x_597_, v___x_593_);
v___x_599_ = l_Std_Async_Selectable_one___redArg(v___x_598_);
return v___x_599_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6___boxed(lean_object* v_connectionContext_600_, lean_object* v_recvSelector_601_, lean_object* v_socket_602_, lean_object* v_readSize_603_, lean_object* v___f_604_, lean_object* v___f_605_, lean_object* v_x_606_, lean_object* v___y_607_){
_start:
{
uint64_t v_readSize_boxed_608_; lean_object* v_res_609_; 
v_readSize_boxed_608_ = lean_unbox_uint64(v_readSize_603_);
lean_dec_ref(v_readSize_603_);
v_res_609_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6(v_connectionContext_600_, v_recvSelector_601_, v_socket_602_, v_readSize_boxed_608_, v___f_604_, v___f_605_, v_x_606_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7(lean_object* v___x_610_, uint8_t v_a_611_, lean_object* v_connectionContext_612_, lean_object* v_recvSelector_613_, lean_object* v_socket_614_, uint64_t v_readSize_615_, lean_object* v___f_616_, lean_object* v___x_617_, lean_object* v_x_618_){
_start:
{
if (lean_ptr_tag(v_x_618_) == 0)
{
lean_object* v_a_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_628_; 
lean_dec_ref(v___f_616_);
lean_dec(v_socket_614_);
lean_dec_ref(v_recvSelector_613_);
lean_dec_ref(v_connectionContext_612_);
v_a_620_ = lean_ctor_get(v_x_618_, 0);
v_isSharedCheck_628_ = !lean_is_exclusive(v_x_618_);
if (v_isSharedCheck_628_ == 0)
{
v___x_622_ = v_x_618_;
v_isShared_623_ = v_isSharedCheck_628_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_a_620_);
lean_dec(v_x_618_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_628_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
lean_object* v___x_625_; 
if (v_isShared_623_ == 0)
{
v___x_625_ = v___x_622_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_a_620_);
v___x_625_ = v_reuseFailAlloc_627_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
lean_object* v___x_626_; 
v___x_626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
return v___x_626_;
}
}
}
else
{
lean_object* v_a_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_655_; 
v_a_629_ = lean_ctor_get(v_x_618_, 0);
v_isSharedCheck_655_ = !lean_is_exclusive(v_x_618_);
if (v_isSharedCheck_655_ == 0)
{
v___x_631_ = v_x_618_;
v_isShared_632_ = v_isSharedCheck_655_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_a_629_);
lean_dec(v_x_618_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_655_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
uint8_t v___x_633_; 
v___x_633_ = lean_nat_dec_le(v___x_610_, v_a_629_);
if (v___x_633_ == 0)
{
lean_object* v___x_634_; lean_object* v___f_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___f_638_; lean_object* v___x_639_; lean_object* v___f_640_; lean_object* v___x_641_; lean_object* v___f_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
lean_del_object(v___x_631_);
v___x_634_ = lean_box(v___x_633_);
v___f_635_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_635_, 0, v___x_634_);
v___x_636_ = lean_box(v___x_633_);
v___x_637_ = lean_box(v_a_611_);
v___f_638_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_638_, 0, v___x_636_);
lean_closure_set(v___f_638_, 1, v___x_637_);
v___x_639_ = lean_box(v___x_633_);
v___f_640_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_640_, 0, v___x_639_);
v___x_641_ = lean_box_uint64(v_readSize_615_);
v___f_642_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6___boxed), 8, 6);
lean_closure_set(v___f_642_, 0, v_connectionContext_612_);
lean_closure_set(v___f_642_, 1, v_recvSelector_613_);
lean_closure_set(v___f_642_, 2, v_socket_614_);
lean_closure_set(v___f_642_, 3, v___x_641_);
lean_closure_set(v___f_642_, 4, v___f_638_);
lean_closure_set(v___f_642_, 5, v___f_640_);
v___x_643_ = lean_nat_sub(v___x_610_, v_a_629_);
lean_dec(v_a_629_);
v___x_644_ = lean_nat_to_int(v___x_643_);
v___x_645_ = lean_unsigned_to_nat(0u);
v___x_646_ = l_Std_Async_Selector_sleep(v___x_644_);
lean_dec(v___x_644_);
v___x_647_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_645_, v___x_633_, v___x_646_, v___f_642_);
v___x_648_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_645_, v___x_633_, v___x_647_, v___f_635_);
v___x_649_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_645_, v___x_633_, v___x_648_, v___f_616_);
return v___x_649_;
}
else
{
lean_object* v___x_650_; lean_object* v___x_652_; 
lean_dec(v_a_629_);
lean_dec_ref(v___f_616_);
lean_dec(v_socket_614_);
lean_dec_ref(v_recvSelector_613_);
lean_dec_ref(v_connectionContext_612_);
v___x_650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_650_, 0, v___x_617_);
if (v_isShared_632_ == 0)
{
lean_ctor_set(v___x_631_, 0, v___x_650_);
v___x_652_ = v___x_631_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v___x_650_);
v___x_652_ = v_reuseFailAlloc_654_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
lean_object* v___x_653_; 
v___x_653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_653_, 0, v___x_652_);
return v___x_653_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7___boxed(lean_object* v___x_656_, lean_object* v_a_657_, lean_object* v_connectionContext_658_, lean_object* v_recvSelector_659_, lean_object* v_socket_660_, lean_object* v_readSize_661_, lean_object* v___f_662_, lean_object* v___x_663_, lean_object* v_x_664_, lean_object* v___y_665_){
_start:
{
uint8_t v_a_1559__boxed_666_; uint64_t v_readSize_boxed_667_; lean_object* v_res_668_; 
v_a_1559__boxed_666_ = lean_unbox(v_a_657_);
v_readSize_boxed_667_ = lean_unbox_uint64(v_readSize_661_);
lean_dec_ref(v_readSize_661_);
v_res_668_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7(v___x_656_, v_a_1559__boxed_666_, v_connectionContext_658_, v_recvSelector_659_, v_socket_660_, v_readSize_boxed_667_, v___f_662_, v___x_663_, v_x_664_);
lean_dec(v___x_656_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8(lean_object* v___f_669_, lean_object* v_x_670_, lean_object* v_____s_671_){
_start:
{
lean_object* v___x_673_; uint8_t v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_673_ = lean_unsigned_to_nat(0u);
v___x_674_ = 0;
v___x_675_ = lean_io_mono_ms_now();
v___x_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_676_, 0, v___x_675_);
v___x_677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_677_, 0, v___x_676_);
v___x_678_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_673_, v___x_674_, v___x_677_, v___f_669_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8___boxed(lean_object* v___f_679_, lean_object* v_x_680_, lean_object* v_____s_681_, lean_object* v___y_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8(v___f_679_, v_x_680_, v_____s_681_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9(lean_object* v_timeout_688_, uint8_t v_a_689_, lean_object* v_connectionContext_690_, lean_object* v_recvSelector_691_, lean_object* v_socket_692_, uint64_t v_readSize_693_, lean_object* v___f_694_, lean_object* v_x_695_){
_start:
{
if (lean_ptr_tag(v_x_695_) == 0)
{
lean_object* v_a_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_705_; 
lean_dec_ref(v___f_694_);
lean_dec(v_socket_692_);
lean_dec_ref(v_recvSelector_691_);
lean_dec_ref(v_connectionContext_690_);
v_a_697_ = lean_ctor_get(v_x_695_, 0);
v_isSharedCheck_705_ = !lean_is_exclusive(v_x_695_);
if (v_isSharedCheck_705_ == 0)
{
v___x_699_ = v_x_695_;
v_isShared_700_ = v_isSharedCheck_705_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_a_697_);
lean_dec(v_x_695_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_705_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___x_702_; 
if (v_isShared_700_ == 0)
{
v___x_702_ = v___x_699_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_a_697_);
v___x_702_ = v_reuseFailAlloc_704_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
lean_object* v___x_703_; 
v___x_703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_703_, 0, v___x_702_);
return v___x_703_;
}
}
}
else
{
lean_object* v_a_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___f_710_; lean_object* v___f_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___f_714_; lean_object* v___f_715_; lean_object* v___x_716_; uint8_t v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v_a_706_ = lean_ctor_get(v_x_695_, 0);
lean_inc(v_a_706_);
lean_dec_ref_known(v_x_695_, 1);
v___x_707_ = l_Int_toNat(v_timeout_688_);
v___x_708_ = lean_nat_add(v_a_706_, v___x_707_);
lean_dec(v___x_707_);
lean_dec(v_a_706_);
v___x_709_ = lean_box(0);
v___f_710_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__0));
v___f_711_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__1));
v___x_712_ = lean_box(v_a_689_);
v___x_713_ = lean_box_uint64(v_readSize_693_);
v___f_714_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_714_, 0, v___x_708_);
lean_closure_set(v___f_714_, 1, v___x_712_);
lean_closure_set(v___f_714_, 2, v_connectionContext_690_);
lean_closure_set(v___f_714_, 3, v_recvSelector_691_);
lean_closure_set(v___f_714_, 4, v_socket_692_);
lean_closure_set(v___f_714_, 5, v___x_713_);
lean_closure_set(v___f_714_, 6, v___f_711_);
lean_closure_set(v___f_714_, 7, v___x_709_);
v___f_715_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8___boxed), 4, 1);
lean_closure_set(v___f_715_, 0, v___f_714_);
v___x_716_ = lean_unsigned_to_nat(0u);
v___x_717_ = 0;
v___x_718_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_710_, v___f_715_, v___x_716_, v___x_709_, v___x_709_);
v___x_719_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_716_, v___x_717_, v___x_718_, v___f_694_);
return v___x_719_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___boxed(lean_object* v_timeout_720_, lean_object* v_a_721_, lean_object* v_connectionContext_722_, lean_object* v_recvSelector_723_, lean_object* v_socket_724_, lean_object* v_readSize_725_, lean_object* v___f_726_, lean_object* v_x_727_, lean_object* v___y_728_){
_start:
{
uint8_t v_a_1680__boxed_729_; uint64_t v_readSize_boxed_730_; lean_object* v_res_731_; 
v_a_1680__boxed_729_ = lean_unbox(v_a_721_);
v_readSize_boxed_730_ = lean_unbox_uint64(v_readSize_725_);
lean_dec_ref(v_readSize_725_);
v_res_731_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9(v_timeout_720_, v_a_1680__boxed_729_, v_connectionContext_722_, v_recvSelector_723_, v_socket_724_, v_readSize_boxed_730_, v___f_726_, v_x_727_);
lean_dec(v_timeout_720_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10(lean_object* v_timeout_732_, lean_object* v_connectionContext_733_, lean_object* v_recvSelector_734_, lean_object* v_socket_735_, uint64_t v_readSize_736_, lean_object* v___f_737_, lean_object* v_x_738_){
_start:
{
if (lean_ptr_tag(v_x_738_) == 0)
{
lean_object* v_a_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_748_; 
lean_dec_ref(v___f_737_);
lean_dec(v_socket_735_);
lean_dec_ref(v_recvSelector_734_);
lean_dec_ref(v_connectionContext_733_);
lean_dec(v_timeout_732_);
v_a_740_ = lean_ctor_get(v_x_738_, 0);
v_isSharedCheck_748_ = !lean_is_exclusive(v_x_738_);
if (v_isSharedCheck_748_ == 0)
{
v___x_742_ = v_x_738_;
v_isShared_743_ = v_isSharedCheck_748_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_a_740_);
lean_dec(v_x_738_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_748_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_745_; 
if (v_isShared_743_ == 0)
{
v___x_745_ = v___x_742_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_a_740_);
v___x_745_ = v_reuseFailAlloc_747_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
lean_object* v___x_746_; 
v___x_746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_746_, 0, v___x_745_);
return v___x_746_;
}
}
}
else
{
lean_object* v_a_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_765_; 
v_a_749_ = lean_ctor_get(v_x_738_, 0);
v_isSharedCheck_765_ = !lean_is_exclusive(v_x_738_);
if (v_isSharedCheck_765_ == 0)
{
v___x_751_ = v_x_738_;
v_isShared_752_ = v_isSharedCheck_765_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_a_749_);
lean_dec(v_x_738_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_765_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
uint8_t v___x_753_; 
v___x_753_ = lean_unbox(v_a_749_);
if (v___x_753_ == 0)
{
lean_object* v___x_754_; 
lean_del_object(v___x_751_);
lean_dec(v_a_749_);
lean_dec_ref(v___f_737_);
lean_dec(v_socket_735_);
lean_dec_ref(v_recvSelector_734_);
lean_dec_ref(v_connectionContext_733_);
lean_dec(v_timeout_732_);
v___x_754_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_754_;
}
else
{
lean_object* v___x_755_; lean_object* v___f_756_; lean_object* v___x_757_; uint8_t v___x_758_; lean_object* v___x_759_; lean_object* v___x_761_; 
v___x_755_ = lean_box_uint64(v_readSize_736_);
v___f_756_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___boxed), 9, 7);
lean_closure_set(v___f_756_, 0, v_timeout_732_);
lean_closure_set(v___f_756_, 1, v_a_749_);
lean_closure_set(v___f_756_, 2, v_connectionContext_733_);
lean_closure_set(v___f_756_, 3, v_recvSelector_734_);
lean_closure_set(v___f_756_, 4, v_socket_735_);
lean_closure_set(v___f_756_, 5, v___x_755_);
lean_closure_set(v___f_756_, 6, v___f_737_);
v___x_757_ = lean_unsigned_to_nat(0u);
v___x_758_ = 0;
v___x_759_ = lean_io_mono_ms_now();
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 0, v___x_759_);
v___x_761_ = v___x_751_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_759_);
v___x_761_ = v_reuseFailAlloc_764_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_762_, 0, v___x_761_);
v___x_763_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_757_, v___x_758_, v___x_762_, v___f_756_);
return v___x_763_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10___boxed(lean_object* v_timeout_766_, lean_object* v_connectionContext_767_, lean_object* v_recvSelector_768_, lean_object* v_socket_769_, lean_object* v_readSize_770_, lean_object* v___f_771_, lean_object* v_x_772_, lean_object* v___y_773_){
_start:
{
uint64_t v_readSize_boxed_774_; lean_object* v_res_775_; 
v_readSize_boxed_774_ = lean_unbox_uint64(v_readSize_770_);
lean_dec_ref(v_readSize_770_);
v_res_775_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10(v_timeout_766_, v_connectionContext_767_, v_recvSelector_768_, v_socket_769_, v_readSize_boxed_774_, v___f_771_, v_x_772_);
return v_res_775_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11(lean_object* v_x_781_){
_start:
{
if (lean_ptr_tag(v_x_781_) == 0)
{
lean_object* v___x_783_; 
lean_dec_ref_known(v_x_781_, 1);
v___x_783_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1));
return v___x_783_;
}
else
{
lean_object* v___x_784_; 
v___x_784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_784_, 0, v_x_781_);
return v___x_784_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___boxed(lean_object* v_x_785_, lean_object* v___y_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11(v_x_785_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(lean_object* v_inst_790_, lean_object* v_socket_791_, lean_object* v_timeout_792_, uint64_t v_readSize_793_, lean_object* v_connectionContext_794_){
_start:
{
lean_object* v_recvSelector_796_; lean_object* v_shutdown_797_; lean_object* v___f_798_; lean_object* v___x_799_; lean_object* v___f_800_; lean_object* v___f_801_; lean_object* v___x_802_; uint8_t v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v_recvSelector_796_ = lean_ctor_get(v_inst_790_, 2);
lean_inc_ref(v_recvSelector_796_);
v_shutdown_797_ = lean_ctor_get(v_inst_790_, 4);
lean_inc_ref(v_shutdown_797_);
lean_dec_ref(v_inst_790_);
v___f_798_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__0));
v___x_799_ = lean_box_uint64(v_readSize_793_);
lean_inc(v_socket_791_);
v___f_800_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10___boxed), 8, 6);
lean_closure_set(v___f_800_, 0, v_timeout_792_);
lean_closure_set(v___f_800_, 1, v_connectionContext_794_);
lean_closure_set(v___f_800_, 2, v_recvSelector_796_);
lean_closure_set(v___f_800_, 3, v_socket_791_);
lean_closure_set(v___f_800_, 4, v___x_799_);
lean_closure_set(v___f_800_, 5, v___f_798_);
v___f_801_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__1));
v___x_802_ = lean_unsigned_to_nat(0u);
v___x_803_ = 0;
v___x_804_ = lean_apply_2(v_shutdown_797_, v_socket_791_, lean_box(0));
v___x_805_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_802_, v___x_803_, v___x_804_, v___f_801_);
v___x_806_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_802_, v___x_803_, v___x_805_, v___f_800_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___boxed(lean_object* v_inst_807_, lean_object* v_socket_808_, lean_object* v_timeout_809_, lean_object* v_readSize_810_, lean_object* v_connectionContext_811_, lean_object* v_a_812_){
_start:
{
uint64_t v_readSize_boxed_813_; lean_object* v_res_814_; 
v_readSize_boxed_813_ = lean_unbox_uint64(v_readSize_810_);
lean_dec_ref(v_readSize_810_);
v_res_814_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(v_inst_807_, v_socket_808_, v_timeout_809_, v_readSize_boxed_813_, v_connectionContext_811_);
return v_res_814_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger(lean_object* v_00_u03b1_815_, lean_object* v_inst_816_, lean_object* v_socket_817_, lean_object* v_timeout_818_, uint64_t v_readSize_819_, lean_object* v_connectionContext_820_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(v_inst_816_, v_socket_817_, v_timeout_818_, v_readSize_819_, v_connectionContext_820_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___boxed(lean_object* v_00_u03b1_823_, lean_object* v_inst_824_, lean_object* v_socket_825_, lean_object* v_timeout_826_, lean_object* v_readSize_827_, lean_object* v_connectionContext_828_, lean_object* v_a_829_){
_start:
{
uint64_t v_readSize_boxed_830_; lean_object* v_res_831_; 
v_readSize_boxed_830_ = lean_unbox_uint64(v_readSize_827_);
lean_dec_ref(v_readSize_827_);
v_res_831_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger(v_00_u03b1_823_, v_inst_824_, v_socket_825_, v_timeout_826_, v_readSize_boxed_830_, v_connectionContext_828_);
return v_res_831_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(uint8_t v_a_832_, lean_object* v_live_833_, lean_object* v_____r_834_){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_836_ = lean_box(v_a_832_);
v___x_837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_837_, 0, v___x_836_);
v___x_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_838_, 0, v_live_833_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
v___x_839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_839_, 0, v___x_838_);
v___x_840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_840_, 0, v___x_839_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0___boxed(lean_object* v_a_841_, lean_object* v_live_842_, lean_object* v_____r_843_, lean_object* v___y_844_){
_start:
{
uint8_t v_a_163__boxed_845_; lean_object* v_res_846_; 
v_a_163__boxed_845_ = lean_unbox(v_a_841_);
v_res_846_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(v_a_163__boxed_845_, v_live_842_, v_____r_843_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1(lean_object* v___f_847_, lean_object* v_x_848_){
_start:
{
if (lean_ptr_tag(v_x_848_) == 0)
{
lean_object* v_a_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_858_; 
lean_dec_ref(v___f_847_);
v_a_850_ = lean_ctor_get(v_x_848_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v_x_848_);
if (v_isSharedCheck_858_ == 0)
{
v___x_852_ = v_x_848_;
v_isShared_853_ = v_isSharedCheck_858_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_a_850_);
lean_dec(v_x_848_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_858_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v___x_855_; 
if (v_isShared_853_ == 0)
{
v___x_855_ = v___x_852_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_a_850_);
v___x_855_ = v_reuseFailAlloc_857_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_856_; 
v___x_856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_856_, 0, v___x_855_);
return v___x_856_;
}
}
}
else
{
lean_object* v_a_859_; lean_object* v___x_860_; 
v_a_859_ = lean_ctor_get(v_x_848_, 0);
lean_inc(v_a_859_);
lean_dec_ref_known(v_x_848_, 1);
v___x_860_ = lean_apply_2(v___f_847_, v_a_859_, lean_box(0));
return v___x_860_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed(lean_object* v___f_861_, lean_object* v_x_862_, lean_object* v___y_863_){
_start:
{
lean_object* v_res_864_; 
v_res_864_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1(v___f_861_, v_x_862_);
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2(lean_object* v_live_865_, lean_object* v_env_866_, lean_object* v_inst_867_, lean_object* v_x_868_){
_start:
{
if (lean_ptr_tag(v_x_868_) == 0)
{
lean_object* v_a_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_878_; 
lean_dec_ref(v_inst_867_);
lean_dec_ref(v_env_866_);
lean_dec_ref(v_live_865_);
v_a_870_ = lean_ctor_get(v_x_868_, 0);
v_isSharedCheck_878_ = !lean_is_exclusive(v_x_868_);
if (v_isSharedCheck_878_ == 0)
{
v___x_872_ = v_x_868_;
v_isShared_873_ = v_isSharedCheck_878_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_a_870_);
lean_dec(v_x_868_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_878_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___x_875_; 
if (v_isShared_873_ == 0)
{
v___x_875_ = v___x_872_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v_a_870_);
v___x_875_ = v_reuseFailAlloc_877_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_876_; 
v___x_876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_876_, 0, v___x_875_);
return v___x_876_;
}
}
}
else
{
lean_object* v_a_879_; lean_object* v___f_880_; uint8_t v___x_881_; 
v_a_879_ = lean_ctor_get(v_x_868_, 0);
lean_inc_n(v_a_879_, 2);
lean_dec_ref_known(v_x_868_, 1);
lean_inc_ref(v_live_865_);
v___f_880_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_880_, 0, v_a_879_);
lean_closure_set(v___f_880_, 1, v_live_865_);
v___x_881_ = lean_unbox(v_a_879_);
if (v___x_881_ == 0)
{
lean_object* v_handler_882_; lean_object* v_outbox_883_; lean_object* v___f_884_; lean_object* v___x_885_; lean_object* v___x_886_; uint8_t v___x_887_; lean_object* v___x_888_; 
lean_dec_ref(v_live_865_);
v_handler_882_ = lean_ctor_get(v_env_866_, 0);
lean_inc(v_handler_882_);
v_outbox_883_ = lean_ctor_get(v_env_866_, 4);
lean_inc_ref(v_outbox_883_);
lean_dec_ref(v_env_866_);
v___f_884_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_884_, 0, v___f_880_);
v___x_885_ = lean_unsigned_to_nat(0u);
v___x_886_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(v_inst_867_, v_handler_882_, v_outbox_883_);
lean_dec_ref(v_outbox_883_);
v___x_887_ = lean_unbox(v_a_879_);
lean_dec(v_a_879_);
v___x_888_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_885_, v___x_887_, v___x_886_, v___f_884_);
return v___x_888_;
}
else
{
lean_object* v___x_889_; uint8_t v___x_890_; lean_object* v___x_891_; 
lean_dec_ref(v___f_880_);
lean_dec_ref(v_inst_867_);
lean_dec_ref(v_env_866_);
v___x_889_ = lean_box(0);
v___x_890_ = lean_unbox(v_a_879_);
lean_dec(v_a_879_);
v___x_891_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(v___x_890_, v_live_865_, v___x_889_);
return v___x_891_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2___boxed(lean_object* v_live_892_, lean_object* v_env_893_, lean_object* v_inst_894_, lean_object* v_x_895_, lean_object* v___y_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2(v_live_892_, v_env_893_, v_inst_894_, v_x_895_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(lean_object* v_inst_898_, lean_object* v_env_899_, lean_object* v_live_900_, lean_object* v_write_901_){
_start:
{
lean_object* v___f_903_; lean_object* v___x_904_; uint8_t v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___f_903_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_903_, 0, v_live_900_);
lean_closure_set(v___f_903_, 1, v_env_899_);
lean_closure_set(v___f_903_, 2, v_inst_898_);
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = 0;
v___x_906_ = lean_apply_1(v_write_901_, lean_box(0));
v___x_907_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_904_, v___x_905_, v___x_906_, v___f_903_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___boxed(lean_object* v_inst_908_, lean_object* v_env_909_, lean_object* v_live_910_, lean_object* v_write_911_, lean_object* v_a_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_908_, v_env_909_, v_live_910_, v_write_911_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written(lean_object* v_00_u03b1_914_, lean_object* v_00_u03c3_915_, lean_object* v_inst_916_, lean_object* v_env_917_, lean_object* v_live_918_, lean_object* v_write_919_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_916_, v_env_917_, v_live_918_, v_write_919_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___boxed(lean_object* v_00_u03b1_922_, lean_object* v_00_u03c3_923_, lean_object* v_inst_924_, lean_object* v_env_925_, lean_object* v_live_926_, lean_object* v_write_927_, lean_object* v_a_928_){
_start:
{
lean_object* v_res_929_; 
v_res_929_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written(v_00_u03b1_922_, v_00_u03c3_923_, v_inst_924_, v_env_925_, v_live_926_, v_write_927_);
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0(lean_object* v_x_930_){
_start:
{
uint8_t v___y_933_; 
if (lean_ptr_tag(v_x_930_) == 0)
{
lean_object* v___x_937_; 
v___x_937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_937_, 0, v_x_930_);
return v___x_937_;
}
else
{
lean_object* v_a_938_; uint8_t v___x_939_; 
v_a_938_ = lean_ctor_get(v_x_930_, 0);
lean_inc(v_a_938_);
lean_dec_ref_known(v_x_930_, 1);
v___x_939_ = lean_unbox(v_a_938_);
lean_dec(v_a_938_);
if (v___x_939_ == 0)
{
uint8_t v___x_940_; 
v___x_940_ = 1;
v___y_933_ = v___x_940_;
goto v___jp_932_;
}
else
{
uint8_t v___x_941_; 
v___x_941_ = 0;
v___y_933_ = v___x_941_;
goto v___jp_932_;
}
}
v___jp_932_:
{
lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_934_ = lean_box(v___y_933_);
v___x_935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
v___x_936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_936_, 0, v___x_935_);
return v___x_936_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0___boxed(lean_object* v_x_942_, lean_object* v___y_943_){
_start:
{
lean_object* v_res_944_; 
v_res_944_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0(v_x_942_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1(lean_object* v_outbox_945_, lean_object* v___f_946_, lean_object* v_____r_947_){
_start:
{
lean_object* v___x_949_; uint8_t v___x_950_; uint8_t v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_949_ = lean_unsigned_to_nat(0u);
v___x_950_ = 0;
v___x_951_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_945_);
v___x_952_ = lean_box(v___x_951_);
v___x_953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_953_, 0, v___x_952_);
v___x_954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_954_, 0, v___x_953_);
v___x_955_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_949_, v___x_950_, v___x_954_, v___f_946_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1___boxed(lean_object* v_outbox_956_, lean_object* v___f_957_, lean_object* v_____r_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1(v_outbox_956_, v___f_957_, v_____r_958_);
lean_dec_ref(v_outbox_956_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__2(lean_object* v_x_961_){
_start:
{
if (lean_ptr_tag(v_x_961_) == 0)
{
lean_object* v_a_962_; lean_object* v___x_963_; 
v_a_962_ = lean_ctor_get(v_x_961_, 0);
lean_inc(v_a_962_);
lean_dec_ref_known(v_x_961_, 1);
v___x_963_ = lean_task_pure(v_a_962_);
return v___x_963_;
}
else
{
lean_object* v_a_964_; 
v_a_964_ = lean_ctor_get(v_x_961_, 0);
lean_inc_ref(v_a_964_);
lean_dec_ref_known(v_x_961_, 1);
return v_a_964_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3(lean_object* v_a_965_, lean_object* v_requestStream_966_, lean_object* v_response_967_, lean_object* v_responseBody_968_, lean_object* v_continueAnswer_969_, lean_object* v_x_970_){
_start:
{
if (lean_ptr_tag(v_x_970_) == 0)
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_980_; 
lean_dec(v_continueAnswer_969_);
lean_dec(v_responseBody_968_);
lean_dec_ref(v_response_967_);
lean_dec_ref(v_requestStream_966_);
lean_dec_ref(v_a_965_);
v_a_972_ = lean_ctor_get(v_x_970_, 0);
v_isSharedCheck_980_ = !lean_is_exclusive(v_x_970_);
if (v_isSharedCheck_980_ == 0)
{
v___x_974_ = v_x_970_;
v_isShared_975_ = v_isSharedCheck_980_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v_x_970_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_980_;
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
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v_a_972_);
v___x_977_ = v_reuseFailAlloc_979_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
lean_object* v___x_978_; 
v___x_978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_978_, 0, v___x_977_);
return v___x_978_;
}
}
}
else
{
lean_object* v___x_982_; uint8_t v_isShared_983_; uint8_t v_isSharedCheck_992_; 
v_isSharedCheck_992_ = !lean_is_exclusive(v_x_970_);
if (v_isSharedCheck_992_ == 0)
{
lean_object* v_unused_993_; 
v_unused_993_ = lean_ctor_get(v_x_970_, 0);
lean_dec(v_unused_993_);
v___x_982_ = v_x_970_;
v_isShared_983_ = v_isSharedCheck_992_;
goto v_resetjp_981_;
}
else
{
lean_dec(v_x_970_);
v___x_982_ = lean_box(0);
v_isShared_983_ = v_isSharedCheck_992_;
goto v_resetjp_981_;
}
v_resetjp_981_:
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_989_; 
v___x_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_984_, 0, v_a_965_);
v___x_985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_985_, 0, v_requestStream_966_);
lean_ctor_set(v___x_985_, 1, v_response_967_);
lean_ctor_set(v___x_985_, 2, v_responseBody_968_);
lean_ctor_set(v___x_985_, 3, v___x_984_);
lean_ctor_set(v___x_985_, 4, v_continueAnswer_969_);
v___x_986_ = lean_box(0);
v___x_987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_987_, 0, v___x_985_);
lean_ctor_set(v___x_987_, 1, v___x_986_);
if (v_isShared_983_ == 0)
{
lean_ctor_set(v___x_982_, 0, v___x_987_);
v___x_989_ = v___x_982_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___x_987_);
v___x_989_ = v_reuseFailAlloc_991_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
lean_object* v___x_990_; 
v___x_990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
return v___x_990_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3___boxed(lean_object* v_a_994_, lean_object* v_requestStream_995_, lean_object* v_response_996_, lean_object* v_responseBody_997_, lean_object* v_continueAnswer_998_, lean_object* v_x_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3(v_a_994_, v_requestStream_995_, v_response_996_, v_responseBody_997_, v_continueAnswer_998_, v_x_999_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4(lean_object* v_requestStream_1002_, lean_object* v_response_1003_, lean_object* v_responseBody_1004_, lean_object* v_continueAnswer_1005_, lean_object* v_toFunctor_1006_, lean_object* v___x_1007_, lean_object* v_x_1008_){
_start:
{
if (lean_ptr_tag(v_x_1008_) == 0)
{
lean_object* v_a_1010_; lean_object* v___x_1012_; uint8_t v_isShared_1013_; uint8_t v_isSharedCheck_1018_; 
lean_dec(v___x_1007_);
lean_dec_ref(v_toFunctor_1006_);
lean_dec(v_continueAnswer_1005_);
lean_dec(v_responseBody_1004_);
lean_dec_ref(v_response_1003_);
lean_dec_ref(v_requestStream_1002_);
v_a_1010_ = lean_ctor_get(v_x_1008_, 0);
v_isSharedCheck_1018_ = !lean_is_exclusive(v_x_1008_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_1012_ = v_x_1008_;
v_isShared_1013_ = v_isSharedCheck_1018_;
goto v_resetjp_1011_;
}
else
{
lean_inc(v_a_1010_);
lean_dec(v_x_1008_);
v___x_1012_ = lean_box(0);
v_isShared_1013_ = v_isSharedCheck_1018_;
goto v_resetjp_1011_;
}
v_resetjp_1011_:
{
lean_object* v___x_1015_; 
if (v_isShared_1013_ == 0)
{
v___x_1015_ = v___x_1012_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_a_1010_);
v___x_1015_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
lean_object* v___x_1016_; 
v___x_1016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
return v___x_1016_;
}
}
}
else
{
lean_object* v_a_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1034_; 
v_a_1019_ = lean_ctor_get(v_x_1008_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v_x_1008_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1021_ = v_x_1008_;
v_isShared_1022_ = v_isSharedCheck_1034_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_a_1019_);
lean_dec(v_x_1008_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1034_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v___f_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; uint8_t v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1030_; 
lean_inc_ref(v_response_1003_);
lean_inc(v_a_1019_);
v___f_1023_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3___boxed), 7, 5);
lean_closure_set(v___f_1023_, 0, v_a_1019_);
lean_closure_set(v___f_1023_, 1, v_requestStream_1002_);
lean_closure_set(v___f_1023_, 2, v_response_1003_);
lean_closure_set(v___f_1023_, 3, v_responseBody_1004_);
lean_closure_set(v___f_1023_, 4, v_continueAnswer_1005_);
v___x_1024_ = lean_alloc_closure((void*)(l_Functor_discard), 4, 3);
lean_closure_set(v___x_1024_, 0, lean_box(0));
lean_closure_set(v___x_1024_, 1, lean_box(0));
lean_closure_set(v___x_1024_, 2, v_toFunctor_1006_);
v___x_1025_ = lean_alloc_closure((void*)(l_Std_Channel_send___boxed), 4, 2);
lean_closure_set(v___x_1025_, 0, lean_box(0));
lean_closure_set(v___x_1025_, 1, v_response_1003_);
v___x_1026_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_1026_, 0, lean_box(0));
lean_closure_set(v___x_1026_, 1, lean_box(0));
lean_closure_set(v___x_1026_, 2, lean_box(0));
lean_closure_set(v___x_1026_, 3, v___x_1024_);
lean_closure_set(v___x_1026_, 4, v___x_1025_);
v___x_1027_ = 0;
lean_inc(v___x_1007_);
v___x_1028_ = l_BaseIO_chainTask___redArg(v_a_1019_, v___x_1026_, v___x_1007_, v___x_1027_);
if (v_isShared_1022_ == 0)
{
lean_ctor_set(v___x_1021_, 0, v___x_1028_);
v___x_1030_ = v___x_1021_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v___x_1028_);
v___x_1030_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
v___x_1032_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1007_, v___x_1027_, v___x_1031_, v___f_1023_);
return v___x_1032_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4___boxed(lean_object* v_requestStream_1035_, lean_object* v_response_1036_, lean_object* v_responseBody_1037_, lean_object* v_continueAnswer_1038_, lean_object* v_toFunctor_1039_, lean_object* v___x_1040_, lean_object* v_x_1041_, lean_object* v___y_1042_){
_start:
{
lean_object* v_res_1043_; 
v_res_1043_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4(v_requestStream_1035_, v_response_1036_, v_responseBody_1037_, v_continueAnswer_1038_, v_toFunctor_1039_, v___x_1040_, v_x_1041_);
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__5(lean_object* v_x_1044_){
_start:
{
if (lean_ptr_tag(v_x_1044_) == 0)
{
lean_object* v_a_1045_; lean_object* v___x_1046_; 
v_a_1045_ = lean_ctor_get(v_x_1044_, 0);
lean_inc(v_a_1045_);
lean_dec_ref_known(v_x_1044_, 1);
v___x_1046_ = lean_task_pure(v_a_1045_);
return v___x_1046_;
}
else
{
lean_object* v_a_1047_; 
v_a_1047_ = lean_ctor_get(v_x_1044_, 0);
lean_inc_ref(v_a_1047_);
lean_dec_ref_known(v_x_1044_, 1);
return v_a_1047_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6(lean_object* v_a_1048_, lean_object* v_x_1049_){
_start:
{
if (lean_ptr_tag(v_x_1049_) == 0)
{
uint8_t v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
lean_dec_ref_known(v_x_1049_, 1);
v___x_1051_ = 0;
v___x_1052_ = lean_box(0);
v___x_1053_ = lean_box(v___x_1051_);
v___x_1054_ = l_Std_Channel_send___redArg(v_a_1048_, v___x_1053_);
lean_dec_ref(v___x_1054_);
return v___x_1052_;
}
else
{
lean_object* v_a_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; 
v_a_1055_ = lean_ctor_get(v_x_1049_, 0);
lean_inc(v_a_1055_);
lean_dec_ref_known(v_x_1049_, 1);
v___x_1056_ = lean_box(0);
v___x_1057_ = l_Std_Channel_send___redArg(v_a_1048_, v_a_1055_);
lean_dec_ref(v___x_1057_);
return v___x_1056_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6___boxed(lean_object* v_a_1058_, lean_object* v_x_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v_res_1061_; 
v_res_1061_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6(v_a_1058_, v_x_1059_);
return v_res_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7(lean_object* v_live_1062_, lean_object* v_a_1063_, lean_object* v_x_1064_){
_start:
{
if (lean_ptr_tag(v_x_1064_) == 0)
{
lean_object* v_a_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1074_; 
lean_dec_ref(v_a_1063_);
lean_dec_ref(v_live_1062_);
v_a_1066_ = lean_ctor_get(v_x_1064_, 0);
v_isSharedCheck_1074_ = !lean_is_exclusive(v_x_1064_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1068_ = v_x_1064_;
v_isShared_1069_ = v_isSharedCheck_1074_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_a_1066_);
lean_dec(v_x_1064_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1074_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v___x_1071_; 
if (v_isShared_1069_ == 0)
{
v___x_1071_ = v___x_1068_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v_a_1066_);
v___x_1071_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
lean_object* v___x_1072_; 
v___x_1072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1071_);
return v___x_1072_;
}
}
}
else
{
lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1097_; 
v_isSharedCheck_1097_ = !lean_is_exclusive(v_x_1064_);
if (v_isSharedCheck_1097_ == 0)
{
lean_object* v_unused_1098_; 
v_unused_1098_ = lean_ctor_get(v_x_1064_, 0);
lean_dec(v_unused_1098_);
v___x_1076_ = v_x_1064_;
v_isShared_1077_ = v_isSharedCheck_1097_;
goto v_resetjp_1075_;
}
else
{
lean_dec(v_x_1064_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1097_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v_requestStream_1078_; lean_object* v_response_1079_; lean_object* v_responseBody_1080_; lean_object* v_handlerTask_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1095_; 
v_requestStream_1078_ = lean_ctor_get(v_live_1062_, 0);
v_response_1079_ = lean_ctor_get(v_live_1062_, 1);
v_responseBody_1080_ = lean_ctor_get(v_live_1062_, 2);
v_handlerTask_1081_ = lean_ctor_get(v_live_1062_, 3);
v_isSharedCheck_1095_ = !lean_is_exclusive(v_live_1062_);
if (v_isSharedCheck_1095_ == 0)
{
lean_object* v_unused_1096_; 
v_unused_1096_ = lean_ctor_get(v_live_1062_, 4);
lean_dec(v_unused_1096_);
v___x_1083_ = v_live_1062_;
v_isShared_1084_ = v_isSharedCheck_1095_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_handlerTask_1081_);
lean_inc(v_responseBody_1080_);
lean_inc(v_response_1079_);
lean_inc(v_requestStream_1078_);
lean_dec(v_live_1062_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1095_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1085_; lean_object* v___x_1087_; 
v___x_1085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1085_, 0, v_a_1063_);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 4, v___x_1085_);
v___x_1087_ = v___x_1083_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_requestStream_1078_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v_response_1079_);
lean_ctor_set(v_reuseFailAlloc_1094_, 2, v_responseBody_1080_);
lean_ctor_set(v_reuseFailAlloc_1094_, 3, v_handlerTask_1081_);
lean_ctor_set(v_reuseFailAlloc_1094_, 4, v___x_1085_);
v___x_1087_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1091_; 
v___x_1088_ = lean_box(0);
v___x_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1087_);
lean_ctor_set(v___x_1089_, 1, v___x_1088_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 0, v___x_1089_);
v___x_1091_ = v___x_1076_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
lean_object* v___x_1092_; 
v___x_1092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1091_);
return v___x_1092_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7___boxed(lean_object* v_live_1099_, lean_object* v_a_1100_, lean_object* v_x_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7(v_live_1099_, v_a_1100_, v_x_1101_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8(lean_object* v___f_1104_, lean_object* v___x_1105_, lean_object* v___f_1106_, lean_object* v_x_1107_){
_start:
{
if (lean_ptr_tag(v_x_1107_) == 0)
{
lean_object* v_a_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1117_; 
lean_dec_ref(v___f_1106_);
lean_dec(v___x_1105_);
lean_dec_ref(v___f_1104_);
v_a_1109_ = lean_ctor_get(v_x_1107_, 0);
v_isSharedCheck_1117_ = !lean_is_exclusive(v_x_1107_);
if (v_isSharedCheck_1117_ == 0)
{
v___x_1111_ = v_x_1107_;
v_isShared_1112_ = v_isSharedCheck_1117_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_a_1109_);
lean_dec(v_x_1107_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1117_;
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
lean_object* v_reuseFailAlloc_1116_; 
v_reuseFailAlloc_1116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1116_, 0, v_a_1109_);
v___x_1114_ = v_reuseFailAlloc_1116_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
lean_object* v___x_1115_; 
v___x_1115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1114_);
return v___x_1115_;
}
}
}
else
{
lean_object* v_a_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1129_; 
v_a_1118_ = lean_ctor_get(v_x_1107_, 0);
v_isSharedCheck_1129_ = !lean_is_exclusive(v_x_1107_);
if (v_isSharedCheck_1129_ == 0)
{
v___x_1120_ = v_x_1107_;
v_isShared_1121_ = v_isSharedCheck_1129_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_a_1118_);
lean_dec(v_x_1107_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1129_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
uint8_t v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1125_; 
v___x_1122_ = 0;
lean_inc(v___x_1105_);
v___x_1123_ = l_BaseIO_chainTask___redArg(v_a_1118_, v___f_1104_, v___x_1105_, v___x_1122_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 0, v___x_1123_);
v___x_1125_ = v___x_1120_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v___x_1123_);
v___x_1125_ = v_reuseFailAlloc_1128_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1126_, 0, v___x_1125_);
v___x_1127_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1105_, v___x_1122_, v___x_1126_, v___f_1106_);
return v___x_1127_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8___boxed(lean_object* v___f_1130_, lean_object* v___x_1131_, lean_object* v___f_1132_, lean_object* v_x_1133_, lean_object* v___y_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8(v___f_1130_, v___x_1131_, v___f_1132_, v_x_1133_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9(lean_object* v_inst_1136_, lean_object* v_env_1137_, lean_object* v_live_1138_, lean_object* v_head_1139_, lean_object* v___f_1140_, lean_object* v_x_1141_){
_start:
{
if (lean_ptr_tag(v_x_1141_) == 0)
{
lean_object* v_a_1143_; lean_object* v___x_1145_; uint8_t v_isShared_1146_; uint8_t v_isSharedCheck_1151_; 
lean_dec_ref(v___f_1140_);
lean_dec_ref(v_head_1139_);
lean_dec_ref(v_live_1138_);
lean_dec_ref(v_env_1137_);
lean_dec_ref(v_inst_1136_);
v_a_1143_ = lean_ctor_get(v_x_1141_, 0);
v_isSharedCheck_1151_ = !lean_is_exclusive(v_x_1141_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1145_ = v_x_1141_;
v_isShared_1146_ = v_isSharedCheck_1151_;
goto v_resetjp_1144_;
}
else
{
lean_inc(v_a_1143_);
lean_dec(v_x_1141_);
v___x_1145_ = lean_box(0);
v_isShared_1146_ = v_isSharedCheck_1151_;
goto v_resetjp_1144_;
}
v_resetjp_1144_:
{
lean_object* v___x_1148_; 
if (v_isShared_1146_ == 0)
{
v___x_1148_ = v___x_1145_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_a_1143_);
v___x_1148_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
lean_object* v___x_1149_; 
v___x_1149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1148_);
return v___x_1149_;
}
}
}
else
{
lean_object* v_a_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1173_; 
v_a_1152_ = lean_ctor_get(v_x_1141_, 0);
v_isSharedCheck_1173_ = !lean_is_exclusive(v_x_1141_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_1154_ = v_x_1141_;
v_isShared_1155_ = v_isSharedCheck_1173_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_a_1152_);
lean_dec(v_x_1141_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1173_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v_onContinue_1156_; lean_object* v_handler_1157_; lean_object* v___f_1158_; lean_object* v___f_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___f_1162_; uint8_t v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; uint8_t v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1169_; 
v_onContinue_1156_ = lean_ctor_get(v_inst_1136_, 3);
lean_inc_ref(v_onContinue_1156_);
lean_dec_ref(v_inst_1136_);
v_handler_1157_ = lean_ctor_get(v_env_1137_, 0);
lean_inc(v_handler_1157_);
lean_dec_ref(v_env_1137_);
lean_inc(v_a_1152_);
v___f_1158_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_1158_, 0, v_a_1152_);
v___f_1159_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_1159_, 0, v_live_1138_);
lean_closure_set(v___f_1159_, 1, v_a_1152_);
v___x_1160_ = lean_apply_2(v_onContinue_1156_, v_handler_1157_, v_head_1139_);
v___x_1161_ = lean_unsigned_to_nat(0u);
v___f_1162_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_1162_, 0, v___f_1158_);
lean_closure_set(v___f_1162_, 1, v___x_1161_);
lean_closure_set(v___f_1162_, 2, v___f_1159_);
v___x_1163_ = 0;
v___x_1164_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1164_, 0, lean_box(0));
lean_closure_set(v___x_1164_, 1, v___x_1160_);
v___x_1165_ = lean_io_as_task(v___x_1164_, v___x_1161_);
v___x_1166_ = 1;
v___x_1167_ = lean_task_bind(v___x_1165_, v___f_1140_, v___x_1161_, v___x_1166_);
if (v_isShared_1155_ == 0)
{
lean_ctor_set(v___x_1154_, 0, v___x_1167_);
v___x_1169_ = v___x_1154_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1167_);
v___x_1169_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
v___x_1171_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1161_, v___x_1163_, v___x_1170_, v___f_1162_);
return v___x_1171_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9___boxed(lean_object* v_inst_1174_, lean_object* v_env_1175_, lean_object* v_live_1176_, lean_object* v_head_1177_, lean_object* v___f_1178_, lean_object* v_x_1179_, lean_object* v___y_1180_){
_start:
{
lean_object* v_res_1181_; 
v_res_1181_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9(v_inst_1174_, v_env_1175_, v_live_1176_, v_head_1177_, v___f_1178_, v_x_1179_);
return v_res_1181_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10(lean_object* v_live_1182_, lean_object* v_x_1183_){
_start:
{
if (lean_ptr_tag(v_x_1183_) == 0)
{
lean_object* v_a_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1193_; 
lean_dec_ref(v_live_1182_);
v_a_1185_ = lean_ctor_get(v_x_1183_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_x_1183_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1187_ = v_x_1183_;
v_isShared_1188_ = v_isSharedCheck_1193_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_a_1185_);
lean_dec(v_x_1183_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1193_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1190_; 
if (v_isShared_1188_ == 0)
{
v___x_1190_ = v___x_1187_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v_a_1185_);
v___x_1190_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
lean_object* v___x_1191_; 
v___x_1191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1190_);
return v___x_1191_;
}
}
}
else
{
lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1203_; 
v_isSharedCheck_1203_ = !lean_is_exclusive(v_x_1183_);
if (v_isSharedCheck_1203_ == 0)
{
lean_object* v_unused_1204_; 
v_unused_1204_ = lean_ctor_get(v_x_1183_, 0);
lean_dec(v_unused_1204_);
v___x_1195_ = v_x_1183_;
v_isShared_1196_ = v_isSharedCheck_1203_;
goto v_resetjp_1194_;
}
else
{
lean_dec(v_x_1183_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1203_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1200_; 
v___x_1197_ = lean_box(0);
v___x_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1198_, 0, v_live_1182_);
lean_ctor_set(v___x_1198_, 1, v___x_1197_);
if (v_isShared_1196_ == 0)
{
lean_ctor_set(v___x_1195_, 0, v___x_1198_);
v___x_1200_ = v___x_1195_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v___x_1198_);
v___x_1200_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
lean_object* v___x_1201_; 
v___x_1201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1200_);
return v___x_1201_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed(lean_object* v_live_1205_, lean_object* v_x_1206_, lean_object* v___y_1207_){
_start:
{
lean_object* v_res_1208_; 
v_res_1208_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10(v_live_1205_, v_x_1206_);
return v_res_1208_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11(lean_object* v___x_1209_, lean_object* v___y_1210_){
_start:
{
lean_object* v___x_1212_; lean_object* v_pendingProducer_1213_; lean_object* v_pendingConsumer_1214_; lean_object* v_interestWaiter_1215_; lean_object* v_closedWaiter_1216_; lean_object* v_ended_1217_; lean_object* v_pendingIncomplete_1218_; uint8_t v_closeAfterProducer_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1228_; 
v___x_1212_ = lean_st_ref_take(v___y_1210_);
v_pendingProducer_1213_ = lean_ctor_get(v___x_1212_, 0);
v_pendingConsumer_1214_ = lean_ctor_get(v___x_1212_, 1);
v_interestWaiter_1215_ = lean_ctor_get(v___x_1212_, 2);
v_closedWaiter_1216_ = lean_ctor_get(v___x_1212_, 3);
v_ended_1217_ = lean_ctor_get(v___x_1212_, 4);
v_pendingIncomplete_1218_ = lean_ctor_get(v___x_1212_, 6);
v_closeAfterProducer_1219_ = lean_ctor_get_uint8(v___x_1212_, sizeof(void*)*7);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1212_);
if (v_isSharedCheck_1228_ == 0)
{
lean_object* v_unused_1229_; 
v_unused_1229_ = lean_ctor_get(v___x_1212_, 5);
lean_dec(v_unused_1229_);
v___x_1221_ = v___x_1212_;
v_isShared_1222_ = v_isSharedCheck_1228_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_pendingIncomplete_1218_);
lean_inc(v_ended_1217_);
lean_inc(v_closedWaiter_1216_);
lean_inc(v_interestWaiter_1215_);
lean_inc(v_pendingConsumer_1214_);
lean_inc(v_pendingProducer_1213_);
lean_dec(v___x_1212_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1228_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v___x_1224_; 
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 5, v___x_1209_);
v___x_1224_ = v___x_1221_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_pendingProducer_1213_);
lean_ctor_set(v_reuseFailAlloc_1227_, 1, v_pendingConsumer_1214_);
lean_ctor_set(v_reuseFailAlloc_1227_, 2, v_interestWaiter_1215_);
lean_ctor_set(v_reuseFailAlloc_1227_, 3, v_closedWaiter_1216_);
lean_ctor_set(v_reuseFailAlloc_1227_, 4, v_ended_1217_);
lean_ctor_set(v_reuseFailAlloc_1227_, 5, v___x_1209_);
lean_ctor_set(v_reuseFailAlloc_1227_, 6, v_pendingIncomplete_1218_);
lean_ctor_set_uint8(v_reuseFailAlloc_1227_, sizeof(void*)*7, v_closeAfterProducer_1219_);
v___x_1224_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; 
v___x_1225_ = lean_st_ref_put(v___y_1210_, v___x_1224_);
v___x_1226_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_1226_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11___boxed(lean_object* v___x_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
lean_object* v_res_1233_; 
v_res_1233_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11(v___x_1230_, v___y_1231_);
lean_dec(v___y_1231_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13(lean_object* v_env_1234_, lean_object* v_inst_1235_, lean_object* v_x_1236_){
_start:
{
if (lean_ptr_tag(v_x_1236_) == 0)
{
lean_object* v_a_1238_; lean_object* v_handler_1239_; lean_object* v___x_1240_; 
v_a_1238_ = lean_ctor_get(v_x_1236_, 0);
lean_inc(v_a_1238_);
lean_dec_ref_known(v_x_1236_, 1);
v_handler_1239_ = lean_ctor_get(v_env_1234_, 0);
lean_inc(v_handler_1239_);
lean_dec_ref(v_env_1234_);
v___x_1240_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_1235_, v_handler_1239_, v_a_1238_);
return v___x_1240_;
}
else
{
lean_object* v___x_1241_; 
lean_dec_ref(v_inst_1235_);
lean_dec_ref(v_env_1234_);
v___x_1241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1241_, 0, v_x_1236_);
return v___x_1241_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13___boxed(lean_object* v_env_1242_, lean_object* v_inst_1243_, lean_object* v_x_1244_, lean_object* v___y_1245_){
_start:
{
lean_object* v_res_1246_; 
v_res_1246_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13(v_env_1242_, v_inst_1243_, v_x_1244_);
return v_res_1246_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14(lean_object* v_live_1247_, lean_object* v_a_1248_, lean_object* v_x_1249_){
_start:
{
if (lean_ptr_tag(v_x_1249_) == 0)
{
lean_object* v_a_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1259_; 
lean_dec_ref(v_a_1248_);
lean_dec_ref(v_live_1247_);
v_a_1251_ = lean_ctor_get(v_x_1249_, 0);
v_isSharedCheck_1259_ = !lean_is_exclusive(v_x_1249_);
if (v_isSharedCheck_1259_ == 0)
{
v___x_1253_ = v_x_1249_;
v_isShared_1254_ = v_isSharedCheck_1259_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_a_1251_);
lean_dec(v_x_1249_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1259_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1256_; 
if (v_isShared_1254_ == 0)
{
v___x_1256_ = v___x_1253_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v_a_1251_);
v___x_1256_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
lean_object* v___x_1257_; 
v___x_1257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1256_);
return v___x_1257_;
}
}
}
else
{
lean_object* v_a_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1282_; 
v_a_1260_ = lean_ctor_get(v_x_1249_, 0);
v_isSharedCheck_1282_ = !lean_is_exclusive(v_x_1249_);
if (v_isSharedCheck_1282_ == 0)
{
v___x_1262_ = v_x_1249_;
v_isShared_1263_ = v_isSharedCheck_1282_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_a_1260_);
lean_dec(v_x_1249_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1282_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v_responseBody_1264_; lean_object* v_handlerTask_1265_; lean_object* v_continueAnswer_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1279_; 
v_responseBody_1264_ = lean_ctor_get(v_live_1247_, 2);
v_handlerTask_1265_ = lean_ctor_get(v_live_1247_, 3);
v_continueAnswer_1266_ = lean_ctor_get(v_live_1247_, 4);
v_isSharedCheck_1279_ = !lean_is_exclusive(v_live_1247_);
if (v_isSharedCheck_1279_ == 0)
{
lean_object* v_unused_1280_; lean_object* v_unused_1281_; 
v_unused_1280_ = lean_ctor_get(v_live_1247_, 1);
lean_dec(v_unused_1280_);
v_unused_1281_ = lean_ctor_get(v_live_1247_, 0);
lean_dec(v_unused_1281_);
v___x_1268_ = v_live_1247_;
v_isShared_1269_ = v_isSharedCheck_1279_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_continueAnswer_1266_);
lean_inc(v_handlerTask_1265_);
lean_inc(v_responseBody_1264_);
lean_dec(v_live_1247_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1279_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
lean_object* v___x_1271_; 
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 1, v_a_1260_);
lean_ctor_set(v___x_1268_, 0, v_a_1248_);
v___x_1271_ = v___x_1268_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v_a_1248_);
lean_ctor_set(v_reuseFailAlloc_1278_, 1, v_a_1260_);
lean_ctor_set(v_reuseFailAlloc_1278_, 2, v_responseBody_1264_);
lean_ctor_set(v_reuseFailAlloc_1278_, 3, v_handlerTask_1265_);
lean_ctor_set(v_reuseFailAlloc_1278_, 4, v_continueAnswer_1266_);
v___x_1271_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1275_; 
v___x_1272_ = lean_box(0);
v___x_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1271_);
lean_ctor_set(v___x_1273_, 1, v___x_1272_);
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 0, v___x_1273_);
v___x_1275_ = v___x_1262_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___x_1273_);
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
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14___boxed(lean_object* v_live_1283_, lean_object* v_a_1284_, lean_object* v_x_1285_, lean_object* v___y_1286_){
_start:
{
lean_object* v_res_1287_; 
v_res_1287_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14(v_live_1283_, v_a_1284_, v_x_1285_);
return v_res_1287_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12(lean_object* v_live_1288_, lean_object* v_x_1289_){
_start:
{
if (lean_ptr_tag(v_x_1289_) == 0)
{
lean_object* v_a_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1299_; 
lean_dec_ref(v_live_1288_);
v_a_1291_ = lean_ctor_get(v_x_1289_, 0);
v_isSharedCheck_1299_ = !lean_is_exclusive(v_x_1289_);
if (v_isSharedCheck_1299_ == 0)
{
v___x_1293_ = v_x_1289_;
v_isShared_1294_ = v_isSharedCheck_1299_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_a_1291_);
lean_dec(v_x_1289_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1299_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
lean_object* v___x_1296_; 
if (v_isShared_1294_ == 0)
{
v___x_1296_ = v___x_1293_;
goto v_reusejp_1295_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v_a_1291_);
v___x_1296_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1295_;
}
v_reusejp_1295_:
{
lean_object* v___x_1297_; 
v___x_1297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
return v___x_1297_;
}
}
}
else
{
lean_object* v_a_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1314_; 
v_a_1300_ = lean_ctor_get(v_x_1289_, 0);
v_isSharedCheck_1314_ = !lean_is_exclusive(v_x_1289_);
if (v_isSharedCheck_1314_ == 0)
{
v___x_1302_ = v_x_1289_;
v_isShared_1303_ = v_isSharedCheck_1314_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_a_1300_);
lean_dec(v_x_1289_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1314_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___f_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; uint8_t v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1310_; 
v___f_1304_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14___boxed), 4, 2);
lean_closure_set(v___f_1304_, 0, v_live_1288_);
lean_closure_set(v___f_1304_, 1, v_a_1300_);
v___x_1305_ = lean_box(0);
v___x_1306_ = lean_unsigned_to_nat(0u);
v___x_1307_ = 0;
v___x_1308_ = l_Std_CloseableChannel_new___redArg(v___x_1305_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 0, v___x_1308_);
v___x_1310_ = v___x_1302_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v___x_1308_);
v___x_1310_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; 
v___x_1311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1311_, 0, v___x_1310_);
v___x_1312_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1306_, v___x_1307_, v___x_1311_, v___f_1304_);
return v___x_1312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12___boxed(lean_object* v_live_1315_, lean_object* v_x_1316_, lean_object* v___y_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12(v_live_1315_, v_x_1316_);
return v_res_1318_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(lean_object* v_requestStream_1319_, lean_object* v_response_1320_, lean_object* v_handlerTask_1321_, lean_object* v_continueAnswer_1322_, lean_object* v_____r_1323_){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1325_ = lean_box(0);
v___x_1326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1326_, 0, v_requestStream_1319_);
lean_ctor_set(v___x_1326_, 1, v_response_1320_);
lean_ctor_set(v___x_1326_, 2, v___x_1325_);
lean_ctor_set(v___x_1326_, 3, v_handlerTask_1321_);
lean_ctor_set(v___x_1326_, 4, v_continueAnswer_1322_);
v___x_1327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
lean_ctor_set(v___x_1327_, 1, v___x_1325_);
v___x_1328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1327_);
v___x_1329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1328_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15___boxed(lean_object* v_requestStream_1330_, lean_object* v_response_1331_, lean_object* v_handlerTask_1332_, lean_object* v_continueAnswer_1333_, lean_object* v_____r_1334_, lean_object* v___y_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(v_requestStream_1330_, v_response_1331_, v_handlerTask_1332_, v_continueAnswer_1333_, v_____r_1334_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17(lean_object* v_close_1337_, lean_object* v_val_1338_, lean_object* v___f_1339_, lean_object* v___f_1340_, lean_object* v_x_1341_){
_start:
{
if (lean_ptr_tag(v_x_1341_) == 0)
{
lean_object* v_a_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1351_; 
lean_dec_ref(v___f_1340_);
lean_dec_ref(v___f_1339_);
lean_dec(v_val_1338_);
lean_dec_ref(v_close_1337_);
v_a_1343_ = lean_ctor_get(v_x_1341_, 0);
v_isSharedCheck_1351_ = !lean_is_exclusive(v_x_1341_);
if (v_isSharedCheck_1351_ == 0)
{
v___x_1345_ = v_x_1341_;
v_isShared_1346_ = v_isSharedCheck_1351_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_a_1343_);
lean_dec(v_x_1341_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1351_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1348_; 
if (v_isShared_1346_ == 0)
{
v___x_1348_ = v___x_1345_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v_a_1343_);
v___x_1348_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
lean_object* v___x_1349_; 
v___x_1349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1348_);
return v___x_1349_;
}
}
}
else
{
lean_object* v_a_1352_; uint8_t v___x_1353_; 
v_a_1352_ = lean_ctor_get(v_x_1341_, 0);
lean_inc(v_a_1352_);
lean_dec_ref_known(v_x_1341_, 1);
v___x_1353_ = lean_unbox(v_a_1352_);
if (v___x_1353_ == 0)
{
lean_object* v___x_1354_; lean_object* v___x_1355_; uint8_t v___x_1356_; lean_object* v___x_1357_; 
lean_dec_ref(v___f_1340_);
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = lean_apply_2(v_close_1337_, v_val_1338_, lean_box(0));
v___x_1356_ = lean_unbox(v_a_1352_);
lean_dec(v_a_1352_);
v___x_1357_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1354_, v___x_1356_, v___x_1355_, v___f_1339_);
return v___x_1357_;
}
else
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
lean_dec(v_a_1352_);
lean_dec_ref(v___f_1339_);
lean_dec(v_val_1338_);
lean_dec_ref(v_close_1337_);
v___x_1358_ = lean_box(0);
v___x_1359_ = lean_apply_2(v___f_1340_, v___x_1358_, lean_box(0));
return v___x_1359_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17___boxed(lean_object* v_close_1360_, lean_object* v_val_1361_, lean_object* v___f_1362_, lean_object* v___f_1363_, lean_object* v_x_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
v_res_1366_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17(v_close_1360_, v_val_1361_, v___f_1362_, v___f_1363_, v_x_1364_);
return v_res_1366_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(lean_object* v_live_1367_, lean_object* v_____r_1368_){
_start:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1370_ = lean_box(0);
v___x_1371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1371_, 0, v_live_1367_);
lean_ctor_set(v___x_1371_, 1, v___x_1370_);
v___x_1372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
v___x_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed(lean_object* v_live_1374_, lean_object* v_____r_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(v_live_1374_, v_____r_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18(lean_object* v_inst_1378_, lean_object* v_____do__lift_1379_){
_start:
{
if (lean_ptr_tag(v_____do__lift_1379_) == 1)
{
lean_object* v_a_1381_; lean_object* v_close_1382_; lean_object* v_body_1383_; lean_object* v___x_1384_; 
v_a_1381_ = lean_ctor_get(v_____do__lift_1379_, 0);
lean_inc(v_a_1381_);
lean_dec_ref_known(v_____do__lift_1379_, 1);
v_close_1382_ = lean_ctor_get(v_inst_1378_, 1);
lean_inc_ref(v_close_1382_);
lean_dec_ref(v_inst_1378_);
v_body_1383_ = lean_ctor_get(v_a_1381_, 1);
lean_inc(v_body_1383_);
lean_dec(v_a_1381_);
v___x_1384_ = lean_apply_2(v_close_1382_, v_body_1383_, lean_box(0));
return v___x_1384_;
}
else
{
lean_object* v___x_1385_; 
lean_dec_ref(v_____do__lift_1379_);
lean_dec_ref(v_inst_1378_);
v___x_1385_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_1385_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18___boxed(lean_object* v_inst_1386_, lean_object* v_____do__lift_1387_, lean_object* v___y_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18(v_inst_1386_, v_____do__lift_1387_);
return v_res_1389_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3(void){
_start:
{
lean_object* v___x_1393_; 
v___x_1393_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_1393_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4(void){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v___x_1394_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8(void){
_start:
{
lean_object* v___x_1400_; lean_object* v___f_1401_; lean_object* v___f_1402_; 
v___x_1400_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4);
v___f_1401_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__7));
v___f_1402_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1402_, 0, v___f_1401_);
lean_closure_set(v___f_1402_, 1, v___x_1400_);
return v___f_1402_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(lean_object* v_inst_1404_, lean_object* v_inst_1405_, lean_object* v_inst_1406_, lean_object* v_env_1407_, lean_object* v_live_1408_, lean_object* v_x_1409_){
_start:
{
lean_object* v___x_1411_; 
v___x_1411_ = l_instMonadBaseIO;
switch(lean_obj_tag(v_x_1409_))
{
case 0:
{
lean_object* v_data_1412_; lean_object* v_outbox_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
lean_dec_ref(v_inst_1406_);
v_data_1412_ = lean_ctor_get(v_x_1409_, 0);
lean_inc_ref(v_data_1412_);
lean_dec_ref_known(v_x_1409_, 1);
v_outbox_1413_ = lean_ctor_get(v_env_1407_, 4);
v___x_1414_ = lean_unsigned_to_nat(65536u);
lean_inc_ref(v_outbox_1413_);
v___x_1415_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_push___boxed), 6, 5);
lean_closure_set(v___x_1415_, 0, lean_box(0));
lean_closure_set(v___x_1415_, 1, v_inst_1404_);
lean_closure_set(v___x_1415_, 2, v_outbox_1413_);
lean_closure_set(v___x_1415_, 3, v_data_1412_);
lean_closure_set(v___x_1415_, 4, v___x_1414_);
v___x_1416_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_1405_, v_env_1407_, v_live_1408_, v___x_1415_);
return v___x_1416_;
}
case 1:
{
lean_object* v_outbox_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1404_);
v_outbox_1417_ = lean_ctor_get(v_env_1407_, 4);
lean_inc_ref(v_outbox_1417_);
v___x_1418_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitWritten___boxed), 3, 2);
lean_closure_set(v___x_1418_, 0, lean_box(0));
lean_closure_set(v___x_1418_, 1, v_outbox_1417_);
v___x_1419_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_1405_, v_env_1407_, v_live_1408_, v___x_1418_);
return v___x_1419_;
}
case 2:
{
lean_object* v_outbox_1420_; lean_object* v___f_1421_; lean_object* v___f_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1404_);
v_outbox_1420_ = lean_ctor_get(v_env_1407_, 4);
v___f_1421_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__0));
lean_inc_ref_n(v_outbox_1420_, 2);
v___f_1422_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1422_, 0, v_outbox_1420_);
lean_closure_set(v___f_1422_, 1, v___f_1421_);
v___x_1423_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___boxed), 3, 2);
lean_closure_set(v___x_1423_, 0, lean_box(0));
lean_closure_set(v___x_1423_, 1, v_outbox_1420_);
v___x_1424_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_1424_, 0, lean_box(0));
lean_closure_set(v___x_1424_, 1, lean_box(0));
lean_closure_set(v___x_1424_, 2, lean_box(0));
lean_closure_set(v___x_1424_, 3, v___x_1423_);
lean_closure_set(v___x_1424_, 4, v___f_1422_);
v___x_1425_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_1405_, v_env_1407_, v_live_1408_, v___x_1424_);
return v___x_1425_;
}
case 3:
{
lean_object* v_toApplicative_1426_; lean_object* v_toFunctor_1427_; lean_object* v_head_1428_; lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1455_; 
v_toApplicative_1426_ = lean_ctor_get(v___x_1411_, 0);
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1404_);
v_toFunctor_1427_ = lean_ctor_get(v_toApplicative_1426_, 0);
v_head_1428_ = lean_ctor_get(v_x_1409_, 0);
v_isSharedCheck_1455_ = !lean_is_exclusive(v_x_1409_);
if (v_isSharedCheck_1455_ == 0)
{
v___x_1430_ = v_x_1409_;
v_isShared_1431_ = v_isSharedCheck_1455_;
goto v_resetjp_1429_;
}
else
{
lean_inc(v_head_1428_);
lean_dec(v_x_1409_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1455_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v_onRequest_1432_; lean_object* v_handler_1433_; lean_object* v_extensions_1434_; lean_object* v_connectionContext_1435_; lean_object* v_requestStream_1436_; lean_object* v_response_1437_; lean_object* v_responseBody_1438_; lean_object* v_continueAnswer_1439_; lean_object* v___f_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___f_1444_; uint8_t v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1451_; 
v_onRequest_1432_ = lean_ctor_get(v_inst_1405_, 1);
lean_inc_ref(v_onRequest_1432_);
lean_dec_ref(v_inst_1405_);
v_handler_1433_ = lean_ctor_get(v_env_1407_, 0);
lean_inc(v_handler_1433_);
v_extensions_1434_ = lean_ctor_get(v_env_1407_, 2);
lean_inc(v_extensions_1434_);
v_connectionContext_1435_ = lean_ctor_get(v_env_1407_, 6);
lean_inc_ref(v_connectionContext_1435_);
lean_dec_ref(v_env_1407_);
v_requestStream_1436_ = lean_ctor_get(v_live_1408_, 0);
lean_inc_ref_n(v_requestStream_1436_, 2);
v_response_1437_ = lean_ctor_get(v_live_1408_, 1);
lean_inc_ref(v_response_1437_);
v_responseBody_1438_ = lean_ctor_get(v_live_1408_, 2);
lean_inc(v_responseBody_1438_);
v_continueAnswer_1439_ = lean_ctor_get(v_live_1408_, 4);
lean_inc(v_continueAnswer_1439_);
lean_dec_ref(v_live_1408_);
v___f_1440_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__1));
v___x_1441_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1441_, 0, v_head_1428_);
lean_ctor_set(v___x_1441_, 1, v_requestStream_1436_);
lean_ctor_set(v___x_1441_, 2, v_extensions_1434_);
v___x_1442_ = lean_apply_3(v_onRequest_1432_, v_handler_1433_, v___x_1441_, v_connectionContext_1435_);
v___x_1443_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_toFunctor_1427_);
v___f_1444_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4___boxed), 8, 6);
lean_closure_set(v___f_1444_, 0, v_requestStream_1436_);
lean_closure_set(v___f_1444_, 1, v_response_1437_);
lean_closure_set(v___f_1444_, 2, v_responseBody_1438_);
lean_closure_set(v___f_1444_, 3, v_continueAnswer_1439_);
lean_closure_set(v___f_1444_, 4, v_toFunctor_1427_);
lean_closure_set(v___f_1444_, 5, v___x_1443_);
v___x_1445_ = 0;
v___x_1446_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1446_, 0, lean_box(0));
lean_closure_set(v___x_1446_, 1, v___x_1442_);
v___x_1447_ = lean_io_as_task(v___x_1446_, v___x_1443_);
v___x_1448_ = 1;
v___x_1449_ = lean_task_bind(v___x_1447_, v___f_1440_, v___x_1443_, v___x_1448_);
if (v_isShared_1431_ == 0)
{
lean_ctor_set_tag(v___x_1430_, 1);
lean_ctor_set(v___x_1430_, 0, v___x_1449_);
v___x_1451_ = v___x_1430_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v___x_1449_);
v___x_1451_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; 
v___x_1452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1452_, 0, v___x_1451_);
v___x_1453_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1443_, v___x_1445_, v___x_1452_, v___f_1444_);
return v___x_1453_;
}
}
}
case 4:
{
lean_object* v_head_1456_; lean_object* v___x_1458_; uint8_t v_isShared_1459_; uint8_t v_isSharedCheck_1471_; 
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1404_);
v_head_1456_ = lean_ctor_get(v_x_1409_, 0);
v_isSharedCheck_1471_ = !lean_is_exclusive(v_x_1409_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1458_ = v_x_1409_;
v_isShared_1459_ = v_isSharedCheck_1471_;
goto v_resetjp_1457_;
}
else
{
lean_inc(v_head_1456_);
lean_dec(v_x_1409_);
v___x_1458_ = lean_box(0);
v_isShared_1459_ = v_isSharedCheck_1471_;
goto v_resetjp_1457_;
}
v_resetjp_1457_:
{
lean_object* v___f_1460_; lean_object* v___f_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; uint8_t v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1467_; 
v___f_1460_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__2));
v___f_1461_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9___boxed), 7, 5);
lean_closure_set(v___f_1461_, 0, v_inst_1405_);
lean_closure_set(v___f_1461_, 1, v_env_1407_);
lean_closure_set(v___f_1461_, 2, v_live_1408_);
lean_closure_set(v___f_1461_, 3, v_head_1456_);
lean_closure_set(v___f_1461_, 4, v___f_1460_);
v___x_1462_ = lean_box(0);
v___x_1463_ = lean_unsigned_to_nat(0u);
v___x_1464_ = 0;
v___x_1465_ = l_Std_CloseableChannel_new___redArg(v___x_1462_);
if (v_isShared_1459_ == 0)
{
lean_ctor_set_tag(v___x_1458_, 1);
lean_ctor_set(v___x_1458_, 0, v___x_1465_);
v___x_1467_ = v___x_1458_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1465_);
v___x_1467_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
lean_object* v___x_1468_; lean_object* v___x_1469_; 
v___x_1468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
v___x_1469_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1463_, v___x_1464_, v___x_1468_, v___f_1461_);
return v___x_1469_;
}
}
}
case 5:
{
lean_object* v_size_1472_; lean_object* v___x_1474_; uint8_t v_isShared_1475_; uint8_t v_isSharedCheck_1490_; 
lean_dec_ref(v_env_1407_);
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1405_);
lean_dec_ref(v_inst_1404_);
v_size_1472_ = lean_ctor_get(v_x_1409_, 0);
v_isSharedCheck_1490_ = !lean_is_exclusive(v_x_1409_);
if (v_isSharedCheck_1490_ == 0)
{
v___x_1474_ = v_x_1409_;
v_isShared_1475_ = v_isSharedCheck_1490_;
goto v_resetjp_1473_;
}
else
{
lean_inc(v_size_1472_);
lean_dec(v_x_1409_);
v___x_1474_ = lean_box(0);
v_isShared_1475_ = v_isSharedCheck_1490_;
goto v_resetjp_1473_;
}
v_resetjp_1473_:
{
lean_object* v_requestStream_1476_; lean_object* v___f_1477_; lean_object* v___x_1479_; 
v_requestStream_1476_ = lean_ctor_get(v_live_1408_, 0);
lean_inc_ref(v_requestStream_1476_);
v___f_1477_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1477_, 0, v_live_1408_);
if (v_isShared_1475_ == 0)
{
lean_ctor_set_tag(v___x_1474_, 1);
v___x_1479_ = v___x_1474_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v_size_1472_);
v___x_1479_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
lean_object* v___f_1480_; lean_object* v___x_1481_; uint8_t v___x_1482_; lean_object* v___x_1483_; lean_object* v___f_1484_; lean_object* v___f_1485_; lean_object* v___x_3141__overap_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
v___f_1480_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11___boxed), 3, 1);
lean_closure_set(v___f_1480_, 0, v___x_1479_);
v___x_1481_ = lean_unsigned_to_nat(0u);
v___x_1482_ = 0;
v___x_1483_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3);
v___f_1484_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8);
v___f_1485_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__9));
v___x_3141__overap_1486_ = l_Std_Mutex_atomically___redArg(v___x_1483_, v___f_1484_, v___f_1485_, v_requestStream_1476_, v___f_1480_);
v___x_1487_ = lean_apply_1(v___x_3141__overap_1486_, lean_box(0));
v___x_1488_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1481_, v___x_1482_, v___x_1487_, v___f_1477_);
return v___x_1488_;
}
}
}
case 6:
{
lean_object* v_chunk_1491_; uint8_t v_incomplete_1492_; uint8_t v_final_1493_; lean_object* v_requestStream_1494_; lean_object* v___f_1495_; lean_object* v___f_1496_; lean_object* v___x_1497_; uint8_t v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1404_);
v_chunk_1491_ = lean_ctor_get(v_x_1409_, 0);
lean_inc_ref(v_chunk_1491_);
v_incomplete_1492_ = lean_ctor_get_uint8(v_x_1409_, sizeof(void*)*1);
v_final_1493_ = lean_ctor_get_uint8(v_x_1409_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_x_1409_, 1);
v_requestStream_1494_ = lean_ctor_get(v_live_1408_, 0);
lean_inc_ref(v_requestStream_1494_);
v___f_1495_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1495_, 0, v_live_1408_);
v___f_1496_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13___boxed), 4, 2);
lean_closure_set(v___f_1496_, 0, v_env_1407_);
lean_closure_set(v___f_1496_, 1, v_inst_1405_);
v___x_1497_ = lean_unsigned_to_nat(0u);
v___x_1498_ = 0;
v___x_1499_ = l_Std_Http_Body_Stream_offer(v_requestStream_1494_, v_chunk_1491_, v_incomplete_1492_, v_final_1493_);
v___x_1500_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1497_, v___x_1498_, v___x_1499_, v___f_1496_);
v___x_1501_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1497_, v___x_1498_, v___x_1500_, v___f_1495_);
return v___x_1501_;
}
case 7:
{
lean_object* v_reason_1502_; lean_object* v_requestStream_1503_; lean_object* v___f_1504_; lean_object* v___x_1505_; uint8_t v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; 
lean_dec_ref(v_env_1407_);
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1405_);
lean_dec_ref(v_inst_1404_);
v_reason_1502_ = lean_ctor_get(v_x_1409_, 0);
lean_inc_ref(v_reason_1502_);
lean_dec_ref_known(v_x_1409_, 1);
v_requestStream_1503_ = lean_ctor_get(v_live_1408_, 0);
lean_inc_ref(v_requestStream_1503_);
v___f_1504_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1504_, 0, v_live_1408_);
v___x_1505_ = lean_unsigned_to_nat(0u);
v___x_1506_ = 0;
v___x_1507_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(v_requestStream_1503_, v_reason_1502_);
v___x_1508_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1505_, v___x_1506_, v___x_1507_, v___f_1504_);
return v___x_1508_;
}
case 8:
{
lean_object* v___f_1509_; lean_object* v___x_1510_; uint8_t v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
lean_dec_ref(v_env_1407_);
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1405_);
lean_dec_ref(v_inst_1404_);
v___f_1509_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12___boxed), 3, 1);
lean_closure_set(v___f_1509_, 0, v_live_1408_);
v___x_1510_ = lean_unsigned_to_nat(0u);
v___x_1511_ = 0;
v___x_1512_ = l_Std_Http_Body_mkStream();
v___x_1513_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1510_, v___x_1511_, v___x_1512_, v___f_1509_);
return v___x_1513_;
}
case 9:
{
lean_object* v_requestStream_1514_; lean_object* v_response_1515_; lean_object* v_responseBody_1516_; lean_object* v_handlerTask_1517_; lean_object* v_continueAnswer_1518_; lean_object* v___f_1519_; 
lean_dec_ref(v_env_1407_);
lean_dec_ref(v_inst_1405_);
lean_dec_ref(v_inst_1404_);
v_requestStream_1514_ = lean_ctor_get(v_live_1408_, 0);
lean_inc_ref_n(v_requestStream_1514_, 2);
v_response_1515_ = lean_ctor_get(v_live_1408_, 1);
lean_inc_ref_n(v_response_1515_, 2);
v_responseBody_1516_ = lean_ctor_get(v_live_1408_, 2);
lean_inc(v_responseBody_1516_);
v_handlerTask_1517_ = lean_ctor_get(v_live_1408_, 3);
lean_inc_n(v_handlerTask_1517_, 2);
v_continueAnswer_1518_ = lean_ctor_get(v_live_1408_, 4);
lean_inc_n(v_continueAnswer_1518_, 2);
lean_dec_ref(v_live_1408_);
v___f_1519_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15___boxed), 6, 4);
lean_closure_set(v___f_1519_, 0, v_requestStream_1514_);
lean_closure_set(v___f_1519_, 1, v_response_1515_);
lean_closure_set(v___f_1519_, 2, v_handlerTask_1517_);
lean_closure_set(v___f_1519_, 3, v_continueAnswer_1518_);
if (lean_obj_tag(v_responseBody_1516_) == 1)
{
lean_object* v_val_1520_; lean_object* v_close_1521_; lean_object* v_isClosed_1522_; lean_object* v___f_1523_; lean_object* v___f_1524_; lean_object* v___x_1525_; uint8_t v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
lean_dec(v_continueAnswer_1518_);
lean_dec(v_handlerTask_1517_);
lean_dec_ref(v_response_1515_);
lean_dec_ref(v_requestStream_1514_);
v_val_1520_ = lean_ctor_get(v_responseBody_1516_, 0);
lean_inc_n(v_val_1520_, 2);
lean_dec_ref_known(v_responseBody_1516_, 1);
v_close_1521_ = lean_ctor_get(v_inst_1406_, 1);
lean_inc_ref(v_close_1521_);
v_isClosed_1522_ = lean_ctor_get(v_inst_1406_, 2);
lean_inc_ref(v_isClosed_1522_);
lean_dec_ref(v_inst_1406_);
lean_inc_ref(v___f_1519_);
v___f_1523_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1523_, 0, v___f_1519_);
v___f_1524_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17___boxed), 6, 4);
lean_closure_set(v___f_1524_, 0, v_close_1521_);
lean_closure_set(v___f_1524_, 1, v_val_1520_);
lean_closure_set(v___f_1524_, 2, v___f_1523_);
lean_closure_set(v___f_1524_, 3, v___f_1519_);
v___x_1525_ = lean_unsigned_to_nat(0u);
v___x_1526_ = 0;
v___x_1527_ = lean_apply_2(v_isClosed_1522_, v_val_1520_, lean_box(0));
v___x_1528_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1525_, v___x_1526_, v___x_1527_, v___f_1524_);
return v___x_1528_;
}
else
{
lean_object* v___x_1529_; lean_object* v___x_1530_; 
lean_dec_ref(v___f_1519_);
lean_dec(v_responseBody_1516_);
lean_dec_ref(v_inst_1406_);
v___x_1529_ = lean_box(0);
v___x_1530_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(v_requestStream_1514_, v_response_1515_, v_handlerTask_1517_, v_continueAnswer_1518_, v___x_1529_);
return v___x_1530_;
}
}
case 10:
{
lean_object* v_handlerTask_1531_; lean_object* v___f_1532_; 
lean_dec_ref(v_env_1407_);
lean_dec_ref(v_inst_1405_);
lean_dec_ref(v_inst_1404_);
v_handlerTask_1531_ = lean_ctor_get(v_live_1408_, 3);
lean_inc_ref(v_live_1408_);
v___f_1532_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_1532_, 0, v_live_1408_);
if (lean_obj_tag(v_handlerTask_1531_) == 1)
{
lean_object* v_val_1533_; lean_object* v___f_1534_; lean_object* v___f_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; uint8_t v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; 
lean_inc_ref(v_handlerTask_1531_);
lean_dec_ref(v_live_1408_);
v_val_1533_ = lean_ctor_get(v_handlerTask_1531_, 0);
lean_inc(v_val_1533_);
lean_dec_ref_known(v_handlerTask_1531_, 1);
v___f_1534_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18___boxed), 3, 1);
lean_closure_set(v___f_1534_, 0, v_inst_1406_);
v___f_1535_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1535_, 0, v___f_1532_);
v___x_1536_ = lean_alloc_closure((void*)(l_Std_Async_Async_ofTask___boxed), 3, 2);
lean_closure_set(v___x_1536_, 0, lean_box(0));
lean_closure_set(v___x_1536_, 1, v_val_1533_);
v___x_1537_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_1537_, 0, lean_box(0));
lean_closure_set(v___x_1537_, 1, lean_box(0));
lean_closure_set(v___x_1537_, 2, lean_box(0));
lean_closure_set(v___x_1537_, 3, v___x_1536_);
lean_closure_set(v___x_1537_, 4, v___f_1534_);
v___x_1538_ = lean_unsigned_to_nat(0u);
v___x_1539_ = 0;
v___x_1540_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1540_, 0, lean_box(0));
lean_closure_set(v___x_1540_, 1, v___x_1537_);
v___x_1541_ = lean_io_as_task(v___x_1540_, v___x_1538_);
lean_dec_ref(v___x_1541_);
v___x_1542_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
v___x_1543_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1538_, v___x_1539_, v___x_1542_, v___f_1535_);
return v___x_1543_;
}
else
{
lean_object* v___x_1544_; lean_object* v___x_1545_; 
lean_dec_ref(v___f_1532_);
lean_dec_ref(v_inst_1406_);
v___x_1544_ = lean_box(0);
v___x_1545_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(v_live_1408_, v___x_1544_);
return v___x_1545_;
}
}
case 11:
{
lean_object* v_err_1546_; lean_object* v_handler_1547_; lean_object* v___f_1548_; lean_object* v___x_1549_; uint8_t v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1404_);
v_err_1546_ = lean_ctor_get(v_x_1409_, 0);
lean_inc(v_err_1546_);
lean_dec_ref_known(v_x_1409_, 1);
v_handler_1547_ = lean_ctor_get(v_env_1407_, 0);
lean_inc(v_handler_1547_);
lean_dec_ref(v_env_1407_);
v___f_1548_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1548_, 0, v_live_1408_);
v___x_1549_ = lean_unsigned_to_nat(0u);
v___x_1550_ = 0;
v___x_1551_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_1405_, v_handler_1547_, v_err_1546_);
v___x_1552_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1549_, v___x_1550_, v___x_1551_, v___f_1548_);
return v___x_1552_;
}
case 12:
{
uint8_t v_linger_1553_; lean_object* v___f_1554_; 
lean_dec_ref(v_inst_1406_);
lean_dec_ref(v_inst_1405_);
v_linger_1553_ = lean_ctor_get_uint8(v_x_1409_, 0);
lean_dec_ref_known(v_x_1409_, 0);
lean_inc_ref(v_live_1408_);
v___f_1554_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_1554_, 0, v_live_1408_);
if (v_linger_1553_ == 0)
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
lean_dec_ref(v___f_1554_);
lean_dec_ref(v_env_1407_);
lean_dec_ref(v_inst_1404_);
v___x_1555_ = lean_box(0);
v___x_1556_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(v_live_1408_, v___x_1555_);
return v___x_1556_;
}
else
{
lean_object* v_config_1557_; lean_object* v_socket_1558_; lean_object* v_serverContext_1559_; lean_object* v_lingeringTimeout_1560_; lean_object* v_maximumRecvSize_1561_; lean_object* v___f_1562_; uint64_t v___x_1563_; lean_object* v___x_1564_; uint8_t v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; 
lean_dec_ref(v_live_1408_);
v_config_1557_ = lean_ctor_get(v_env_1407_, 1);
lean_inc_ref(v_config_1557_);
v_socket_1558_ = lean_ctor_get(v_env_1407_, 3);
lean_inc(v_socket_1558_);
v_serverContext_1559_ = lean_ctor_get(v_env_1407_, 5);
lean_inc_ref(v_serverContext_1559_);
lean_dec_ref(v_env_1407_);
v_lingeringTimeout_1560_ = lean_ctor_get(v_config_1557_, 4);
lean_inc(v_lingeringTimeout_1560_);
v_maximumRecvSize_1561_ = lean_ctor_get(v_config_1557_, 8);
lean_inc(v_maximumRecvSize_1561_);
lean_dec_ref(v_config_1557_);
v___f_1562_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1562_, 0, v___f_1554_);
v___x_1563_ = lean_uint64_of_nat(v_maximumRecvSize_1561_);
lean_dec(v_maximumRecvSize_1561_);
v___x_1564_ = lean_unsigned_to_nat(0u);
v___x_1565_ = 0;
v___x_1566_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(v_inst_1404_, v_socket_1558_, v_lingeringTimeout_1560_, v___x_1563_, v_serverContext_1559_);
v___x_1567_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1564_, v___x_1565_, v___x_1566_, v___f_1562_);
return v___x_1567_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___boxed(lean_object* v_inst_1568_, lean_object* v_inst_1569_, lean_object* v_inst_1570_, lean_object* v_env_1571_, lean_object* v_live_1572_, lean_object* v_x_1573_, lean_object* v_a_1574_){
_start:
{
lean_object* v_res_1575_; 
v_res_1575_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(v_inst_1568_, v_inst_1569_, v_inst_1570_, v_env_1571_, v_live_1572_, v_x_1573_);
return v_res_1575_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform(lean_object* v_00_u03b1_1576_, lean_object* v_00_u03c3_1577_, lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_inst_1580_, lean_object* v_env_1581_, lean_object* v_live_1582_, lean_object* v_x_1583_){
_start:
{
lean_object* v___x_1585_; 
v___x_1585_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(v_inst_1578_, v_inst_1579_, v_inst_1580_, v_env_1581_, v_live_1582_, v_x_1583_);
return v___x_1585_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___boxed(lean_object* v_00_u03b1_1586_, lean_object* v_00_u03c3_1587_, lean_object* v_inst_1588_, lean_object* v_inst_1589_, lean_object* v_inst_1590_, lean_object* v_env_1591_, lean_object* v_live_1592_, lean_object* v_x_1593_, lean_object* v_a_1594_){
_start:
{
lean_object* v_res_1595_; 
v_res_1595_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform(v_00_u03b1_1586_, v_00_u03c3_1587_, v_inst_1588_, v_inst_1589_, v_inst_1590_, v_env_1591_, v_live_1592_, v_x_1593_);
return v_res_1595_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0(lean_object* v_snd_1596_, lean_object* v_x_1597_){
_start:
{
if (lean_ptr_tag(v_x_1597_) == 0)
{
lean_object* v_a_1599_; lean_object* v___x_1601_; uint8_t v_isShared_1602_; uint8_t v_isSharedCheck_1607_; 
lean_dec(v_snd_1596_);
v_a_1599_ = lean_ctor_get(v_x_1597_, 0);
v_isSharedCheck_1607_ = !lean_is_exclusive(v_x_1597_);
if (v_isSharedCheck_1607_ == 0)
{
v___x_1601_ = v_x_1597_;
v_isShared_1602_ = v_isSharedCheck_1607_;
goto v_resetjp_1600_;
}
else
{
lean_inc(v_a_1599_);
lean_dec(v_x_1597_);
v___x_1601_ = lean_box(0);
v_isShared_1602_ = v_isSharedCheck_1607_;
goto v_resetjp_1600_;
}
v_resetjp_1600_:
{
lean_object* v___x_1604_; 
if (v_isShared_1602_ == 0)
{
v___x_1604_ = v___x_1601_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_a_1599_);
v___x_1604_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
lean_object* v___x_1605_; 
v___x_1605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1604_);
return v___x_1605_;
}
}
}
else
{
lean_object* v_a_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1647_; 
v_a_1608_ = lean_ctor_get(v_x_1597_, 0);
v_isSharedCheck_1647_ = !lean_is_exclusive(v_x_1597_);
if (v_isSharedCheck_1647_ == 0)
{
v___x_1610_ = v_x_1597_;
v_isShared_1611_ = v_isSharedCheck_1647_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_a_1608_);
lean_dec(v_x_1597_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1647_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v_snd_1612_; 
v_snd_1612_ = lean_ctor_get(v_a_1608_, 1);
lean_inc(v_snd_1612_);
if (lean_obj_tag(v_snd_1612_) == 1)
{
lean_object* v_val_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1632_; 
lean_dec(v_snd_1596_);
v_val_1613_ = lean_ctor_get(v_snd_1612_, 0);
v_isSharedCheck_1632_ = !lean_is_exclusive(v_snd_1612_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1615_ = v_snd_1612_;
v_isShared_1616_ = v_isSharedCheck_1632_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_val_1613_);
lean_dec(v_snd_1612_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1632_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
uint8_t v___x_1617_; 
v___x_1617_ = lean_unbox(v_val_1613_);
lean_dec(v_val_1613_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1619_; 
if (v_isShared_1616_ == 0)
{
lean_ctor_set_tag(v___x_1615_, 0);
lean_ctor_set(v___x_1615_, 0, v_a_1608_);
v___x_1619_ = v___x_1615_;
goto v_reusejp_1618_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_a_1608_);
v___x_1619_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1618_;
}
v_reusejp_1618_:
{
lean_object* v___x_1621_; 
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 0, v___x_1619_);
v___x_1621_ = v___x_1610_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v___x_1619_);
v___x_1621_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
lean_object* v___x_1622_; 
v___x_1622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1622_, 0, v___x_1621_);
return v___x_1622_;
}
}
}
else
{
lean_object* v___x_1626_; 
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 0, v_a_1608_);
v___x_1626_ = v___x_1615_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v_a_1608_);
v___x_1626_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
lean_object* v___x_1628_; 
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 0, v___x_1626_);
v___x_1628_ = v___x_1610_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v___x_1626_);
v___x_1628_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
lean_object* v___x_1629_; 
v___x_1629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1628_);
return v___x_1629_;
}
}
}
}
}
else
{
lean_object* v_fst_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1645_; 
lean_dec(v_snd_1612_);
v_fst_1633_ = lean_ctor_get(v_a_1608_, 0);
v_isSharedCheck_1645_ = !lean_is_exclusive(v_a_1608_);
if (v_isSharedCheck_1645_ == 0)
{
lean_object* v_unused_1646_; 
v_unused_1646_ = lean_ctor_get(v_a_1608_, 1);
lean_dec(v_unused_1646_);
v___x_1635_ = v_a_1608_;
v_isShared_1636_ = v_isSharedCheck_1645_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_fst_1633_);
lean_dec(v_a_1608_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1645_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1638_; 
if (v_isShared_1636_ == 0)
{
lean_ctor_set(v___x_1635_, 1, v_snd_1596_);
v___x_1638_ = v___x_1635_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v_fst_1633_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v_snd_1596_);
v___x_1638_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
lean_object* v___x_1639_; lean_object* v___x_1641_; 
v___x_1639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1638_);
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 0, v___x_1639_);
v___x_1641_ = v___x_1610_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v___x_1639_);
v___x_1641_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
lean_object* v___x_1642_; 
v___x_1642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1641_);
return v___x_1642_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0___boxed(lean_object* v_snd_1648_, lean_object* v_x_1649_, lean_object* v___y_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0(v_snd_1648_, v_x_1649_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1(lean_object* v_inst_1652_, lean_object* v_inst_1653_, lean_object* v_inst_1654_, lean_object* v_env_1655_, lean_object* v_cmd_1656_, lean_object* v_____s_1657_){
_start:
{
lean_object* v_fst_1659_; lean_object* v_snd_1660_; lean_object* v___f_1661_; lean_object* v___x_1662_; uint8_t v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; 
v_fst_1659_ = lean_ctor_get(v_____s_1657_, 0);
lean_inc(v_fst_1659_);
v_snd_1660_ = lean_ctor_get(v_____s_1657_, 1);
lean_inc(v_snd_1660_);
lean_dec_ref(v_____s_1657_);
v___f_1661_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1661_, 0, v_snd_1660_);
v___x_1662_ = lean_unsigned_to_nat(0u);
v___x_1663_ = 0;
v___x_1664_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(v_inst_1652_, v_inst_1653_, v_inst_1654_, v_env_1655_, v_fst_1659_, v_cmd_1656_);
v___x_1665_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1662_, v___x_1663_, v___x_1664_, v___f_1661_);
return v___x_1665_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1___boxed(lean_object* v_inst_1666_, lean_object* v_inst_1667_, lean_object* v_inst_1668_, lean_object* v_env_1669_, lean_object* v_cmd_1670_, lean_object* v_____s_1671_, lean_object* v___y_1672_){
_start:
{
lean_object* v_res_1673_; 
v_res_1673_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1(v_inst_1666_, v_inst_1667_, v_inst_1668_, v_env_1669_, v_cmd_1670_, v_____s_1671_);
return v_res_1673_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2(lean_object* v_x_1674_){
_start:
{
if (lean_ptr_tag(v_x_1674_) == 0)
{
lean_object* v___x_1676_; 
v___x_1676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1676_, 0, v_x_1674_);
return v___x_1676_;
}
else
{
lean_object* v_a_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1694_; 
v_a_1677_ = lean_ctor_get(v_x_1674_, 0);
v_isSharedCheck_1694_ = !lean_is_exclusive(v_x_1674_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1679_ = v_x_1674_;
v_isShared_1680_ = v_isSharedCheck_1694_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_a_1677_);
lean_dec(v_x_1674_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1694_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v_fst_1681_; lean_object* v_snd_1682_; lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1693_; 
v_fst_1681_ = lean_ctor_get(v_a_1677_, 0);
v_snd_1682_ = lean_ctor_get(v_a_1677_, 1);
v_isSharedCheck_1693_ = !lean_is_exclusive(v_a_1677_);
if (v_isSharedCheck_1693_ == 0)
{
v___x_1684_ = v_a_1677_;
v_isShared_1685_ = v_isSharedCheck_1693_;
goto v_resetjp_1683_;
}
else
{
lean_inc(v_snd_1682_);
lean_inc(v_fst_1681_);
lean_dec(v_a_1677_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1693_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v___x_1687_; 
if (v_isShared_1685_ == 0)
{
v___x_1687_ = v___x_1684_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v_fst_1681_);
lean_ctor_set(v_reuseFailAlloc_1692_, 1, v_snd_1682_);
v___x_1687_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
lean_object* v___x_1689_; 
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 0, v___x_1687_);
v___x_1689_ = v___x_1679_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v___x_1687_);
v___x_1689_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1690_; 
v___x_1690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1690_, 0, v___x_1689_);
return v___x_1690_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2___boxed(lean_object* v_x_1695_, lean_object* v___y_1696_){
_start:
{
lean_object* v_res_1697_; 
v_res_1697_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2(v_x_1695_);
return v_res_1697_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3(lean_object* v_cmds_1698_, lean_object* v_i_1699_){
_start:
{
lean_object* v___x_1700_; uint8_t v___x_1701_; 
v___x_1700_ = lean_array_get_size(v_cmds_1698_);
v___x_1701_ = lean_nat_dec_lt(v_i_1699_, v___x_1700_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; 
v___x_1702_ = lean_box(0);
return v___x_1702_;
}
else
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1703_ = lean_array_fget_borrowed(v_cmds_1698_, v_i_1699_);
v___x_1704_ = lean_unsigned_to_nat(1u);
v___x_1705_ = lean_nat_add(v_i_1699_, v___x_1704_);
lean_inc(v___x_1703_);
v___x_1706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1706_, 0, v___x_1703_);
lean_ctor_set(v___x_1706_, 1, v___x_1705_);
v___x_1707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1706_);
return v___x_1707_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3___boxed(lean_object* v_cmds_1708_, lean_object* v_i_1709_){
_start:
{
lean_object* v_res_1710_; 
v_res_1710_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3(v_cmds_1708_, v_i_1709_);
lean_dec(v_i_1709_);
lean_dec_ref(v_cmds_1708_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(lean_object* v_inst_1712_, lean_object* v_inst_1713_, lean_object* v_inst_1714_, lean_object* v_env_1715_, lean_object* v_live_1716_, lean_object* v_cmds_1717_){
_start:
{
lean_object* v___f_1719_; lean_object* v___f_1720_; lean_object* v___f_1721_; lean_object* v_written_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; uint8_t v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___f_1719_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1___boxed), 7, 4);
lean_closure_set(v___f_1719_, 0, v_inst_1712_);
lean_closure_set(v___f_1719_, 1, v_inst_1713_);
lean_closure_set(v___f_1719_, 2, v_inst_1714_);
lean_closure_set(v___f_1719_, 3, v_env_1715_);
v___f_1720_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___closed__0));
v___f_1721_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3___boxed), 2, 1);
lean_closure_set(v___f_1721_, 0, v_cmds_1717_);
v_written_1722_ = lean_box(0);
v___x_1723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1723_, 0, v_live_1716_);
lean_ctor_set(v___x_1723_, 1, v_written_1722_);
v___x_1724_ = lean_unsigned_to_nat(0u);
v___x_1725_ = 0;
v___x_1726_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_1721_, v___f_1719_, v___x_1724_, v___x_1724_, v___x_1723_);
v___x_1727_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1724_, v___x_1725_, v___x_1726_, v___f_1720_);
return v___x_1727_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___boxed(lean_object* v_inst_1728_, lean_object* v_inst_1729_, lean_object* v_inst_1730_, lean_object* v_env_1731_, lean_object* v_live_1732_, lean_object* v_cmds_1733_, lean_object* v_a_1734_){
_start:
{
lean_object* v_res_1735_; 
v_res_1735_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(v_inst_1728_, v_inst_1729_, v_inst_1730_, v_env_1731_, v_live_1732_, v_cmds_1733_);
return v_res_1735_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll(lean_object* v_00_u03b1_1736_, lean_object* v_00_u03c3_1737_, lean_object* v_inst_1738_, lean_object* v_inst_1739_, lean_object* v_inst_1740_, lean_object* v_env_1741_, lean_object* v_live_1742_, lean_object* v_cmds_1743_){
_start:
{
lean_object* v___x_1745_; 
v___x_1745_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(v_inst_1738_, v_inst_1739_, v_inst_1740_, v_env_1741_, v_live_1742_, v_cmds_1743_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___boxed(lean_object* v_00_u03b1_1746_, lean_object* v_00_u03c3_1747_, lean_object* v_inst_1748_, lean_object* v_inst_1749_, lean_object* v_inst_1750_, lean_object* v_env_1751_, lean_object* v_live_1752_, lean_object* v_cmds_1753_, lean_object* v_a_1754_){
_start:
{
lean_object* v_res_1755_; 
v_res_1755_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll(v_00_u03b1_1746_, v_00_u03c3_1747_, v_inst_1748_, v_inst_1749_, v_inst_1750_, v_env_1751_, v_live_1752_, v_cmds_1753_);
return v_res_1755_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(lean_object* v_wd_1756_, lean_object* v_outbox_1757_, lean_object* v_x_1758_){
_start:
{
switch(lean_ptr_tag(v_x_1758_))
{
case 0:
{
lean_object* v_deadline_1760_; lean_object* v___x_1761_; uint8_t v___x_1762_; 
v_deadline_1760_ = lean_ctor_get(v_x_1758_, 0);
lean_inc(v_deadline_1760_);
lean_dec_ref_known(v_x_1758_, 1);
v___x_1761_ = l_Std_Async_Watchdog_armUntil(v_wd_1756_, v_deadline_1760_);
lean_dec_ref(v_wd_1756_);
v___x_1762_ = 0;
return v___x_1762_;
}
case 1:
{
lean_object* v_timeout_1763_; lean_object* v___x_1764_; uint8_t v___x_1765_; 
v_timeout_1763_ = lean_ctor_get(v_x_1758_, 0);
lean_inc(v_timeout_1763_);
lean_dec_ref_known(v_x_1758_, 1);
v___x_1764_ = l_Std_Async_Watchdog_arm(v_wd_1756_, v_timeout_1763_);
lean_dec(v_timeout_1763_);
lean_dec_ref(v_wd_1756_);
v___x_1765_ = 0;
return v___x_1765_;
}
case 2:
{
lean_object* v_timeout_1766_; lean_object* v___x_1767_; 
v_timeout_1766_ = lean_ctor_get(v_x_1758_, 0);
lean_inc(v_timeout_1766_);
lean_dec_ref_known(v_x_1758_, 1);
v___x_1767_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_1757_);
if (lean_obj_tag(v___x_1767_) == 1)
{
lean_object* v_val_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; 
v_val_1768_ = lean_ctor_get(v___x_1767_, 0);
lean_inc(v_val_1768_);
lean_dec_ref_known(v___x_1767_, 1);
v___x_1769_ = l_Std_Async_Watchdog_armAfter___redArg(v_wd_1756_, v_val_1768_, v_timeout_1766_);
v___x_1770_ = 1;
return v___x_1770_;
}
else
{
lean_object* v___x_1771_; uint8_t v___x_1772_; 
lean_dec(v___x_1767_);
v___x_1771_ = l_Std_Async_Watchdog_arm(v_wd_1756_, v_timeout_1766_);
lean_dec(v_timeout_1766_);
lean_dec_ref(v_wd_1756_);
v___x_1772_ = 0;
return v___x_1772_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg___boxed(lean_object* v_wd_1773_, lean_object* v_outbox_1774_, lean_object* v_x_1775_, lean_object* v_a_1776_){
_start:
{
uint8_t v_res_1777_; lean_object* v_r_1778_; 
v_res_1777_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(v_wd_1773_, v_outbox_1774_, v_x_1775_);
lean_dec_ref(v_outbox_1774_);
v_r_1778_ = lean_box(v_res_1777_);
return v_r_1778_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm(lean_object* v_00_u03b1_1779_, lean_object* v_wd_1780_, lean_object* v_outbox_1781_, lean_object* v_x_1782_){
_start:
{
uint8_t v___x_1784_; 
v___x_1784_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(v_wd_1780_, v_outbox_1781_, v_x_1782_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___boxed(lean_object* v_00_u03b1_1785_, lean_object* v_wd_1786_, lean_object* v_outbox_1787_, lean_object* v_x_1788_, lean_object* v_a_1789_){
_start:
{
uint8_t v_res_1790_; lean_object* v_r_1791_; 
v_res_1790_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm(v_00_u03b1_1785_, v_wd_1786_, v_outbox_1787_, v_x_1788_);
lean_dec_ref(v_outbox_1787_);
v_r_1791_ = lean_box(v_res_1790_);
return v_r_1791_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0(lean_object* v_x_1796_){
_start:
{
lean_object* v___x_1798_; 
v___x_1798_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__1));
return v___x_1798_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___boxed(lean_object* v_x_1799_, lean_object* v___y_1800_){
_start:
{
lean_object* v_res_1801_; 
v_res_1801_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0(v_x_1799_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1(lean_object* v_x_1806_){
_start:
{
lean_object* v___x_1808_; 
v___x_1808_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__1));
return v___x_1808_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___boxed(lean_object* v_x_1809_, lean_object* v___y_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1(v_x_1809_);
return v_res_1811_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__2(lean_object* v_chunk_1812_){
_start:
{
lean_object* v___x_1813_; 
v___x_1813_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1813_, 0, v_chunk_1812_);
return v___x_1813_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__3(lean_object* v_input_1814_){
_start:
{
lean_object* v___x_1815_; 
v___x_1815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1815_, 0, v_input_1814_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4(lean_object* v___y_1816_){
_start:
{
lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1818_, 0, v___y_1816_);
v___x_1819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1818_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4___boxed(lean_object* v___y_1820_, lean_object* v___y_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4(v___y_1820_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5(uint8_t v_wanted_1823_){
_start:
{
lean_object* v___x_1824_; 
v___x_1824_ = lean_alloc_ctor(7, 0, 1);
lean_ctor_set_uint8(v___x_1824_, 0, v_wanted_1823_);
return v___x_1824_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5___boxed(lean_object* v_wanted_1825_){
_start:
{
uint8_t v_wanted_boxed_1826_; lean_object* v_res_1827_; 
v_wanted_boxed_1826_ = lean_unbox(v_wanted_1825_);
v_res_1827_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5(v_wanted_boxed_1826_);
return v_res_1827_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__8(lean_object* v_result_1828_){
_start:
{
lean_object* v___x_1829_; 
v___x_1829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1829_, 0, v_result_1828_);
return v___x_1829_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7(lean_object* v_x_1830_){
_start:
{
if (lean_ptr_tag(v_x_1830_) == 0)
{
lean_object* v_a_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1840_; 
v_a_1832_ = lean_ctor_get(v_x_1830_, 0);
v_isSharedCheck_1840_ = !lean_is_exclusive(v_x_1830_);
if (v_isSharedCheck_1840_ == 0)
{
v___x_1834_ = v_x_1830_;
v_isShared_1835_ = v_isSharedCheck_1840_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_a_1832_);
lean_dec(v_x_1830_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1840_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v___x_1837_; 
if (v_isShared_1835_ == 0)
{
v___x_1837_ = v___x_1834_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v_a_1832_);
v___x_1837_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
lean_object* v___x_1838_; 
v___x_1838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1838_, 0, v___x_1837_);
return v___x_1838_;
}
}
}
else
{
lean_object* v_a_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1850_; 
v_a_1841_ = lean_ctor_get(v_x_1830_, 0);
v_isSharedCheck_1850_ = !lean_is_exclusive(v_x_1830_);
if (v_isSharedCheck_1850_ == 0)
{
v___x_1843_ = v_x_1830_;
v_isShared_1844_ = v_isSharedCheck_1850_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_a_1841_);
lean_dec(v_x_1830_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1850_;
goto v_resetjp_1842_;
}
v_resetjp_1842_:
{
lean_object* v___x_1846_; 
if (v_isShared_1844_ == 0)
{
v___x_1846_ = v___x_1843_;
goto v_reusejp_1845_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v_a_1841_);
v___x_1846_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1845_;
}
v_reusejp_1845_:
{
lean_object* v___x_1847_; lean_object* v___x_1848_; 
v___x_1847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1846_);
v___x_1848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1848_, 0, v___x_1847_);
return v___x_1848_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7___boxed(lean_object* v_x_1851_, lean_object* v___y_1852_){
_start:
{
lean_object* v_res_1853_; 
v_res_1853_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7(v_x_1851_);
return v_res_1853_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(uint8_t v___x_1860_, lean_object* v___f_1861_, lean_object* v_x_1862_){
_start:
{
if (lean_ptr_tag(v_x_1862_) == 0)
{
lean_object* v_a_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1872_; 
lean_dec_ref(v___f_1861_);
v_a_1864_ = lean_ctor_get(v_x_1862_, 0);
v_isSharedCheck_1872_ = !lean_is_exclusive(v_x_1862_);
if (v_isSharedCheck_1872_ == 0)
{
v___x_1866_ = v_x_1862_;
v_isShared_1867_ = v_isSharedCheck_1872_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_a_1864_);
lean_dec(v_x_1862_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1872_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1869_; 
if (v_isShared_1867_ == 0)
{
v___x_1869_ = v___x_1866_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_a_1864_);
v___x_1869_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
lean_object* v___x_1870_; 
v___x_1870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1869_);
return v___x_1870_;
}
}
}
else
{
lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; 
lean_dec_ref_known(v_x_1862_, 1);
v___x_1873_ = lean_unsigned_to_nat(0u);
v___x_1874_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__2));
v___x_1875_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1873_, v___x_1860_, v___x_1874_, v___f_1861_);
return v___x_1875_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___boxed(lean_object* v___x_1876_, lean_object* v___f_1877_, lean_object* v_x_1878_, lean_object* v___y_1879_){
_start:
{
uint8_t v___x_1956__boxed_1880_; lean_object* v_res_1881_; 
v___x_1956__boxed_1880_ = lean_unbox(v___x_1876_);
v_res_1881_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(v___x_1956__boxed_1880_, v___f_1877_, v_x_1878_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(lean_object* v_inst_1882_, lean_object* v_handler_1883_, lean_object* v_a_1884_, uint8_t v___x_1885_, lean_object* v___f_1886_, lean_object* v_____r_1887_){
_start:
{
lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1889_ = lean_unsigned_to_nat(0u);
v___x_1890_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_1882_, v_handler_1883_, v_a_1884_);
v___x_1891_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1889_, v___x_1885_, v___x_1890_, v___f_1886_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6___boxed(lean_object* v_inst_1892_, lean_object* v_handler_1893_, lean_object* v_a_1894_, lean_object* v___x_1895_, lean_object* v___f_1896_, lean_object* v_____r_1897_, lean_object* v___y_1898_){
_start:
{
uint8_t v___x_2001__boxed_1899_; lean_object* v_res_1900_; 
v___x_2001__boxed_1899_ = lean_unbox(v___x_1895_);
v_res_1900_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(v_inst_1892_, v_handler_1893_, v_a_1894_, v___x_2001__boxed_1899_, v___f_1896_, v_____r_1897_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10(lean_object* v___f_1901_, lean_object* v_a_1902_, lean_object* v_x_1903_){
_start:
{
if (lean_ptr_tag(v_x_1903_) == 0)
{
lean_object* v_a_1905_; lean_object* v___x_1907_; uint8_t v_isShared_1908_; uint8_t v_isSharedCheck_1913_; 
lean_dec(v_a_1902_);
lean_dec_ref(v___f_1901_);
v_a_1905_ = lean_ctor_get(v_x_1903_, 0);
v_isSharedCheck_1913_ = !lean_is_exclusive(v_x_1903_);
if (v_isSharedCheck_1913_ == 0)
{
v___x_1907_ = v_x_1903_;
v_isShared_1908_ = v_isSharedCheck_1913_;
goto v_resetjp_1906_;
}
else
{
lean_inc(v_a_1905_);
lean_dec(v_x_1903_);
v___x_1907_ = lean_box(0);
v_isShared_1908_ = v_isSharedCheck_1913_;
goto v_resetjp_1906_;
}
v_resetjp_1906_:
{
lean_object* v___x_1910_; 
if (v_isShared_1908_ == 0)
{
v___x_1910_ = v___x_1907_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v_a_1905_);
v___x_1910_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
lean_object* v___x_1911_; 
v___x_1911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1911_, 0, v___x_1910_);
return v___x_1911_;
}
}
}
else
{
lean_object* v_a_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1928_; 
v_a_1914_ = lean_ctor_get(v_x_1903_, 0);
v_isSharedCheck_1928_ = !lean_is_exclusive(v_x_1903_);
if (v_isSharedCheck_1928_ == 0)
{
v___x_1916_ = v_x_1903_;
v_isShared_1917_ = v_isSharedCheck_1928_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_a_1914_);
lean_dec(v_x_1903_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1928_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
uint8_t v___x_1918_; 
v___x_1918_ = lean_unbox(v_a_1914_);
lean_dec(v_a_1914_);
if (v___x_1918_ == 0)
{
lean_object* v___x_1919_; lean_object* v___x_1920_; 
lean_del_object(v___x_1916_);
lean_dec(v_a_1902_);
v___x_1919_ = lean_box(0);
v___x_1920_ = lean_apply_2(v___f_1901_, v___x_1919_, lean_box(0));
return v___x_1920_;
}
else
{
lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1924_; 
lean_dec_ref(v___f_1901_);
v___x_1921_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1921_, 0, v_a_1902_);
v___x_1922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1922_, 0, v___x_1921_);
if (v_isShared_1917_ == 0)
{
lean_ctor_set_tag(v___x_1916_, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1922_);
v___x_1924_ = v___x_1916_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v___x_1922_);
v___x_1924_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1925_, 0, v___x_1924_);
v___x_1926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1925_);
return v___x_1926_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___boxed(lean_object* v___f_1929_, lean_object* v_a_1930_, lean_object* v_x_1931_, lean_object* v___y_1932_){
_start:
{
lean_object* v_res_1933_; 
v_res_1933_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10(v___f_1929_, v_a_1930_, v_x_1931_);
return v_res_1933_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11(uint8_t v___x_1934_, lean_object* v_x_1935_){
_start:
{
if (lean_ptr_tag(v_x_1935_) == 0)
{
lean_object* v_a_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1945_; 
v_a_1937_ = lean_ctor_get(v_x_1935_, 0);
v_isSharedCheck_1945_ = !lean_is_exclusive(v_x_1935_);
if (v_isSharedCheck_1945_ == 0)
{
v___x_1939_ = v_x_1935_;
v_isShared_1940_ = v_isSharedCheck_1945_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_a_1937_);
lean_dec(v_x_1935_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1945_;
goto v_resetjp_1938_;
}
v_resetjp_1938_:
{
lean_object* v___x_1942_; 
if (v_isShared_1940_ == 0)
{
v___x_1942_ = v___x_1939_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v_a_1937_);
v___x_1942_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
lean_object* v___x_1943_; 
v___x_1943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1943_, 0, v___x_1942_);
return v___x_1943_;
}
}
}
else
{
lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1954_; 
v_isSharedCheck_1954_ = !lean_is_exclusive(v_x_1935_);
if (v_isSharedCheck_1954_ == 0)
{
lean_object* v_unused_1955_; 
v_unused_1955_ = lean_ctor_get(v_x_1935_, 0);
lean_dec(v_unused_1955_);
v___x_1947_ = v_x_1935_;
v_isShared_1948_ = v_isSharedCheck_1954_;
goto v_resetjp_1946_;
}
else
{
lean_dec(v_x_1935_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1954_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v___x_1949_; lean_object* v___x_1951_; 
v___x_1949_ = lean_box(v___x_1934_);
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 0, v___x_1949_);
v___x_1951_ = v___x_1947_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v___x_1949_);
v___x_1951_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
lean_object* v___x_1952_; 
v___x_1952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1952_, 0, v___x_1951_);
return v___x_1952_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11___boxed(lean_object* v___x_1956_, lean_object* v_x_1957_, lean_object* v___y_1958_){
_start:
{
uint8_t v___x_2083__boxed_1959_; lean_object* v_res_1960_; 
v___x_2083__boxed_1959_ = lean_unbox(v___x_1956_);
v_res_1960_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11(v___x_2083__boxed_1959_, v_x_1957_);
return v_res_1960_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12(uint8_t v_responseBody_1961_, lean_object* v_x_1962_){
_start:
{
if (lean_ptr_tag(v_x_1962_) == 0)
{
lean_object* v___x_1965_; uint8_t v_isShared_1966_; uint8_t v_isSharedCheck_1972_; 
v_isSharedCheck_1972_ = !lean_is_exclusive(v_x_1962_);
if (v_isSharedCheck_1972_ == 0)
{
lean_object* v_unused_1973_; 
v_unused_1973_ = lean_ctor_get(v_x_1962_, 0);
lean_dec(v_unused_1973_);
v___x_1965_ = v_x_1962_;
v_isShared_1966_ = v_isSharedCheck_1972_;
goto v_resetjp_1964_;
}
else
{
lean_dec(v_x_1962_);
v___x_1965_ = lean_box(0);
v_isShared_1966_ = v_isSharedCheck_1972_;
goto v_resetjp_1964_;
}
v_resetjp_1964_:
{
lean_object* v___x_1967_; lean_object* v___x_1969_; 
v___x_1967_ = lean_box(v_responseBody_1961_);
if (v_isShared_1966_ == 0)
{
lean_ctor_set_tag(v___x_1965_, 1);
lean_ctor_set(v___x_1965_, 0, v___x_1967_);
v___x_1969_ = v___x_1965_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v___x_1967_);
v___x_1969_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
lean_object* v___x_1970_; 
v___x_1970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
return v___x_1970_;
}
}
}
else
{
lean_object* v___x_1974_; 
v___x_1974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1974_, 0, v_x_1962_);
return v___x_1974_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12___boxed(lean_object* v_responseBody_1975_, lean_object* v_x_1976_, lean_object* v___y_1977_){
_start:
{
uint8_t v_responseBody_boxed_1978_; lean_object* v_res_1979_; 
v_responseBody_boxed_1978_ = lean_unbox(v_responseBody_1975_);
v_res_1979_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12(v_responseBody_boxed_1978_, v_x_1976_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13(lean_object* v___f_1990_, lean_object* v_inst_1991_, lean_object* v_handler_1992_, uint8_t v_responseBody_1993_, lean_object* v_live_1994_, lean_object* v_inst_1995_, lean_object* v_x_1996_){
_start:
{
if (lean_ptr_tag(v_x_1996_) == 0)
{
lean_object* v_a_1998_; uint8_t v___x_1999_; 
v_a_1998_ = lean_ctor_get(v_x_1996_, 0);
lean_inc(v_a_1998_);
lean_dec_ref_known(v_x_1996_, 1);
v___x_1999_ = l_IO_Error_isCanceled(v_a_1998_);
if (v___x_1999_ == 0)
{
lean_object* v___x_2000_; lean_object* v___f_2001_; lean_object* v___x_2002_; lean_object* v___f_2003_; 
v___x_2000_ = lean_box(v___x_1999_);
v___f_2001_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___boxed), 4, 2);
lean_closure_set(v___f_2001_, 0, v___x_2000_);
lean_closure_set(v___f_2001_, 1, v___f_1990_);
v___x_2002_ = lean_box(v___x_1999_);
lean_inc_ref(v___f_2001_);
lean_inc(v_a_1998_);
lean_inc(v_handler_1992_);
lean_inc_ref(v_inst_1991_);
v___f_2003_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6___boxed), 7, 5);
lean_closure_set(v___f_2003_, 0, v_inst_1991_);
lean_closure_set(v___f_2003_, 1, v_handler_1992_);
lean_closure_set(v___f_2003_, 2, v_a_1998_);
lean_closure_set(v___f_2003_, 3, v___x_2002_);
lean_closure_set(v___f_2003_, 4, v___f_2001_);
if (v_responseBody_1993_ == 0)
{
lean_object* v___x_2004_; lean_object* v___x_2005_; 
lean_dec_ref(v___f_2003_);
lean_dec_ref(v_inst_1995_);
lean_dec_ref(v_live_1994_);
v___x_2004_ = lean_box(0);
v___x_2005_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(v_inst_1991_, v_handler_1992_, v_a_1998_, v___x_1999_, v___f_2001_, v___x_2004_);
return v___x_2005_;
}
else
{
lean_object* v_responseBody_2006_; 
v_responseBody_2006_ = lean_ctor_get(v_live_1994_, 2);
lean_inc(v_responseBody_2006_);
lean_dec_ref(v_live_1994_);
if (lean_obj_tag(v_responseBody_2006_) == 1)
{
lean_object* v_val_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2049_; 
lean_dec_ref(v___f_2001_);
lean_dec(v_handler_1992_);
lean_dec_ref(v_inst_1991_);
v_val_2007_ = lean_ctor_get(v_responseBody_2006_, 0);
v_isSharedCheck_2049_ = !lean_is_exclusive(v_responseBody_2006_);
if (v_isSharedCheck_2049_ == 0)
{
v___x_2009_ = v_responseBody_2006_;
v_isShared_2010_ = v_isSharedCheck_2049_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_val_2007_);
lean_dec(v_responseBody_2006_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2049_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v_tryRecv_2011_; lean_object* v___f_2012_; lean_object* v___x_2013_; lean_object* v___f_2014_; lean_object* v___x_2015_; lean_object* v___f_2016_; lean_object* v___x_2017_; lean_object* v_val_2019_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___y_2026_; 
v_tryRecv_2011_ = lean_ctor_get(v_inst_1995_, 4);
lean_inc_ref(v_tryRecv_2011_);
lean_dec_ref(v_inst_1995_);
v___f_2012_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___boxed), 4, 2);
lean_closure_set(v___f_2012_, 0, v___f_2003_);
lean_closure_set(v___f_2012_, 1, v_a_1998_);
v___x_2013_ = lean_box(v___x_1999_);
v___f_2014_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11___boxed), 3, 1);
lean_closure_set(v___f_2014_, 0, v___x_2013_);
v___x_2015_ = lean_box(v_responseBody_1993_);
v___f_2016_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12___boxed), 3, 1);
lean_closure_set(v___f_2016_, 0, v___x_2015_);
v___x_2017_ = lean_unsigned_to_nat(0u);
v___x_2023_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1));
v___x_2024_ = lean_apply_2(v_tryRecv_2011_, v_val_2007_, lean_box(0));
if (lean_ptr_tag(v___x_2024_) == 0)
{
lean_object* v_a_2030_; 
v_a_2030_ = lean_ctor_get(v___x_2024_, 0);
lean_inc(v_a_2030_);
lean_dec_ref_known(v___x_2024_, 1);
if (lean_obj_tag(v_a_2030_) == 0)
{
lean_object* v_a_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2038_; 
v_a_2031_ = lean_ctor_get(v_a_2030_, 0);
v_isSharedCheck_2038_ = !lean_is_exclusive(v_a_2030_);
if (v_isSharedCheck_2038_ == 0)
{
v___x_2033_ = v_a_2030_;
v_isShared_2034_ = v_isSharedCheck_2038_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_a_2031_);
lean_dec(v_a_2030_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2038_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___x_2036_; 
if (v_isShared_2034_ == 0)
{
v___x_2036_ = v___x_2033_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_a_2031_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
v___y_2026_ = v___x_2036_;
goto v___jp_2025_;
}
}
}
else
{
lean_object* v___x_2039_; 
lean_dec_ref_known(v_a_2030_, 1);
v___x_2039_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__0));
v___y_2026_ = v___x_2039_;
goto v___jp_2025_;
}
}
else
{
lean_object* v_a_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2048_; 
lean_del_object(v___x_2009_);
v_a_2040_ = lean_ctor_get(v___x_2024_, 0);
v_isSharedCheck_2048_ = !lean_is_exclusive(v___x_2024_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2042_ = v___x_2024_;
v_isShared_2043_ = v_isSharedCheck_2048_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_a_2040_);
lean_dec(v___x_2024_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2048_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
lean_object* v___x_2044_; lean_object* v___x_2046_; 
v___x_2044_ = lean_task_map(v___x_2023_, v_a_2040_, v___x_2017_, v___x_1999_);
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 0, v___x_2044_);
v___x_2046_ = v___x_2042_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v___x_2044_);
v___x_2046_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
v_val_2019_ = v___x_2046_;
goto v___jp_2018_;
}
}
}
v___jp_2018_:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2020_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2017_, v___x_1999_, v_val_2019_, v___f_2014_);
v___x_2021_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2017_, v___x_1999_, v___x_2020_, v___f_2016_);
v___x_2022_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2017_, v___x_1999_, v___x_2021_, v___f_2012_);
return v___x_2022_;
}
v___jp_2025_:
{
lean_object* v___x_2028_; 
if (v_isShared_2010_ == 0)
{
lean_ctor_set_tag(v___x_2009_, 0);
lean_ctor_set(v___x_2009_, 0, v___y_2026_);
v___x_2028_ = v___x_2009_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v___y_2026_);
v___x_2028_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
v_val_2019_ = v___x_2028_;
goto v___jp_2018_;
}
}
}
}
else
{
lean_object* v___x_2050_; lean_object* v___x_2051_; 
lean_dec(v_responseBody_2006_);
lean_dec_ref(v___f_2003_);
lean_dec_ref(v_inst_1995_);
v___x_2050_ = lean_box(0);
v___x_2051_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(v_inst_1991_, v_handler_1992_, v_a_1998_, v___x_1999_, v___f_2001_, v___x_2050_);
return v___x_2051_;
}
}
}
else
{
lean_object* v___x_2052_; 
lean_dec(v_a_1998_);
lean_dec_ref(v_inst_1995_);
lean_dec_ref(v_live_1994_);
lean_dec(v_handler_1992_);
lean_dec_ref(v_inst_1991_);
lean_dec_ref(v___f_1990_);
v___x_2052_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__4));
return v___x_2052_;
}
}
else
{
lean_object* v___x_2053_; 
lean_dec_ref(v_inst_1995_);
lean_dec_ref(v_live_1994_);
lean_dec(v_handler_1992_);
lean_dec_ref(v_inst_1991_);
lean_dec_ref(v___f_1990_);
v___x_2053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2053_, 0, v_x_1996_);
return v___x_2053_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___boxed(lean_object* v___f_2054_, lean_object* v_inst_2055_, lean_object* v_handler_2056_, lean_object* v_responseBody_2057_, lean_object* v_live_2058_, lean_object* v_inst_2059_, lean_object* v_x_2060_, lean_object* v___y_2061_){
_start:
{
uint8_t v_responseBody_boxed_2062_; lean_object* v_res_2063_; 
v_responseBody_boxed_2062_ = lean_unbox(v_responseBody_2057_);
v_res_2063_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13(v___f_2054_, v_inst_2055_, v_handler_2056_, v_responseBody_boxed_2062_, v_live_2058_, v_inst_2059_, v_x_2060_);
return v_res_2063_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14(lean_object* v_x_2064_){
_start:
{
lean_object* v_r_2067_; 
if (lean_ptr_tag(v_x_2064_) == 0)
{
lean_object* v_a_2070_; lean_object* v___x_2072_; uint8_t v_isShared_2073_; uint8_t v_isSharedCheck_2078_; 
v_a_2070_ = lean_ctor_get(v_x_2064_, 0);
v_isSharedCheck_2078_ = !lean_is_exclusive(v_x_2064_);
if (v_isSharedCheck_2078_ == 0)
{
v___x_2072_ = v_x_2064_;
v_isShared_2073_ = v_isSharedCheck_2078_;
goto v_resetjp_2071_;
}
else
{
lean_inc(v_a_2070_);
lean_dec(v_x_2064_);
v___x_2072_ = lean_box(0);
v_isShared_2073_ = v_isSharedCheck_2078_;
goto v_resetjp_2071_;
}
v_resetjp_2071_:
{
lean_object* v___x_2075_; 
if (v_isShared_2073_ == 0)
{
v___x_2075_ = v___x_2072_;
goto v_reusejp_2074_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v_a_2070_);
v___x_2075_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2074_;
}
v_reusejp_2074_:
{
lean_object* v___x_2076_; 
v___x_2076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2076_, 0, v___x_2075_);
return v___x_2076_;
}
}
}
else
{
lean_object* v_a_2079_; lean_object* v_a_2080_; 
v_a_2079_ = lean_ctor_get(v_x_2064_, 0);
lean_inc(v_a_2079_);
lean_dec_ref_known(v_x_2064_, 1);
v_a_2080_ = lean_ctor_get(v_a_2079_, 0);
lean_inc(v_a_2080_);
lean_dec(v_a_2079_);
v_r_2067_ = v_a_2080_;
goto v___jp_2066_;
}
v___jp_2066_:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; 
v___x_2068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2068_, 0, v_r_2067_);
v___x_2069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2068_);
return v___x_2069_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14___boxed(lean_object* v_x_2081_, lean_object* v___y_2082_){
_start:
{
lean_object* v_res_2083_; 
v_res_2083_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14(v_x_2081_);
return v_res_2083_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(lean_object* v___f_2084_, lean_object* v___f_2085_, lean_object* v___f_2086_, uint8_t v_response_2087_, lean_object* v_live_2088_, lean_object* v___x_2089_, lean_object* v___f_2090_, lean_object* v___f_2091_, uint8_t v_requestBody_2092_, lean_object* v___f_2093_, lean_object* v___f_2094_, lean_object* v___f_2095_, uint8_t v_responseBody_2096_, lean_object* v_inst_2097_, lean_object* v___f_2098_, lean_object* v___f_2099_, lean_object* v___f_2100_, lean_object* v_____r_2101_, lean_object* v_selectables_2102_){
_start:
{
lean_object* v_selectables_2105_; lean_object* v_selectables_2113_; lean_object* v_selectables_2120_; 
if (v_responseBody_2096_ == 0)
{
lean_dec_ref(v___f_2100_);
lean_dec_ref(v___f_2099_);
lean_dec_ref(v___f_2098_);
lean_dec_ref(v_inst_2097_);
v_selectables_2120_ = v_selectables_2102_;
goto v___jp_2119_;
}
else
{
lean_object* v_responseBody_2127_; 
v_responseBody_2127_ = lean_ctor_get(v_live_2088_, 2);
if (lean_obj_tag(v_responseBody_2127_) == 1)
{
lean_object* v_val_2128_; lean_object* v_recvSelector_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v_selectables_2134_; 
v_val_2128_ = lean_ctor_get(v_responseBody_2127_, 0);
v_recvSelector_2129_ = lean_ctor_get(v_inst_2097_, 3);
lean_inc_ref(v_recvSelector_2129_);
lean_dec_ref(v_inst_2097_);
lean_inc(v_val_2128_);
v___x_2130_ = lean_apply_1(v_recvSelector_2129_, v_val_2128_);
v___x_2131_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2131_, 0, lean_box(0));
lean_closure_set(v___x_2131_, 1, lean_box(0));
lean_closure_set(v___x_2131_, 2, lean_box(0));
lean_closure_set(v___x_2131_, 3, v___f_2098_);
lean_closure_set(v___x_2131_, 4, v___f_2099_);
v___x_2132_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2132_, 0, lean_box(0));
lean_closure_set(v___x_2132_, 1, lean_box(0));
lean_closure_set(v___x_2132_, 2, lean_box(0));
lean_closure_set(v___x_2132_, 3, v___f_2100_);
lean_closure_set(v___x_2132_, 4, v___x_2131_);
v___x_2133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2130_);
lean_ctor_set(v___x_2133_, 1, v___x_2132_);
v_selectables_2134_ = lean_array_push(v_selectables_2102_, v___x_2133_);
v_selectables_2120_ = v_selectables_2134_;
goto v___jp_2119_;
}
else
{
lean_dec_ref(v___f_2100_);
lean_dec_ref(v___f_2099_);
lean_dec_ref(v___f_2098_);
lean_dec_ref(v_inst_2097_);
v_selectables_2120_ = v_selectables_2102_;
goto v___jp_2119_;
}
}
v___jp_2104_:
{
lean_object* v___x_2106_; uint8_t v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; 
v___x_2106_ = lean_unsigned_to_nat(0u);
v___x_2107_ = 0;
v___x_2108_ = l_Std_Async_Selectable_one___redArg(v_selectables_2105_);
v___x_2109_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2106_, v___x_2107_, v___x_2108_, v___f_2084_);
v___x_2110_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2106_, v___x_2107_, v___x_2109_, v___f_2085_);
v___x_2111_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2106_, v___x_2107_, v___x_2110_, v___f_2086_);
return v___x_2111_;
}
v___jp_2112_:
{
if (v_response_2087_ == 0)
{
lean_dec_ref(v___f_2091_);
lean_dec_ref(v___f_2090_);
lean_dec_ref(v___x_2089_);
lean_dec_ref(v_live_2088_);
v_selectables_2105_ = v_selectables_2113_;
goto v___jp_2104_;
}
else
{
lean_object* v_response_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v_selectables_2118_; 
v_response_2114_ = lean_ctor_get(v_live_2088_, 1);
lean_inc_ref(v_response_2114_);
lean_dec_ref(v_live_2088_);
v___x_2115_ = l_Std_Channel_recvSelector___redArg(v___x_2089_, v_response_2114_);
v___x_2116_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2116_, 0, lean_box(0));
lean_closure_set(v___x_2116_, 1, lean_box(0));
lean_closure_set(v___x_2116_, 2, lean_box(0));
lean_closure_set(v___x_2116_, 3, v___f_2090_);
lean_closure_set(v___x_2116_, 4, v___f_2091_);
v___x_2117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2117_, 0, v___x_2115_);
lean_ctor_set(v___x_2117_, 1, v___x_2116_);
v_selectables_2118_ = lean_array_push(v_selectables_2113_, v___x_2117_);
v_selectables_2105_ = v_selectables_2118_;
goto v___jp_2104_;
}
}
v___jp_2119_:
{
if (v_requestBody_2092_ == 0)
{
lean_dec_ref(v___f_2095_);
lean_dec_ref(v___f_2094_);
lean_dec_ref(v___f_2093_);
v_selectables_2113_ = v_selectables_2120_;
goto v___jp_2112_;
}
else
{
lean_object* v_requestStream_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v_selectables_2126_; 
v_requestStream_2121_ = lean_ctor_get(v_live_2088_, 0);
lean_inc_ref(v_requestStream_2121_);
v___x_2122_ = l_Std_Http_Body_Stream_interestSelector(v_requestStream_2121_);
v___x_2123_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2123_, 0, lean_box(0));
lean_closure_set(v___x_2123_, 1, lean_box(0));
lean_closure_set(v___x_2123_, 2, lean_box(0));
lean_closure_set(v___x_2123_, 3, v___f_2093_);
lean_closure_set(v___x_2123_, 4, v___f_2094_);
v___x_2124_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2124_, 0, lean_box(0));
lean_closure_set(v___x_2124_, 1, lean_box(0));
lean_closure_set(v___x_2124_, 2, lean_box(0));
lean_closure_set(v___x_2124_, 3, v___f_2095_);
lean_closure_set(v___x_2124_, 4, v___x_2123_);
v___x_2125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2122_);
lean_ctor_set(v___x_2125_, 1, v___x_2124_);
v_selectables_2126_ = lean_array_push(v_selectables_2120_, v___x_2125_);
v_selectables_2113_ = v_selectables_2126_;
goto v___jp_2112_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15___boxed(lean_object** _args){
lean_object* v___f_2135_ = _args[0];
lean_object* v___f_2136_ = _args[1];
lean_object* v___f_2137_ = _args[2];
lean_object* v_response_2138_ = _args[3];
lean_object* v_live_2139_ = _args[4];
lean_object* v___x_2140_ = _args[5];
lean_object* v___f_2141_ = _args[6];
lean_object* v___f_2142_ = _args[7];
lean_object* v_requestBody_2143_ = _args[8];
lean_object* v___f_2144_ = _args[9];
lean_object* v___f_2145_ = _args[10];
lean_object* v___f_2146_ = _args[11];
lean_object* v_responseBody_2147_ = _args[12];
lean_object* v_inst_2148_ = _args[13];
lean_object* v___f_2149_ = _args[14];
lean_object* v___f_2150_ = _args[15];
lean_object* v___f_2151_ = _args[16];
lean_object* v_____r_2152_ = _args[17];
lean_object* v_selectables_2153_ = _args[18];
lean_object* v___y_2154_ = _args[19];
_start:
{
uint8_t v_response_boxed_2155_; uint8_t v_requestBody_boxed_2156_; uint8_t v_responseBody_boxed_2157_; lean_object* v_res_2158_; 
v_response_boxed_2155_ = lean_unbox(v_response_2138_);
v_requestBody_boxed_2156_ = lean_unbox(v_requestBody_2143_);
v_responseBody_boxed_2157_ = lean_unbox(v_responseBody_2147_);
v_res_2158_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(v___f_2135_, v___f_2136_, v___f_2137_, v_response_boxed_2155_, v_live_2139_, v___x_2140_, v___f_2141_, v___f_2142_, v_requestBody_boxed_2156_, v___f_2144_, v___f_2145_, v___f_2146_, v_responseBody_boxed_2157_, v_inst_2148_, v___f_2149_, v___f_2150_, v___f_2151_, v_____r_2152_, v_selectables_2153_);
return v_res_2158_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16(lean_object* v___f_2159_, lean_object* v_selectables_2160_, lean_object* v___f_2161_, lean_object* v_x_2162_){
_start:
{
if (lean_ptr_tag(v_x_2162_) == 0)
{
lean_object* v_a_2164_; lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2172_; 
lean_dec_ref(v___f_2161_);
lean_dec_ref(v_selectables_2160_);
lean_dec_ref(v___f_2159_);
v_a_2164_ = lean_ctor_get(v_x_2162_, 0);
v_isSharedCheck_2172_ = !lean_is_exclusive(v_x_2162_);
if (v_isSharedCheck_2172_ == 0)
{
v___x_2166_ = v_x_2162_;
v_isShared_2167_ = v_isSharedCheck_2172_;
goto v_resetjp_2165_;
}
else
{
lean_inc(v_a_2164_);
lean_dec(v_x_2162_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2172_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v___x_2169_; 
if (v_isShared_2167_ == 0)
{
v___x_2169_ = v___x_2166_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2171_; 
v_reuseFailAlloc_2171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2171_, 0, v_a_2164_);
v___x_2169_ = v_reuseFailAlloc_2171_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
lean_object* v___x_2170_; 
v___x_2170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2170_, 0, v___x_2169_);
return v___x_2170_;
}
}
}
else
{
lean_object* v_a_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; 
v_a_2173_ = lean_ctor_get(v_x_2162_, 0);
lean_inc(v_a_2173_);
lean_dec_ref_known(v_x_2162_, 1);
v___x_2174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2174_, 0, v_a_2173_);
lean_ctor_set(v___x_2174_, 1, v___f_2159_);
v___x_2175_ = lean_array_push(v_selectables_2160_, v___x_2174_);
v___x_2176_ = lean_box(0);
v___x_2177_ = lean_apply_3(v___f_2161_, v___x_2176_, v___x_2175_, lean_box(0));
return v___x_2177_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16___boxed(lean_object* v___f_2178_, lean_object* v_selectables_2179_, lean_object* v___f_2180_, lean_object* v_x_2181_, lean_object* v___y_2182_){
_start:
{
lean_object* v_res_2183_; 
v_res_2183_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16(v___f_2178_, v_selectables_2179_, v___f_2180_, v_x_2181_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__19(lean_object* v_data_2184_){
_start:
{
lean_object* v___x_2185_; 
v___x_2185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2185_, 0, v_data_2184_);
return v___x_2185_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9(void){
_start:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; 
v___x_2195_ = l_instInhabitedError;
v___x_2196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2195_);
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(lean_object* v_inst_2204_, lean_object* v_inst_2205_, lean_object* v_inst_2206_, lean_object* v_env_2207_, lean_object* v_live_2208_, lean_object* v_sources_2209_, uint8_t v_watchWrites_2210_){
_start:
{
lean_object* v_connectionContext_2212_; lean_object* v_handler_2213_; lean_object* v_socket_2214_; lean_object* v_outbox_2215_; lean_object* v_token_2216_; lean_object* v_recv_2217_; uint8_t v_response_2218_; uint8_t v_responseBody_2219_; uint8_t v_requestBody_2220_; lean_object* v___f_2221_; lean_object* v___f_2222_; lean_object* v___f_2223_; lean_object* v___f_2224_; lean_object* v___f_2225_; lean_object* v___f_2226_; lean_object* v___f_2227_; lean_object* v___f_2228_; lean_object* v___x_2229_; lean_object* v___f_2230_; lean_object* v___f_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___f_2237_; lean_object* v_selectables_2239_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v_selectables_2252_; 
v_connectionContext_2212_ = lean_ctor_get(v_env_2207_, 6);
lean_inc_ref(v_connectionContext_2212_);
v_handler_2213_ = lean_ctor_get(v_env_2207_, 0);
lean_inc(v_handler_2213_);
v_socket_2214_ = lean_ctor_get(v_env_2207_, 3);
lean_inc(v_socket_2214_);
v_outbox_2215_ = lean_ctor_get(v_env_2207_, 4);
lean_inc_ref(v_outbox_2215_);
lean_dec_ref(v_env_2207_);
v_token_2216_ = lean_ctor_get(v_connectionContext_2212_, 1);
lean_inc_ref(v_token_2216_);
lean_dec_ref(v_connectionContext_2212_);
v_recv_2217_ = lean_ctor_get(v_sources_2209_, 0);
v_response_2218_ = lean_ctor_get_uint8(v_sources_2209_, sizeof(void*)*2);
v_responseBody_2219_ = lean_ctor_get_uint8(v_sources_2209_, sizeof(void*)*2 + 1);
v_requestBody_2220_ = lean_ctor_get_uint8(v_sources_2209_, sizeof(void*)*2 + 2);
v___f_2221_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__0));
v___f_2222_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__1));
v___f_2223_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__2));
v___f_2224_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__3));
v___f_2225_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__4));
v___f_2226_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__5));
v___f_2227_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__6));
v___f_2228_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__7));
v___x_2229_ = lean_box(v_responseBody_2219_);
lean_inc_ref_n(v_inst_2206_, 2);
lean_inc_ref_n(v_live_2208_, 2);
v___f_2230_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___boxed), 8, 6);
lean_closure_set(v___f_2230_, 0, v___f_2228_);
lean_closure_set(v___f_2230_, 1, v_inst_2205_);
lean_closure_set(v___f_2230_, 2, v_handler_2213_);
lean_closure_set(v___f_2230_, 3, v___x_2229_);
lean_closure_set(v___f_2230_, 4, v_live_2208_);
lean_closure_set(v___f_2230_, 5, v_inst_2206_);
v___f_2231_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__8));
v___x_2232_ = l_Std_CancellationToken_selector(v_token_2216_);
v___x_2233_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9);
v___x_2234_ = lean_box(v_response_2218_);
v___x_2235_ = lean_box(v_requestBody_2220_);
v___x_2236_ = lean_box(v_responseBody_2219_);
lean_inc_ref(v___f_2230_);
v___f_2237_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15___boxed), 20, 17);
lean_closure_set(v___f_2237_, 0, v___f_2228_);
lean_closure_set(v___f_2237_, 1, v___f_2230_);
lean_closure_set(v___f_2237_, 2, v___f_2231_);
lean_closure_set(v___f_2237_, 3, v___x_2234_);
lean_closure_set(v___f_2237_, 4, v_live_2208_);
lean_closure_set(v___f_2237_, 5, v___x_2233_);
lean_closure_set(v___f_2237_, 6, v___f_2225_);
lean_closure_set(v___f_2237_, 7, v___f_2227_);
lean_closure_set(v___f_2237_, 8, v___x_2235_);
lean_closure_set(v___f_2237_, 9, v___f_2224_);
lean_closure_set(v___f_2237_, 10, v___f_2226_);
lean_closure_set(v___f_2237_, 11, v___f_2225_);
lean_closure_set(v___f_2237_, 12, v___x_2236_);
lean_closure_set(v___f_2237_, 13, v_inst_2206_);
lean_closure_set(v___f_2237_, 14, v___f_2224_);
lean_closure_set(v___f_2237_, 15, v___f_2223_);
lean_closure_set(v___f_2237_, 16, v___f_2225_);
v___x_2249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2249_, 0, v___x_2232_);
lean_ctor_set(v___x_2249_, 1, v___f_2221_);
v___x_2250_ = lean_unsigned_to_nat(1u);
v___x_2251_ = lean_mk_empty_array_with_capacity(v___x_2250_);
v_selectables_2252_ = lean_array_push(v___x_2251_, v___x_2249_);
if (lean_obj_tag(v_recv_2217_) == 1)
{
lean_object* v_val_2253_; lean_object* v_recvSelector_2254_; uint64_t v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v_selectables_2260_; 
v_val_2253_ = lean_ctor_get(v_recv_2217_, 0);
v_recvSelector_2254_ = lean_ctor_get(v_inst_2204_, 2);
lean_inc_ref(v_recvSelector_2254_);
lean_dec_ref(v_inst_2204_);
v___x_2255_ = lean_uint64_of_nat(v_val_2253_);
v___x_2256_ = lean_box_uint64(v___x_2255_);
v___x_2257_ = lean_apply_2(v_recvSelector_2254_, v_socket_2214_, v___x_2256_);
v___x_2258_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__12));
v___x_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2257_);
lean_ctor_set(v___x_2259_, 1, v___x_2258_);
v_selectables_2260_ = lean_array_push(v_selectables_2252_, v___x_2259_);
v_selectables_2239_ = v_selectables_2260_;
goto v___jp_2238_;
}
else
{
lean_dec(v_socket_2214_);
lean_dec_ref(v_inst_2204_);
v_selectables_2239_ = v_selectables_2252_;
goto v___jp_2238_;
}
v___jp_2238_:
{
if (v_watchWrites_2210_ == 0)
{
lean_object* v___x_2240_; lean_object* v___x_2241_; 
lean_dec_ref(v___f_2237_);
lean_dec_ref(v_outbox_2215_);
v___x_2240_ = lean_box(0);
v___x_2241_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(v___f_2228_, v___f_2230_, v___f_2231_, v_response_2218_, v_live_2208_, v___x_2233_, v___f_2225_, v___f_2227_, v_requestBody_2220_, v___f_2224_, v___f_2226_, v___f_2225_, v_responseBody_2219_, v_inst_2206_, v___f_2224_, v___f_2223_, v___f_2225_, v___x_2240_, v_selectables_2239_);
return v___x_2241_;
}
else
{
lean_object* v___f_2242_; lean_object* v___x_2243_; uint8_t v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; 
lean_dec_ref(v___f_2230_);
lean_dec_ref(v_live_2208_);
lean_dec_ref(v_inst_2206_);
v___f_2242_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16___boxed), 5, 3);
lean_closure_set(v___f_2242_, 0, v___f_2222_);
lean_closure_set(v___f_2242_, 1, v_selectables_2239_);
lean_closure_set(v___f_2242_, 2, v___f_2237_);
v___x_2243_ = lean_unsigned_to_nat(0u);
v___x_2244_ = 0;
v___x_2245_ = l_Std_Http_Internal_Outbox_lateSelector___redArg(v_outbox_2215_);
lean_dec_ref(v_outbox_2215_);
v___x_2246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2246_, 0, v___x_2245_);
v___x_2247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2246_);
v___x_2248_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2243_, v___x_2244_, v___x_2247_, v___f_2242_);
return v___x_2248_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___boxed(lean_object* v_inst_2261_, lean_object* v_inst_2262_, lean_object* v_inst_2263_, lean_object* v_env_2264_, lean_object* v_live_2265_, lean_object* v_sources_2266_, lean_object* v_watchWrites_2267_, lean_object* v_a_2268_){
_start:
{
uint8_t v_watchWrites_boxed_2269_; lean_object* v_res_2270_; 
v_watchWrites_boxed_2269_ = lean_unbox(v_watchWrites_2267_);
v_res_2270_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(v_inst_2261_, v_inst_2262_, v_inst_2263_, v_env_2264_, v_live_2265_, v_sources_2266_, v_watchWrites_boxed_2269_);
lean_dec_ref(v_sources_2266_);
return v_res_2270_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll(lean_object* v_00_u03b1_2271_, lean_object* v_00_u03c3_2272_, lean_object* v_00_u03b2_2273_, lean_object* v_inst_2274_, lean_object* v_inst_2275_, lean_object* v_inst_2276_, lean_object* v_env_2277_, lean_object* v_live_2278_, lean_object* v_sources_2279_, uint8_t v_watchWrites_2280_){
_start:
{
lean_object* v___x_2282_; 
v___x_2282_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(v_inst_2274_, v_inst_2275_, v_inst_2276_, v_env_2277_, v_live_2278_, v_sources_2279_, v_watchWrites_2280_);
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___boxed(lean_object* v_00_u03b1_2283_, lean_object* v_00_u03c3_2284_, lean_object* v_00_u03b2_2285_, lean_object* v_inst_2286_, lean_object* v_inst_2287_, lean_object* v_inst_2288_, lean_object* v_env_2289_, lean_object* v_live_2290_, lean_object* v_sources_2291_, lean_object* v_watchWrites_2292_, lean_object* v_a_2293_){
_start:
{
uint8_t v_watchWrites_boxed_2294_; lean_object* v_res_2295_; 
v_watchWrites_boxed_2294_ = lean_unbox(v_watchWrites_2292_);
v_res_2295_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll(v_00_u03b1_2283_, v_00_u03c3_2284_, v_00_u03b2_2285_, v_inst_2286_, v_inst_2287_, v_inst_2288_, v_env_2289_, v_live_2290_, v_sources_2291_, v_watchWrites_boxed_2294_);
lean_dec_ref(v_sources_2291_);
return v_res_2295_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0(lean_object* v_x_2296_){
_start:
{
lean_object* v_r_2299_; 
if (lean_ptr_tag(v_x_2296_) == 0)
{
lean_object* v_a_2302_; lean_object* v___x_2304_; uint8_t v_isShared_2305_; uint8_t v_isSharedCheck_2310_; 
v_a_2302_ = lean_ctor_get(v_x_2296_, 0);
v_isSharedCheck_2310_ = !lean_is_exclusive(v_x_2296_);
if (v_isSharedCheck_2310_ == 0)
{
v___x_2304_ = v_x_2296_;
v_isShared_2305_ = v_isSharedCheck_2310_;
goto v_resetjp_2303_;
}
else
{
lean_inc(v_a_2302_);
lean_dec(v_x_2296_);
v___x_2304_ = lean_box(0);
v_isShared_2305_ = v_isSharedCheck_2310_;
goto v_resetjp_2303_;
}
v_resetjp_2303_:
{
lean_object* v___x_2307_; 
if (v_isShared_2305_ == 0)
{
v___x_2307_ = v___x_2304_;
goto v_reusejp_2306_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_a_2302_);
v___x_2307_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2306_;
}
v_reusejp_2306_:
{
lean_object* v___x_2308_; 
v___x_2308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2307_);
return v___x_2308_;
}
}
}
else
{
lean_object* v_a_2311_; lean_object* v_a_2312_; 
v_a_2311_ = lean_ctor_get(v_x_2296_, 0);
lean_inc(v_a_2311_);
lean_dec_ref_known(v_x_2296_, 1);
v_a_2312_ = lean_ctor_get(v_a_2311_, 0);
lean_inc(v_a_2312_);
lean_dec(v_a_2311_);
v_r_2299_ = v_a_2312_;
goto v___jp_2298_;
}
v___jp_2298_:
{
lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2300_, 0, v_r_2299_);
v___x_2301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2301_, 0, v___x_2300_);
return v___x_2301_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0___boxed(lean_object* v_x_2313_, lean_object* v___y_2314_){
_start:
{
lean_object* v_res_2315_; 
v_res_2315_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0(v_x_2313_);
return v_res_2315_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1(lean_object* v_line_2316_, lean_object* v_a_2317_, lean_object* v_live_2318_, lean_object* v_x_2319_){
_start:
{
if (lean_ptr_tag(v_x_2319_) == 0)
{
lean_object* v_a_2321_; lean_object* v___x_2323_; uint8_t v_isShared_2324_; uint8_t v_isSharedCheck_2333_; 
v_a_2321_ = lean_ctor_get(v_x_2319_, 0);
v_isSharedCheck_2333_ = !lean_is_exclusive(v_x_2319_);
if (v_isSharedCheck_2333_ == 0)
{
v___x_2323_ = v_x_2319_;
v_isShared_2324_ = v_isSharedCheck_2333_;
goto v_resetjp_2322_;
}
else
{
lean_inc(v_a_2321_);
lean_dec(v_x_2319_);
v___x_2323_ = lean_box(0);
v_isShared_2324_ = v_isSharedCheck_2333_;
goto v_resetjp_2322_;
}
v_resetjp_2322_:
{
lean_object* v___x_2326_; 
if (v_isShared_2324_ == 0)
{
v___x_2326_ = v___x_2323_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2332_; 
v_reuseFailAlloc_2332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2332_, 0, v_a_2321_);
v___x_2326_ = v_reuseFailAlloc_2332_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; 
v___x_2327_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2327_, 0, v_line_2316_);
lean_ctor_set(v___x_2327_, 1, v_a_2317_);
lean_ctor_set(v___x_2327_, 2, v___x_2326_);
v___x_2328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2328_, 0, v___x_2327_);
lean_ctor_set(v___x_2328_, 1, v_live_2318_);
v___x_2329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2329_, 0, v___x_2328_);
v___x_2330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2330_, 0, v___x_2329_);
v___x_2331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2331_, 0, v___x_2330_);
return v___x_2331_;
}
}
}
else
{
lean_object* v___x_2334_; 
lean_dec_ref(v_live_2318_);
lean_dec(v_a_2317_);
lean_dec_ref(v_line_2316_);
v___x_2334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2334_, 0, v_x_2319_);
return v___x_2334_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1___boxed(lean_object* v_line_2335_, lean_object* v_a_2336_, lean_object* v_live_2337_, lean_object* v_x_2338_, lean_object* v___y_2339_){
_start:
{
lean_object* v_res_2340_; 
v_res_2340_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1(v_line_2335_, v_a_2336_, v_live_2337_, v_x_2338_);
return v_res_2340_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2(lean_object* v_line_2341_, lean_object* v_a_2342_, lean_object* v_x_2343_, lean_object* v_requestStream_2344_, lean_object* v_response_2345_, lean_object* v___x_2346_, lean_object* v_continueAnswer_2347_, lean_object* v_____r_2348_){
_start:
{
lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; 
v___x_2350_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2350_, 0, v_line_2341_);
lean_ctor_set(v___x_2350_, 1, v_a_2342_);
lean_ctor_set(v___x_2350_, 2, v_x_2343_);
v___x_2351_ = lean_box(0);
v___x_2352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2352_, 0, v_requestStream_2344_);
lean_ctor_set(v___x_2352_, 1, v_response_2345_);
lean_ctor_set(v___x_2352_, 2, v___x_2351_);
lean_ctor_set(v___x_2352_, 3, v___x_2346_);
lean_ctor_set(v___x_2352_, 4, v_continueAnswer_2347_);
v___x_2353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2353_, 0, v___x_2350_);
lean_ctor_set(v___x_2353_, 1, v___x_2352_);
v___x_2354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2354_, 0, v___x_2353_);
v___x_2355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2355_, 0, v___x_2354_);
v___x_2356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2356_, 0, v___x_2355_);
return v___x_2356_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2___boxed(lean_object* v_line_2357_, lean_object* v_a_2358_, lean_object* v_x_2359_, lean_object* v_requestStream_2360_, lean_object* v_response_2361_, lean_object* v___x_2362_, lean_object* v_continueAnswer_2363_, lean_object* v_____r_2364_, lean_object* v___y_2365_){
_start:
{
lean_object* v_res_2366_; 
v_res_2366_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2(v_line_2357_, v_a_2358_, v_x_2359_, v_requestStream_2360_, v_response_2361_, v___x_2362_, v_continueAnswer_2363_, v_____r_2364_);
return v_res_2366_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3(lean_object* v___f_2367_, lean_object* v_x_2368_){
_start:
{
if (lean_ptr_tag(v_x_2368_) == 0)
{
lean_object* v_a_2370_; lean_object* v___x_2372_; uint8_t v_isShared_2373_; uint8_t v_isSharedCheck_2378_; 
lean_dec_ref(v___f_2367_);
v_a_2370_ = lean_ctor_get(v_x_2368_, 0);
v_isSharedCheck_2378_ = !lean_is_exclusive(v_x_2368_);
if (v_isSharedCheck_2378_ == 0)
{
v___x_2372_ = v_x_2368_;
v_isShared_2373_ = v_isSharedCheck_2378_;
goto v_resetjp_2371_;
}
else
{
lean_inc(v_a_2370_);
lean_dec(v_x_2368_);
v___x_2372_ = lean_box(0);
v_isShared_2373_ = v_isSharedCheck_2378_;
goto v_resetjp_2371_;
}
v_resetjp_2371_:
{
lean_object* v___x_2375_; 
if (v_isShared_2373_ == 0)
{
v___x_2375_ = v___x_2372_;
goto v_reusejp_2374_;
}
else
{
lean_object* v_reuseFailAlloc_2377_; 
v_reuseFailAlloc_2377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2377_, 0, v_a_2370_);
v___x_2375_ = v_reuseFailAlloc_2377_;
goto v_reusejp_2374_;
}
v_reusejp_2374_:
{
lean_object* v___x_2376_; 
v___x_2376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2376_, 0, v___x_2375_);
return v___x_2376_;
}
}
}
else
{
lean_object* v_a_2379_; lean_object* v___x_2380_; 
v_a_2379_ = lean_ctor_get(v_x_2368_, 0);
lean_inc(v_a_2379_);
lean_dec_ref_known(v_x_2368_, 1);
v___x_2380_ = lean_apply_2(v___f_2367_, v_a_2379_, lean_box(0));
return v___x_2380_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3___boxed(lean_object* v___f_2381_, lean_object* v_x_2382_, lean_object* v___y_2383_){
_start:
{
lean_object* v_res_2384_; 
v_res_2384_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3(v___f_2381_, v_x_2382_);
return v_res_2384_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4(lean_object* v_close_2385_, lean_object* v_body_2386_, uint8_t v___x_2387_, lean_object* v___f_2388_, lean_object* v___f_2389_, lean_object* v_x_2390_){
_start:
{
if (lean_ptr_tag(v_x_2390_) == 0)
{
lean_object* v_a_2392_; lean_object* v___x_2394_; uint8_t v_isShared_2395_; uint8_t v_isSharedCheck_2400_; 
lean_dec_ref(v___f_2389_);
lean_dec_ref(v___f_2388_);
lean_dec(v_body_2386_);
lean_dec_ref(v_close_2385_);
v_a_2392_ = lean_ctor_get(v_x_2390_, 0);
v_isSharedCheck_2400_ = !lean_is_exclusive(v_x_2390_);
if (v_isSharedCheck_2400_ == 0)
{
v___x_2394_ = v_x_2390_;
v_isShared_2395_ = v_isSharedCheck_2400_;
goto v_resetjp_2393_;
}
else
{
lean_inc(v_a_2392_);
lean_dec(v_x_2390_);
v___x_2394_ = lean_box(0);
v_isShared_2395_ = v_isSharedCheck_2400_;
goto v_resetjp_2393_;
}
v_resetjp_2393_:
{
lean_object* v___x_2397_; 
if (v_isShared_2395_ == 0)
{
v___x_2397_ = v___x_2394_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2399_; 
v_reuseFailAlloc_2399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2399_, 0, v_a_2392_);
v___x_2397_ = v_reuseFailAlloc_2399_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
lean_object* v___x_2398_; 
v___x_2398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2398_, 0, v___x_2397_);
return v___x_2398_;
}
}
}
else
{
lean_object* v_a_2401_; uint8_t v___x_2402_; 
v_a_2401_ = lean_ctor_get(v_x_2390_, 0);
lean_inc(v_a_2401_);
lean_dec_ref_known(v_x_2390_, 1);
v___x_2402_ = lean_unbox(v_a_2401_);
lean_dec(v_a_2401_);
if (v___x_2402_ == 0)
{
lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; 
lean_dec_ref(v___f_2389_);
v___x_2403_ = lean_unsigned_to_nat(0u);
v___x_2404_ = lean_apply_2(v_close_2385_, v_body_2386_, lean_box(0));
v___x_2405_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2403_, v___x_2387_, v___x_2404_, v___f_2388_);
return v___x_2405_;
}
else
{
lean_object* v___x_2406_; lean_object* v___x_2407_; 
lean_dec_ref(v___f_2388_);
lean_dec(v_body_2386_);
lean_dec_ref(v_close_2385_);
v___x_2406_ = lean_box(0);
v___x_2407_ = lean_apply_2(v___f_2389_, v___x_2406_, lean_box(0));
return v___x_2407_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4___boxed(lean_object* v_close_2408_, lean_object* v_body_2409_, lean_object* v___x_2410_, lean_object* v___f_2411_, lean_object* v___f_2412_, lean_object* v_x_2413_, lean_object* v___y_2414_){
_start:
{
uint8_t v___x_1391__boxed_2415_; lean_object* v_res_2416_; 
v___x_1391__boxed_2415_ = lean_unbox(v___x_2410_);
v_res_2416_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4(v_close_2408_, v_body_2409_, v___x_1391__boxed_2415_, v___f_2411_, v___f_2412_, v_x_2413_);
return v_res_2416_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5(lean_object* v_line_2417_, lean_object* v_a_2418_, lean_object* v_live_2419_, lean_object* v_requestStream_2420_, lean_object* v_response_2421_, lean_object* v___x_2422_, lean_object* v_continueAnswer_2423_, lean_object* v_close_2424_, lean_object* v_body_2425_, uint8_t v___x_2426_, lean_object* v_isClosed_2427_, lean_object* v_x_2428_){
_start:
{
if (lean_ptr_tag(v_x_2428_) == 0)
{
lean_object* v_a_2436_; lean_object* v___x_2438_; uint8_t v_isShared_2439_; uint8_t v_isSharedCheck_2444_; 
lean_dec_ref(v_isClosed_2427_);
lean_dec(v_body_2425_);
lean_dec_ref(v_close_2424_);
lean_dec(v_continueAnswer_2423_);
lean_dec(v___x_2422_);
lean_dec_ref(v_response_2421_);
lean_dec_ref(v_requestStream_2420_);
lean_dec_ref(v_live_2419_);
lean_dec(v_a_2418_);
lean_dec_ref(v_line_2417_);
v_a_2436_ = lean_ctor_get(v_x_2428_, 0);
v_isSharedCheck_2444_ = !lean_is_exclusive(v_x_2428_);
if (v_isSharedCheck_2444_ == 0)
{
v___x_2438_ = v_x_2428_;
v_isShared_2439_ = v_isSharedCheck_2444_;
goto v_resetjp_2437_;
}
else
{
lean_inc(v_a_2436_);
lean_dec(v_x_2428_);
v___x_2438_ = lean_box(0);
v_isShared_2439_ = v_isSharedCheck_2444_;
goto v_resetjp_2437_;
}
v_resetjp_2437_:
{
lean_object* v___x_2441_; 
if (v_isShared_2439_ == 0)
{
v___x_2441_ = v___x_2438_;
goto v_reusejp_2440_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v_a_2436_);
v___x_2441_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2440_;
}
v_reusejp_2440_:
{
lean_object* v___x_2442_; 
v___x_2442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2442_, 0, v___x_2441_);
return v___x_2442_;
}
}
}
else
{
lean_object* v_a_2445_; 
v_a_2445_ = lean_ctor_get(v_x_2428_, 0);
if (lean_obj_tag(v_a_2445_) == 1)
{
lean_object* v_val_2446_; 
v_val_2446_ = lean_ctor_get(v_a_2445_, 0);
if (lean_obj_tag(v_val_2446_) == 0)
{
lean_object* v___f_2447_; lean_object* v___f_2448_; lean_object* v___x_2449_; lean_object* v___f_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; 
lean_dec_ref(v_live_2419_);
v___f_2447_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2___boxed), 9, 7);
lean_closure_set(v___f_2447_, 0, v_line_2417_);
lean_closure_set(v___f_2447_, 1, v_a_2418_);
lean_closure_set(v___f_2447_, 2, v_x_2428_);
lean_closure_set(v___f_2447_, 3, v_requestStream_2420_);
lean_closure_set(v___f_2447_, 4, v_response_2421_);
lean_closure_set(v___f_2447_, 5, v___x_2422_);
lean_closure_set(v___f_2447_, 6, v_continueAnswer_2423_);
lean_inc_ref(v___f_2447_);
v___f_2448_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2448_, 0, v___f_2447_);
v___x_2449_ = lean_box(v___x_2426_);
lean_inc(v_body_2425_);
v___f_2450_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_2450_, 0, v_close_2424_);
lean_closure_set(v___f_2450_, 1, v_body_2425_);
lean_closure_set(v___f_2450_, 2, v___x_2449_);
lean_closure_set(v___f_2450_, 3, v___f_2448_);
lean_closure_set(v___f_2450_, 4, v___f_2447_);
v___x_2451_ = lean_unsigned_to_nat(0u);
v___x_2452_ = lean_apply_2(v_isClosed_2427_, v_body_2425_, lean_box(0));
v___x_2453_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2451_, v___x_2426_, v___x_2452_, v___f_2450_);
return v___x_2453_;
}
else
{
lean_dec_ref(v_isClosed_2427_);
lean_dec(v_body_2425_);
lean_dec_ref(v_close_2424_);
lean_dec(v_continueAnswer_2423_);
lean_dec(v___x_2422_);
lean_dec_ref(v_response_2421_);
lean_dec_ref(v_requestStream_2420_);
goto v___jp_2430_;
}
}
else
{
lean_dec_ref(v_isClosed_2427_);
lean_dec(v_body_2425_);
lean_dec_ref(v_close_2424_);
lean_dec(v_continueAnswer_2423_);
lean_dec(v___x_2422_);
lean_dec_ref(v_response_2421_);
lean_dec_ref(v_requestStream_2420_);
goto v___jp_2430_;
}
}
v___jp_2430_:
{
lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2431_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2431_, 0, v_line_2417_);
lean_ctor_set(v___x_2431_, 1, v_a_2418_);
lean_ctor_set(v___x_2431_, 2, v_x_2428_);
v___x_2432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2432_, 0, v___x_2431_);
lean_ctor_set(v___x_2432_, 1, v_live_2419_);
v___x_2433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2433_, 0, v___x_2432_);
v___x_2434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2434_, 0, v___x_2433_);
v___x_2435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2435_, 0, v___x_2434_);
return v___x_2435_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5___boxed(lean_object* v_line_2454_, lean_object* v_a_2455_, lean_object* v_live_2456_, lean_object* v_requestStream_2457_, lean_object* v_response_2458_, lean_object* v___x_2459_, lean_object* v_continueAnswer_2460_, lean_object* v_close_2461_, lean_object* v_body_2462_, lean_object* v___x_2463_, lean_object* v_isClosed_2464_, lean_object* v_x_2465_, lean_object* v___y_2466_){
_start:
{
uint8_t v___x_1440__boxed_2467_; lean_object* v_res_2468_; 
v___x_1440__boxed_2467_ = lean_unbox(v___x_2463_);
v_res_2468_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5(v_line_2454_, v_a_2455_, v_live_2456_, v_requestStream_2457_, v_response_2458_, v___x_2459_, v_continueAnswer_2460_, v_close_2461_, v_body_2462_, v___x_1440__boxed_2467_, v_isClosed_2464_, v_x_2465_);
return v_res_2468_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6(lean_object* v_s_2471_, lean_object* v_line_2472_, lean_object* v_live_2473_, lean_object* v_requestStream_2474_, lean_object* v_response_2475_, lean_object* v___x_2476_, lean_object* v_continueAnswer_2477_, lean_object* v_close_2478_, lean_object* v_body_2479_, lean_object* v_isClosed_2480_, lean_object* v_tryRecv_2481_, lean_object* v___f_2482_, lean_object* v_x_2483_){
_start:
{
if (lean_ptr_tag(v_x_2483_) == 0)
{
lean_object* v_a_2485_; lean_object* v___x_2487_; uint8_t v_isShared_2488_; uint8_t v_isSharedCheck_2493_; 
lean_dec_ref(v___f_2482_);
lean_dec_ref(v_tryRecv_2481_);
lean_dec_ref(v_isClosed_2480_);
lean_dec(v_body_2479_);
lean_dec_ref(v_close_2478_);
lean_dec(v_continueAnswer_2477_);
lean_dec(v___x_2476_);
lean_dec_ref(v_response_2475_);
lean_dec_ref(v_requestStream_2474_);
lean_dec_ref(v_live_2473_);
lean_dec_ref(v_line_2472_);
lean_dec_ref(v_s_2471_);
v_a_2485_ = lean_ctor_get(v_x_2483_, 0);
v_isSharedCheck_2493_ = !lean_is_exclusive(v_x_2483_);
if (v_isSharedCheck_2493_ == 0)
{
v___x_2487_ = v_x_2483_;
v_isShared_2488_ = v_isSharedCheck_2493_;
goto v_resetjp_2486_;
}
else
{
lean_inc(v_a_2485_);
lean_dec(v_x_2483_);
v___x_2487_ = lean_box(0);
v_isShared_2488_ = v_isSharedCheck_2493_;
goto v_resetjp_2486_;
}
v_resetjp_2486_:
{
lean_object* v___x_2490_; 
if (v_isShared_2488_ == 0)
{
v___x_2490_ = v___x_2487_;
goto v_reusejp_2489_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2492_, 0, v_a_2485_);
v___x_2490_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2489_;
}
v_reusejp_2489_:
{
lean_object* v___x_2491_; 
v___x_2491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2491_, 0, v___x_2490_);
return v___x_2491_;
}
}
}
else
{
lean_object* v_a_2494_; lean_object* v___x_2496_; uint8_t v_isShared_2497_; uint8_t v_isSharedCheck_2515_; 
v_a_2494_ = lean_ctor_get(v_x_2483_, 0);
v_isSharedCheck_2515_ = !lean_is_exclusive(v_x_2483_);
if (v_isSharedCheck_2515_ == 0)
{
v___x_2496_ = v_x_2483_;
v_isShared_2497_ = v_isSharedCheck_2515_;
goto v_resetjp_2495_;
}
else
{
lean_inc(v_a_2494_);
lean_dec(v_x_2483_);
v___x_2496_ = lean_box(0);
v_isShared_2497_ = v_isSharedCheck_2515_;
goto v_resetjp_2495_;
}
v_resetjp_2495_:
{
uint8_t v___x_2498_; 
lean_inc(v_a_2494_);
lean_inc_ref(v_line_2472_);
v___x_2498_ = l_Std_Http_Server_Driver_writesBody(v_s_2471_, v_line_2472_, v_a_2494_);
if (v___x_2498_ == 0)
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2503_; 
lean_dec_ref(v___f_2482_);
lean_dec_ref(v_tryRecv_2481_);
lean_dec_ref(v_isClosed_2480_);
lean_dec(v_body_2479_);
lean_dec_ref(v_close_2478_);
lean_dec(v_continueAnswer_2477_);
lean_dec(v___x_2476_);
lean_dec_ref(v_response_2475_);
lean_dec_ref(v_requestStream_2474_);
v___x_2499_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___closed__0));
v___x_2500_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2500_, 0, v_line_2472_);
lean_ctor_set(v___x_2500_, 1, v_a_2494_);
lean_ctor_set(v___x_2500_, 2, v___x_2499_);
v___x_2501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2500_);
lean_ctor_set(v___x_2501_, 1, v_live_2473_);
if (v_isShared_2497_ == 0)
{
lean_ctor_set(v___x_2496_, 0, v___x_2501_);
v___x_2503_ = v___x_2496_;
goto v_reusejp_2502_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2501_);
v___x_2503_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2502_;
}
v_reusejp_2502_:
{
lean_object* v___x_2504_; 
v___x_2504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2503_);
return v___x_2504_;
}
}
else
{
lean_object* v___f_2506_; uint8_t v___x_2507_; lean_object* v___x_2508_; lean_object* v___f_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; 
lean_del_object(v___x_2496_);
lean_inc_ref(v_live_2473_);
lean_inc(v_a_2494_);
lean_inc_ref(v_line_2472_);
v___f_2506_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_2506_, 0, v_line_2472_);
lean_closure_set(v___f_2506_, 1, v_a_2494_);
lean_closure_set(v___f_2506_, 2, v_live_2473_);
v___x_2507_ = 0;
v___x_2508_ = lean_box(v___x_2507_);
lean_inc(v_body_2479_);
v___f_2509_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5___boxed), 13, 11);
lean_closure_set(v___f_2509_, 0, v_line_2472_);
lean_closure_set(v___f_2509_, 1, v_a_2494_);
lean_closure_set(v___f_2509_, 2, v_live_2473_);
lean_closure_set(v___f_2509_, 3, v_requestStream_2474_);
lean_closure_set(v___f_2509_, 4, v_response_2475_);
lean_closure_set(v___f_2509_, 5, v___x_2476_);
lean_closure_set(v___f_2509_, 6, v_continueAnswer_2477_);
lean_closure_set(v___f_2509_, 7, v_close_2478_);
lean_closure_set(v___f_2509_, 8, v_body_2479_);
lean_closure_set(v___f_2509_, 9, v___x_2508_);
lean_closure_set(v___f_2509_, 10, v_isClosed_2480_);
v___x_2510_ = lean_unsigned_to_nat(0u);
v___x_2511_ = lean_apply_2(v_tryRecv_2481_, v_body_2479_, lean_box(0));
v___x_2512_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2510_, v___x_2507_, v___x_2511_, v___f_2509_);
v___x_2513_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2510_, v___x_2507_, v___x_2512_, v___f_2506_);
v___x_2514_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2510_, v___x_2507_, v___x_2513_, v___f_2482_);
return v___x_2514_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___boxed(lean_object* v_s_2516_, lean_object* v_line_2517_, lean_object* v_live_2518_, lean_object* v_requestStream_2519_, lean_object* v_response_2520_, lean_object* v___x_2521_, lean_object* v_continueAnswer_2522_, lean_object* v_close_2523_, lean_object* v_body_2524_, lean_object* v_isClosed_2525_, lean_object* v_tryRecv_2526_, lean_object* v___f_2527_, lean_object* v_x_2528_, lean_object* v___y_2529_){
_start:
{
lean_object* v_res_2530_; 
v_res_2530_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6(v_s_2516_, v_line_2517_, v_live_2518_, v_requestStream_2519_, v_response_2520_, v___x_2521_, v_continueAnswer_2522_, v_close_2523_, v_body_2524_, v_isClosed_2525_, v_tryRecv_2526_, v___f_2527_, v_x_2528_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(lean_object* v_inst_2532_, lean_object* v_s_2533_, lean_object* v_live_2534_, lean_object* v_res_2535_){
_start:
{
lean_object* v_requestStream_2537_; lean_object* v_response_2538_; lean_object* v_continueAnswer_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2560_; 
v_requestStream_2537_ = lean_ctor_get(v_live_2534_, 0);
v_response_2538_ = lean_ctor_get(v_live_2534_, 1);
v_continueAnswer_2539_ = lean_ctor_get(v_live_2534_, 4);
v_isSharedCheck_2560_ = !lean_is_exclusive(v_live_2534_);
if (v_isSharedCheck_2560_ == 0)
{
lean_object* v_unused_2561_; lean_object* v_unused_2562_; 
v_unused_2561_ = lean_ctor_get(v_live_2534_, 3);
lean_dec(v_unused_2561_);
v_unused_2562_ = lean_ctor_get(v_live_2534_, 2);
lean_dec(v_unused_2562_);
v___x_2541_ = v_live_2534_;
v_isShared_2542_ = v_isSharedCheck_2560_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_continueAnswer_2539_);
lean_inc(v_response_2538_);
lean_inc(v_requestStream_2537_);
lean_dec(v_live_2534_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2560_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v_line_2543_; lean_object* v_body_2544_; lean_object* v_close_2545_; lean_object* v_isClosed_2546_; lean_object* v_tryRecv_2547_; lean_object* v_getKnownSize_2548_; lean_object* v___f_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v_live_2553_; 
v_line_2543_ = lean_ctor_get(v_res_2535_, 0);
lean_inc_ref(v_line_2543_);
v_body_2544_ = lean_ctor_get(v_res_2535_, 1);
lean_inc_n(v_body_2544_, 2);
lean_dec_ref(v_res_2535_);
v_close_2545_ = lean_ctor_get(v_inst_2532_, 1);
lean_inc_ref(v_close_2545_);
v_isClosed_2546_ = lean_ctor_get(v_inst_2532_, 2);
lean_inc_ref(v_isClosed_2546_);
v_tryRecv_2547_ = lean_ctor_get(v_inst_2532_, 4);
lean_inc_ref(v_tryRecv_2547_);
v_getKnownSize_2548_ = lean_ctor_get(v_inst_2532_, 5);
lean_inc_ref(v_getKnownSize_2548_);
lean_dec_ref(v_inst_2532_);
v___f_2549_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___closed__0));
v___x_2550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2550_, 0, v_body_2544_);
v___x_2551_ = lean_box(0);
lean_inc(v_continueAnswer_2539_);
lean_inc_ref(v_response_2538_);
lean_inc_ref(v_requestStream_2537_);
if (v_isShared_2542_ == 0)
{
lean_ctor_set(v___x_2541_, 3, v___x_2551_);
lean_ctor_set(v___x_2541_, 2, v___x_2550_);
v_live_2553_ = v___x_2541_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v_requestStream_2537_);
lean_ctor_set(v_reuseFailAlloc_2559_, 1, v_response_2538_);
lean_ctor_set(v_reuseFailAlloc_2559_, 2, v___x_2550_);
lean_ctor_set(v_reuseFailAlloc_2559_, 3, v___x_2551_);
lean_ctor_set(v_reuseFailAlloc_2559_, 4, v_continueAnswer_2539_);
v_live_2553_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
lean_object* v___f_2554_; lean_object* v___x_2555_; uint8_t v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; 
lean_inc(v_body_2544_);
v___f_2554_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___boxed), 14, 12);
lean_closure_set(v___f_2554_, 0, v_s_2533_);
lean_closure_set(v___f_2554_, 1, v_line_2543_);
lean_closure_set(v___f_2554_, 2, v_live_2553_);
lean_closure_set(v___f_2554_, 3, v_requestStream_2537_);
lean_closure_set(v___f_2554_, 4, v_response_2538_);
lean_closure_set(v___f_2554_, 5, v___x_2551_);
lean_closure_set(v___f_2554_, 6, v_continueAnswer_2539_);
lean_closure_set(v___f_2554_, 7, v_close_2545_);
lean_closure_set(v___f_2554_, 8, v_body_2544_);
lean_closure_set(v___f_2554_, 9, v_isClosed_2546_);
lean_closure_set(v___f_2554_, 10, v_tryRecv_2547_);
lean_closure_set(v___f_2554_, 11, v___f_2549_);
v___x_2555_ = lean_unsigned_to_nat(0u);
v___x_2556_ = 0;
v___x_2557_ = lean_apply_2(v_getKnownSize_2548_, v_body_2544_, lean_box(0));
v___x_2558_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2555_, v___x_2556_, v___x_2557_, v___f_2554_);
return v___x_2558_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___boxed(lean_object* v_inst_2563_, lean_object* v_s_2564_, lean_object* v_live_2565_, lean_object* v_res_2566_, lean_object* v_a_2567_){
_start:
{
lean_object* v_res_2568_; 
v_res_2568_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(v_inst_2563_, v_s_2564_, v_live_2565_, v_res_2566_);
return v_res_2568_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded(lean_object* v_00_u03b2_2569_, lean_object* v_inst_2570_, lean_object* v_s_2571_, lean_object* v_live_2572_, lean_object* v_res_2573_){
_start:
{
lean_object* v___x_2575_; 
v___x_2575_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(v_inst_2570_, v_s_2571_, v_live_2572_, v_res_2573_);
return v___x_2575_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___boxed(lean_object* v_00_u03b2_2576_, lean_object* v_inst_2577_, lean_object* v_s_2578_, lean_object* v_live_2579_, lean_object* v_res_2580_, lean_object* v_a_2581_){
_start:
{
lean_object* v_res_2582_; 
v_res_2582_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded(v_00_u03b2_2576_, v_inst_2577_, v_s_2578_, v_live_2579_, v_res_2580_);
return v_res_2582_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0(lean_object* v_live_2583_, lean_object* v_x_2584_){
_start:
{
if (lean_ptr_tag(v_x_2584_) == 0)
{
lean_object* v_a_2586_; lean_object* v___x_2588_; uint8_t v_isShared_2589_; uint8_t v_isSharedCheck_2594_; 
lean_dec_ref(v_live_2583_);
v_a_2586_ = lean_ctor_get(v_x_2584_, 0);
v_isSharedCheck_2594_ = !lean_is_exclusive(v_x_2584_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2588_ = v_x_2584_;
v_isShared_2589_ = v_isSharedCheck_2594_;
goto v_resetjp_2587_;
}
else
{
lean_inc(v_a_2586_);
lean_dec(v_x_2584_);
v___x_2588_ = lean_box(0);
v_isShared_2589_ = v_isSharedCheck_2594_;
goto v_resetjp_2587_;
}
v_resetjp_2587_:
{
lean_object* v___x_2591_; 
if (v_isShared_2589_ == 0)
{
v___x_2591_ = v___x_2588_;
goto v_reusejp_2590_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2586_);
v___x_2591_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2590_;
}
v_reusejp_2590_:
{
lean_object* v___x_2592_; 
v___x_2592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2592_, 0, v___x_2591_);
return v___x_2592_;
}
}
}
else
{
lean_object* v___x_2596_; uint8_t v_isShared_2597_; uint8_t v_isSharedCheck_2604_; 
v_isSharedCheck_2604_ = !lean_is_exclusive(v_x_2584_);
if (v_isSharedCheck_2604_ == 0)
{
lean_object* v_unused_2605_; 
v_unused_2605_ = lean_ctor_get(v_x_2584_, 0);
lean_dec(v_unused_2605_);
v___x_2596_ = v_x_2584_;
v_isShared_2597_ = v_isSharedCheck_2604_;
goto v_resetjp_2595_;
}
else
{
lean_dec(v_x_2584_);
v___x_2596_ = lean_box(0);
v_isShared_2597_ = v_isSharedCheck_2604_;
goto v_resetjp_2595_;
}
v_resetjp_2595_:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2601_; 
v___x_2598_ = lean_box(0);
v___x_2599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2599_, 0, v___x_2598_);
lean_ctor_set(v___x_2599_, 1, v_live_2583_);
if (v_isShared_2597_ == 0)
{
lean_ctor_set(v___x_2596_, 0, v___x_2599_);
v___x_2601_ = v___x_2596_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v___x_2599_);
v___x_2601_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
lean_object* v___x_2602_; 
v___x_2602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2602_, 0, v___x_2601_);
return v___x_2602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0___boxed(lean_object* v_live_2606_, lean_object* v_x_2607_, lean_object* v___y_2608_){
_start:
{
lean_object* v_res_2609_; 
v_res_2609_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0(v_live_2606_, v_x_2607_);
return v_res_2609_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1(uint8_t v___y_2610_, lean_object* v_live_2611_, lean_object* v_x_2612_){
_start:
{
if (lean_ptr_tag(v_x_2612_) == 0)
{
lean_object* v_a_2614_; lean_object* v___x_2616_; uint8_t v_isShared_2617_; uint8_t v_isSharedCheck_2622_; 
lean_dec_ref(v_live_2611_);
v_a_2614_ = lean_ctor_get(v_x_2612_, 0);
v_isSharedCheck_2622_ = !lean_is_exclusive(v_x_2612_);
if (v_isSharedCheck_2622_ == 0)
{
v___x_2616_ = v_x_2612_;
v_isShared_2617_ = v_isSharedCheck_2622_;
goto v_resetjp_2615_;
}
else
{
lean_inc(v_a_2614_);
lean_dec(v_x_2612_);
v___x_2616_ = lean_box(0);
v_isShared_2617_ = v_isSharedCheck_2622_;
goto v_resetjp_2615_;
}
v_resetjp_2615_:
{
lean_object* v___x_2619_; 
if (v_isShared_2617_ == 0)
{
v___x_2619_ = v___x_2616_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2621_; 
v_reuseFailAlloc_2621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2621_, 0, v_a_2614_);
v___x_2619_ = v_reuseFailAlloc_2621_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
lean_object* v___x_2620_; 
v___x_2620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2620_, 0, v___x_2619_);
return v___x_2620_;
}
}
}
else
{
lean_object* v_a_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2634_; 
v_a_2623_ = lean_ctor_get(v_x_2612_, 0);
v_isSharedCheck_2634_ = !lean_is_exclusive(v_x_2612_);
if (v_isSharedCheck_2634_ == 0)
{
v___x_2625_ = v_x_2612_;
v_isShared_2626_ = v_isSharedCheck_2634_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_a_2623_);
lean_dec(v_x_2612_);
v___x_2625_ = lean_box(0);
v_isShared_2626_ = v_isSharedCheck_2634_;
goto v_resetjp_2624_;
}
v_resetjp_2624_:
{
lean_object* v___x_2627_; uint8_t v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2631_; 
v___x_2627_ = lean_alloc_ctor(9, 0, 2);
v___x_2628_ = lean_unbox(v_a_2623_);
lean_dec(v_a_2623_);
lean_ctor_set_uint8(v___x_2627_, 0, v___x_2628_);
lean_ctor_set_uint8(v___x_2627_, 1, v___y_2610_);
v___x_2629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2629_, 0, v___x_2627_);
lean_ctor_set(v___x_2629_, 1, v_live_2611_);
if (v_isShared_2626_ == 0)
{
lean_ctor_set(v___x_2625_, 0, v___x_2629_);
v___x_2631_ = v___x_2625_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2633_; 
v_reuseFailAlloc_2633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2633_, 0, v___x_2629_);
v___x_2631_ = v_reuseFailAlloc_2633_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
lean_object* v___x_2632_; 
v___x_2632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2631_);
return v___x_2632_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1___boxed(lean_object* v___y_2635_, lean_object* v_live_2636_, lean_object* v_x_2637_, lean_object* v___y_2638_){
_start:
{
uint8_t v___y_708__boxed_2639_; lean_object* v_res_2640_; 
v___y_708__boxed_2639_ = lean_unbox(v___y_2635_);
v_res_2640_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1(v___y_708__boxed_2639_, v_live_2636_, v_x_2637_);
return v_res_2640_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2(lean_object* v_live_2641_, lean_object* v_wd_2642_, lean_object* v_x_2643_){
_start:
{
uint8_t v___y_2646_; 
if (lean_ptr_tag(v_x_2643_) == 0)
{
lean_object* v_a_2658_; lean_object* v___x_2660_; uint8_t v_isShared_2661_; uint8_t v_isSharedCheck_2666_; 
lean_dec_ref(v_wd_2642_);
lean_dec_ref(v_live_2641_);
v_a_2658_ = lean_ctor_get(v_x_2643_, 0);
v_isSharedCheck_2666_ = !lean_is_exclusive(v_x_2643_);
if (v_isSharedCheck_2666_ == 0)
{
v___x_2660_ = v_x_2643_;
v_isShared_2661_ = v_isSharedCheck_2666_;
goto v_resetjp_2659_;
}
else
{
lean_inc(v_a_2658_);
lean_dec(v_x_2643_);
v___x_2660_ = lean_box(0);
v_isShared_2661_ = v_isSharedCheck_2666_;
goto v_resetjp_2659_;
}
v_resetjp_2659_:
{
lean_object* v___x_2663_; 
if (v_isShared_2661_ == 0)
{
v___x_2663_ = v___x_2660_;
goto v_reusejp_2662_;
}
else
{
lean_object* v_reuseFailAlloc_2665_; 
v_reuseFailAlloc_2665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2665_, 0, v_a_2658_);
v___x_2663_ = v_reuseFailAlloc_2665_;
goto v_reusejp_2662_;
}
v_reusejp_2662_:
{
lean_object* v___x_2664_; 
v___x_2664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2663_);
return v___x_2664_;
}
}
}
else
{
lean_object* v_a_2667_; 
v_a_2667_ = lean_ctor_get(v_x_2643_, 0);
lean_inc(v_a_2667_);
lean_dec_ref_known(v_x_2643_, 1);
if (lean_obj_tag(v_a_2667_) == 1)
{
lean_object* v_val_2668_; 
v_val_2668_ = lean_ctor_get(v_a_2667_, 0);
lean_inc(v_val_2668_);
lean_dec_ref_known(v_a_2667_, 1);
if (lean_obj_tag(v_val_2668_) == 0)
{
uint8_t v___x_2669_; 
v___x_2669_ = 1;
v___y_2646_ = v___x_2669_;
goto v___jp_2645_;
}
else
{
lean_dec(v_val_2668_);
goto v___jp_2656_;
}
}
else
{
lean_dec(v_a_2667_);
goto v___jp_2656_;
}
}
v___jp_2645_:
{
lean_object* v___x_2647_; lean_object* v___f_2648_; lean_object* v___x_2649_; uint8_t v___x_2650_; uint8_t v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; 
v___x_2647_ = lean_box(v___y_2646_);
v___f_2648_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2648_, 0, v___x_2647_);
lean_closure_set(v___f_2648_, 1, v_live_2641_);
v___x_2649_ = lean_unsigned_to_nat(0u);
v___x_2650_ = 0;
v___x_2651_ = l_Std_Async_Watchdog_hasFired(v_wd_2642_);
v___x_2652_ = lean_box(v___x_2651_);
v___x_2653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2653_, 0, v___x_2652_);
v___x_2654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2654_, 0, v___x_2653_);
v___x_2655_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2649_, v___x_2650_, v___x_2654_, v___f_2648_);
return v___x_2655_;
}
v___jp_2656_:
{
uint8_t v___x_2657_; 
v___x_2657_ = 0;
v___y_2646_ = v___x_2657_;
goto v___jp_2645_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2___boxed(lean_object* v_live_2670_, lean_object* v_wd_2671_, lean_object* v_x_2672_, lean_object* v___y_2673_){
_start:
{
lean_object* v_res_2674_; 
v_res_2674_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2(v_live_2670_, v_wd_2671_, v_x_2672_);
return v_res_2674_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(lean_object* v_inst_2675_, lean_object* v_env_2676_, lean_object* v_s_2677_, lean_object* v_live_2678_, lean_object* v_x_2679_){
_start:
{
switch(lean_obj_tag(v_x_2679_))
{
case 0:
{
lean_object* v_input_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2690_; 
lean_dec_ref(v_s_2677_);
lean_dec_ref(v_env_2676_);
lean_dec_ref(v_inst_2675_);
v_input_2681_ = lean_ctor_get(v_x_2679_, 0);
v_isSharedCheck_2690_ = !lean_is_exclusive(v_x_2679_);
if (v_isSharedCheck_2690_ == 0)
{
v___x_2683_ = v_x_2679_;
v_isShared_2684_ = v_isSharedCheck_2690_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_input_2681_);
lean_dec(v_x_2679_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2690_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
lean_object* v___x_2685_; lean_object* v___x_2687_; 
v___x_2685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2685_, 0, v_input_2681_);
lean_ctor_set(v___x_2685_, 1, v_live_2678_);
if (v_isShared_2684_ == 0)
{
lean_ctor_set_tag(v___x_2683_, 1);
lean_ctor_set(v___x_2683_, 0, v___x_2685_);
v___x_2687_ = v___x_2683_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2689_; 
v_reuseFailAlloc_2689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2689_, 0, v___x_2685_);
v___x_2687_ = v_reuseFailAlloc_2689_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
lean_object* v___x_2688_; 
v___x_2688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2688_, 0, v___x_2687_);
return v___x_2688_;
}
}
}
case 1:
{
lean_object* v_result_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2723_; 
lean_dec_ref(v_env_2676_);
v_result_2691_ = lean_ctor_get(v_x_2679_, 0);
v_isSharedCheck_2723_ = !lean_is_exclusive(v_x_2679_);
if (v_isSharedCheck_2723_ == 0)
{
v___x_2693_ = v_x_2679_;
v_isShared_2694_ = v_isSharedCheck_2723_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_result_2691_);
lean_dec(v_x_2679_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2723_;
goto v_resetjp_2692_;
}
v_resetjp_2692_:
{
if (lean_ptr_tag(v_result_2691_) == 0)
{
lean_object* v_a_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2720_; 
lean_dec_ref(v_s_2677_);
lean_dec_ref(v_inst_2675_);
v_a_2695_ = lean_ctor_get(v_result_2691_, 0);
v_isSharedCheck_2720_ = !lean_is_exclusive(v_result_2691_);
if (v_isSharedCheck_2720_ == 0)
{
v___x_2697_ = v_result_2691_;
v_isShared_2698_ = v_isSharedCheck_2720_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_a_2695_);
lean_dec(v_result_2691_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2720_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
lean_object* v_requestStream_2699_; lean_object* v_response_2700_; lean_object* v_responseBody_2701_; lean_object* v_continueAnswer_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2718_; 
v_requestStream_2699_ = lean_ctor_get(v_live_2678_, 0);
v_response_2700_ = lean_ctor_get(v_live_2678_, 1);
v_responseBody_2701_ = lean_ctor_get(v_live_2678_, 2);
v_continueAnswer_2702_ = lean_ctor_get(v_live_2678_, 4);
v_isSharedCheck_2718_ = !lean_is_exclusive(v_live_2678_);
if (v_isSharedCheck_2718_ == 0)
{
lean_object* v_unused_2719_; 
v_unused_2719_ = lean_ctor_get(v_live_2678_, 3);
lean_dec(v_unused_2719_);
v___x_2704_ = v_live_2678_;
v_isShared_2705_ = v_isSharedCheck_2718_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_continueAnswer_2702_);
lean_inc(v_responseBody_2701_);
lean_inc(v_response_2700_);
lean_inc(v_requestStream_2699_);
lean_dec(v_live_2678_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2718_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v___x_2707_; 
if (v_isShared_2694_ == 0)
{
lean_ctor_set_tag(v___x_2693_, 4);
lean_ctor_set(v___x_2693_, 0, v_a_2695_);
v___x_2707_ = v___x_2693_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2717_; 
v_reuseFailAlloc_2717_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2717_, 0, v_a_2695_);
v___x_2707_ = v_reuseFailAlloc_2717_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
lean_object* v___x_2708_; lean_object* v___x_2710_; 
v___x_2708_ = lean_box(0);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 3, v___x_2708_);
v___x_2710_ = v___x_2704_;
goto v_reusejp_2709_;
}
else
{
lean_object* v_reuseFailAlloc_2716_; 
v_reuseFailAlloc_2716_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2716_, 0, v_requestStream_2699_);
lean_ctor_set(v_reuseFailAlloc_2716_, 1, v_response_2700_);
lean_ctor_set(v_reuseFailAlloc_2716_, 2, v_responseBody_2701_);
lean_ctor_set(v_reuseFailAlloc_2716_, 3, v___x_2708_);
lean_ctor_set(v_reuseFailAlloc_2716_, 4, v_continueAnswer_2702_);
v___x_2710_ = v_reuseFailAlloc_2716_;
goto v_reusejp_2709_;
}
v_reusejp_2709_:
{
lean_object* v___x_2711_; lean_object* v___x_2713_; 
v___x_2711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2707_);
lean_ctor_set(v___x_2711_, 1, v___x_2710_);
if (v_isShared_2698_ == 0)
{
lean_ctor_set_tag(v___x_2697_, 1);
lean_ctor_set(v___x_2697_, 0, v___x_2711_);
v___x_2713_ = v___x_2697_;
goto v_reusejp_2712_;
}
else
{
lean_object* v_reuseFailAlloc_2715_; 
v_reuseFailAlloc_2715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2715_, 0, v___x_2711_);
v___x_2713_ = v_reuseFailAlloc_2715_;
goto v_reusejp_2712_;
}
v_reusejp_2712_:
{
lean_object* v___x_2714_; 
v___x_2714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2714_, 0, v___x_2713_);
return v___x_2714_;
}
}
}
}
}
}
else
{
lean_object* v_a_2721_; lean_object* v___x_2722_; 
lean_del_object(v___x_2693_);
v_a_2721_ = lean_ctor_get(v_result_2691_, 0);
lean_inc(v_a_2721_);
lean_dec_ref_known(v_result_2691_, 1);
v___x_2722_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(v_inst_2675_, v_s_2677_, v_live_2678_, v_a_2721_);
return v___x_2722_;
}
}
}
case 2:
{
lean_object* v_outbox_2724_; lean_object* v___f_2725_; lean_object* v___x_2726_; uint8_t v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; 
lean_dec_ref(v_s_2677_);
lean_dec_ref(v_inst_2675_);
v_outbox_2724_ = lean_ctor_get(v_env_2676_, 4);
lean_inc_ref(v_outbox_2724_);
lean_dec_ref(v_env_2676_);
v___f_2725_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2725_, 0, v_live_2678_);
v___x_2726_ = lean_unsigned_to_nat(0u);
v___x_2727_ = 0;
v___x_2728_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_2724_);
v___x_2729_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2726_, v___x_2727_, v___x_2728_, v___f_2725_);
return v___x_2729_;
}
case 3:
{
lean_object* v_connectionContext_2730_; lean_object* v_wd_2731_; lean_object* v_token_2732_; lean_object* v___f_2733_; lean_object* v___x_2734_; uint8_t v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
lean_dec_ref(v_s_2677_);
lean_dec_ref(v_inst_2675_);
v_connectionContext_2730_ = lean_ctor_get(v_env_2676_, 6);
lean_inc_ref(v_connectionContext_2730_);
v_wd_2731_ = lean_ctor_get(v_env_2676_, 7);
lean_inc_ref(v_wd_2731_);
lean_dec_ref(v_env_2676_);
v_token_2732_ = lean_ctor_get(v_connectionContext_2730_, 1);
lean_inc_ref(v_token_2732_);
lean_dec_ref(v_connectionContext_2730_);
v___f_2733_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2733_, 0, v_live_2678_);
lean_closure_set(v___f_2733_, 1, v_wd_2731_);
v___x_2734_ = lean_unsigned_to_nat(0u);
v___x_2735_ = 0;
v___x_2736_ = l_Std_CancellationToken_getCancellationReason(v_token_2732_);
v___x_2737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2737_, 0, v___x_2736_);
v___x_2738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2738_, 0, v___x_2737_);
v___x_2739_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2734_, v___x_2735_, v___x_2738_, v___f_2733_);
return v___x_2739_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___boxed(lean_object* v_inst_2740_, lean_object* v_env_2741_, lean_object* v_s_2742_, lean_object* v_live_2743_, lean_object* v_x_2744_, lean_object* v_a_2745_){
_start:
{
lean_object* v_res_2746_; 
v_res_2746_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(v_inst_2740_, v_env_2741_, v_s_2742_, v_live_2743_, v_x_2744_);
return v_res_2746_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput(lean_object* v_00_u03b1_2747_, lean_object* v_00_u03c3_2748_, lean_object* v_inst_2749_, lean_object* v_inst_2750_, lean_object* v_env_2751_, lean_object* v_s_2752_, lean_object* v_live_2753_, lean_object* v_x_2754_){
_start:
{
lean_object* v___x_2756_; 
v___x_2756_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(v_inst_2750_, v_env_2751_, v_s_2752_, v_live_2753_, v_x_2754_);
return v___x_2756_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___boxed(lean_object* v_00_u03b1_2757_, lean_object* v_00_u03c3_2758_, lean_object* v_inst_2759_, lean_object* v_inst_2760_, lean_object* v_env_2761_, lean_object* v_s_2762_, lean_object* v_live_2763_, lean_object* v_x_2764_, lean_object* v_a_2765_){
_start:
{
lean_object* v_res_2766_; 
v_res_2766_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput(v_00_u03b1_2757_, v_00_u03c3_2758_, v_inst_2759_, v_inst_2760_, v_env_2761_, v_s_2762_, v_live_2763_, v_x_2764_);
lean_dec_ref(v_inst_2759_);
return v_res_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0(uint8_t v___y_2767_){
_start:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; 
v___x_2769_ = lean_box(v___y_2767_);
v___x_2770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2769_);
v___x_2771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2771_, 0, v___x_2770_);
return v___x_2771_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0___boxed(lean_object* v___y_2772_, lean_object* v___y_2773_){
_start:
{
uint8_t v___y_372__boxed_2774_; lean_object* v_res_2775_; 
v___y_372__boxed_2774_ = lean_unbox(v___y_2772_);
v_res_2775_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0(v___y_372__boxed_2774_);
return v_res_2775_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1(lean_object* v_x_2776_){
_start:
{
lean_object* v___x_2778_; 
v___x_2778_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1));
return v___x_2778_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1___boxed(lean_object* v_x_2779_, lean_object* v___y_2780_){
_start:
{
lean_object* v_res_2781_; 
v_res_2781_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1(v_x_2779_);
return v_res_2781_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2(lean_object* v_requestStream_2782_, lean_object* v_response_2783_, lean_object* v_responseBody_2784_, lean_object* v_handlerTask_2785_, lean_object* v_x_2786_){
_start:
{
if (lean_ptr_tag(v_x_2786_) == 0)
{
lean_object* v_a_2788_; lean_object* v___x_2790_; uint8_t v_isShared_2791_; uint8_t v_isSharedCheck_2796_; 
lean_dec(v_handlerTask_2785_);
lean_dec(v_responseBody_2784_);
lean_dec_ref(v_response_2783_);
lean_dec_ref(v_requestStream_2782_);
v_a_2788_ = lean_ctor_get(v_x_2786_, 0);
v_isSharedCheck_2796_ = !lean_is_exclusive(v_x_2786_);
if (v_isSharedCheck_2796_ == 0)
{
v___x_2790_ = v_x_2786_;
v_isShared_2791_ = v_isSharedCheck_2796_;
goto v_resetjp_2789_;
}
else
{
lean_inc(v_a_2788_);
lean_dec(v_x_2786_);
v___x_2790_ = lean_box(0);
v_isShared_2791_ = v_isSharedCheck_2796_;
goto v_resetjp_2789_;
}
v_resetjp_2789_:
{
lean_object* v___x_2793_; 
if (v_isShared_2791_ == 0)
{
v___x_2793_ = v___x_2790_;
goto v_reusejp_2792_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v_a_2788_);
v___x_2793_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2792_;
}
v_reusejp_2792_:
{
lean_object* v___x_2794_; 
v___x_2794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2794_, 0, v___x_2793_);
return v___x_2794_;
}
}
}
else
{
lean_object* v_a_2797_; lean_object* v___x_2799_; uint8_t v_isShared_2800_; uint8_t v_isSharedCheck_2810_; 
v_a_2797_ = lean_ctor_get(v_x_2786_, 0);
v_isSharedCheck_2810_ = !lean_is_exclusive(v_x_2786_);
if (v_isSharedCheck_2810_ == 0)
{
v___x_2799_ = v_x_2786_;
v_isShared_2800_ = v_isSharedCheck_2810_;
goto v_resetjp_2798_;
}
else
{
lean_inc(v_a_2797_);
lean_dec(v_x_2786_);
v___x_2799_ = lean_box(0);
v_isShared_2800_ = v_isSharedCheck_2810_;
goto v_resetjp_2798_;
}
v_resetjp_2798_:
{
lean_object* v___x_2801_; uint8_t v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2807_; 
v___x_2801_ = lean_alloc_ctor(8, 0, 1);
v___x_2802_ = lean_unbox(v_a_2797_);
lean_dec(v_a_2797_);
lean_ctor_set_uint8(v___x_2801_, 0, v___x_2802_);
v___x_2803_ = lean_box(0);
v___x_2804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2804_, 0, v_requestStream_2782_);
lean_ctor_set(v___x_2804_, 1, v_response_2783_);
lean_ctor_set(v___x_2804_, 2, v_responseBody_2784_);
lean_ctor_set(v___x_2804_, 3, v_handlerTask_2785_);
lean_ctor_set(v___x_2804_, 4, v___x_2803_);
v___x_2805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2805_, 0, v___x_2801_);
lean_ctor_set(v___x_2805_, 1, v___x_2804_);
if (v_isShared_2800_ == 0)
{
lean_ctor_set(v___x_2799_, 0, v___x_2805_);
v___x_2807_ = v___x_2799_;
goto v_reusejp_2806_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v___x_2805_);
v___x_2807_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2806_;
}
v_reusejp_2806_:
{
lean_object* v___x_2808_; 
v___x_2808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2808_, 0, v___x_2807_);
return v___x_2808_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2___boxed(lean_object* v_requestStream_2811_, lean_object* v_response_2812_, lean_object* v_responseBody_2813_, lean_object* v_handlerTask_2814_, lean_object* v_x_2815_, lean_object* v___y_2816_){
_start:
{
lean_object* v_res_2817_; 
v_res_2817_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2(v_requestStream_2811_, v_response_2812_, v_responseBody_2813_, v_handlerTask_2814_, v_x_2815_);
return v_res_2817_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3(lean_object* v_connectionContext_2818_, uint8_t v___x_2819_, lean_object* v_val_2820_, lean_object* v___f_2821_, lean_object* v___f_2822_, lean_object* v___f_2823_, lean_object* v_x_2824_){
_start:
{
if (lean_ptr_tag(v_x_2824_) == 0)
{
lean_object* v_a_2826_; lean_object* v___x_2828_; uint8_t v_isShared_2829_; uint8_t v_isSharedCheck_2834_; 
lean_dec_ref(v___f_2823_);
lean_dec_ref(v___f_2822_);
lean_dec_ref(v___f_2821_);
lean_dec_ref(v_val_2820_);
lean_dec_ref(v_connectionContext_2818_);
v_a_2826_ = lean_ctor_get(v_x_2824_, 0);
v_isSharedCheck_2834_ = !lean_is_exclusive(v_x_2824_);
if (v_isSharedCheck_2834_ == 0)
{
v___x_2828_ = v_x_2824_;
v_isShared_2829_ = v_isSharedCheck_2834_;
goto v_resetjp_2827_;
}
else
{
lean_inc(v_a_2826_);
lean_dec(v_x_2824_);
v___x_2828_ = lean_box(0);
v_isShared_2829_ = v_isSharedCheck_2834_;
goto v_resetjp_2827_;
}
v_resetjp_2827_:
{
lean_object* v___x_2831_; 
if (v_isShared_2829_ == 0)
{
v___x_2831_ = v___x_2828_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2833_; 
v_reuseFailAlloc_2833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2833_, 0, v_a_2826_);
v___x_2831_ = v_reuseFailAlloc_2833_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
lean_object* v___x_2832_; 
v___x_2832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2832_, 0, v___x_2831_);
return v___x_2832_;
}
}
}
else
{
lean_object* v_a_2835_; lean_object* v_token_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; uint8_t v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; 
v_a_2835_ = lean_ctor_get(v_x_2824_, 0);
lean_inc(v_a_2835_);
lean_dec_ref_known(v_x_2824_, 1);
v_token_2836_ = lean_ctor_get(v_connectionContext_2818_, 1);
lean_inc_ref(v_token_2836_);
lean_dec_ref(v_connectionContext_2818_);
v___x_2837_ = lean_box(v___x_2819_);
v___x_2838_ = l_Std_Channel_recvSelector___redArg(v___x_2837_, v_val_2820_);
v___x_2839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2839_, 0, v___x_2838_);
lean_ctor_set(v___x_2839_, 1, v___f_2821_);
v___x_2840_ = l_Std_CancellationToken_selector(v_token_2836_);
lean_inc_ref(v___f_2822_);
v___x_2841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2841_, 0, v___x_2840_);
lean_ctor_set(v___x_2841_, 1, v___f_2822_);
v___x_2842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2842_, 0, v_a_2835_);
lean_ctor_set(v___x_2842_, 1, v___f_2822_);
v___x_2843_ = lean_unsigned_to_nat(3u);
v___x_2844_ = lean_mk_empty_array_with_capacity(v___x_2843_);
v___x_2845_ = lean_array_push(v___x_2844_, v___x_2839_);
v___x_2846_ = lean_array_push(v___x_2845_, v___x_2841_);
v___x_2847_ = lean_array_push(v___x_2846_, v___x_2842_);
v___x_2848_ = lean_unsigned_to_nat(0u);
v___x_2849_ = 0;
v___x_2850_ = l_Std_Async_Selectable_one___redArg(v___x_2847_);
v___x_2851_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2848_, v___x_2849_, v___x_2850_, v___f_2823_);
return v___x_2851_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3___boxed(lean_object* v_connectionContext_2852_, lean_object* v___x_2853_, lean_object* v_val_2854_, lean_object* v___f_2855_, lean_object* v___f_2856_, lean_object* v___f_2857_, lean_object* v_x_2858_, lean_object* v___y_2859_){
_start:
{
uint8_t v___x_450__boxed_2860_; lean_object* v_res_2861_; 
v___x_450__boxed_2860_ = lean_unbox(v___x_2853_);
v_res_2861_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3(v_connectionContext_2852_, v___x_450__boxed_2860_, v_val_2854_, v___f_2855_, v___f_2856_, v___f_2857_, v_x_2858_);
return v_res_2861_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(lean_object* v_env_2866_, lean_object* v_live_2867_){
_start:
{
lean_object* v_continueAnswer_2869_; 
v_continueAnswer_2869_ = lean_ctor_get(v_live_2867_, 4);
if (lean_obj_tag(v_continueAnswer_2869_) == 1)
{
lean_object* v_config_2870_; lean_object* v_requestStream_2871_; lean_object* v_response_2872_; lean_object* v_responseBody_2873_; lean_object* v_handlerTask_2874_; lean_object* v_val_2875_; lean_object* v_connectionContext_2876_; lean_object* v_lingeringTimeout_2877_; lean_object* v___f_2878_; lean_object* v___f_2879_; lean_object* v___f_2880_; uint8_t v___x_2881_; lean_object* v___x_2882_; lean_object* v___f_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; 
lean_inc_ref(v_continueAnswer_2869_);
v_config_2870_ = lean_ctor_get(v_env_2866_, 1);
lean_inc_ref(v_config_2870_);
v_requestStream_2871_ = lean_ctor_get(v_live_2867_, 0);
lean_inc_ref(v_requestStream_2871_);
v_response_2872_ = lean_ctor_get(v_live_2867_, 1);
lean_inc_ref(v_response_2872_);
v_responseBody_2873_ = lean_ctor_get(v_live_2867_, 2);
lean_inc(v_responseBody_2873_);
v_handlerTask_2874_ = lean_ctor_get(v_live_2867_, 3);
lean_inc(v_handlerTask_2874_);
lean_dec_ref(v_live_2867_);
v_val_2875_ = lean_ctor_get(v_continueAnswer_2869_, 0);
lean_inc(v_val_2875_);
lean_dec_ref_known(v_continueAnswer_2869_, 1);
v_connectionContext_2876_ = lean_ctor_get(v_env_2866_, 6);
lean_inc_ref(v_connectionContext_2876_);
lean_dec_ref(v_env_2866_);
v_lingeringTimeout_2877_ = lean_ctor_get(v_config_2870_, 4);
lean_inc(v_lingeringTimeout_2877_);
lean_dec_ref(v_config_2870_);
v___f_2878_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__0));
v___f_2879_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__1));
v___f_2880_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2___boxed), 6, 4);
lean_closure_set(v___f_2880_, 0, v_requestStream_2871_);
lean_closure_set(v___f_2880_, 1, v_response_2872_);
lean_closure_set(v___f_2880_, 2, v_responseBody_2873_);
lean_closure_set(v___f_2880_, 3, v_handlerTask_2874_);
v___x_2881_ = 0;
v___x_2882_ = lean_box(v___x_2881_);
v___f_2883_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3___boxed), 8, 6);
lean_closure_set(v___f_2883_, 0, v_connectionContext_2876_);
lean_closure_set(v___f_2883_, 1, v___x_2882_);
lean_closure_set(v___f_2883_, 2, v_val_2875_);
lean_closure_set(v___f_2883_, 3, v___f_2878_);
lean_closure_set(v___f_2883_, 4, v___f_2879_);
lean_closure_set(v___f_2883_, 5, v___f_2880_);
v___x_2884_ = lean_unsigned_to_nat(0u);
v___x_2885_ = l_Std_Async_Selector_sleep(v_lingeringTimeout_2877_);
lean_dec(v_lingeringTimeout_2877_);
v___x_2886_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2884_, v___x_2881_, v___x_2885_, v___f_2883_);
return v___x_2886_;
}
else
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; 
lean_dec_ref(v_env_2866_);
v___x_2887_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__2));
v___x_2888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2888_, 0, v___x_2887_);
lean_ctor_set(v___x_2888_, 1, v_live_2867_);
v___x_2889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2889_, 0, v___x_2888_);
v___x_2890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2890_, 0, v___x_2889_);
return v___x_2890_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___boxed(lean_object* v_env_2891_, lean_object* v_live_2892_, lean_object* v_a_2893_){
_start:
{
lean_object* v_res_2894_; 
v_res_2894_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(v_env_2891_, v_live_2892_);
return v_res_2894_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue(lean_object* v_00_u03c3_2895_, lean_object* v_00_u03b1_2896_, lean_object* v_00_u03b2_2897_, lean_object* v_env_2898_, lean_object* v_live_2899_){
_start:
{
lean_object* v___x_2901_; 
v___x_2901_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(v_env_2898_, v_live_2899_);
return v___x_2901_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___boxed(lean_object* v_00_u03c3_2902_, lean_object* v_00_u03b1_2903_, lean_object* v_00_u03b2_2904_, lean_object* v_env_2905_, lean_object* v_live_2906_, lean_object* v_a_2907_){
_start:
{
lean_object* v_res_2908_; 
v_res_2908_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue(v_00_u03c3_2902_, v_00_u03b1_2903_, v_00_u03b2_2904_, v_env_2905_, v_live_2906_);
return v_res_2908_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0(uint8_t v___x_2909_, uint8_t v___x_2910_, lean_object* v_live_2911_, lean_object* v_____r_2912_){
_start:
{
lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; 
v___x_2914_ = lean_alloc_ctor(9, 0, 2);
lean_ctor_set_uint8(v___x_2914_, 0, v___x_2909_);
lean_ctor_set_uint8(v___x_2914_, 1, v___x_2910_);
v___x_2915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2915_, 0, v___x_2914_);
lean_ctor_set(v___x_2915_, 1, v_live_2911_);
v___x_2916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2915_);
v___x_2917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2917_, 0, v___x_2916_);
return v___x_2917_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0___boxed(lean_object* v___x_2918_, lean_object* v___x_2919_, lean_object* v_live_2920_, lean_object* v_____r_2921_, lean_object* v___y_2922_){
_start:
{
uint8_t v___x_1590__boxed_2923_; uint8_t v___x_1591__boxed_2924_; lean_object* v_res_2925_; 
v___x_1590__boxed_2923_ = lean_unbox(v___x_2918_);
v___x_1591__boxed_2924_ = lean_unbox(v___x_2919_);
v_res_2925_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0(v___x_1590__boxed_2923_, v___x_1591__boxed_2924_, v_live_2920_, v_____r_2921_);
return v_res_2925_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1(lean_object* v___f_2926_, lean_object* v_x_2927_){
_start:
{
if (lean_ptr_tag(v_x_2927_) == 0)
{
lean_object* v_a_2929_; lean_object* v___x_2931_; uint8_t v_isShared_2932_; uint8_t v_isSharedCheck_2937_; 
lean_dec_ref(v___f_2926_);
v_a_2929_ = lean_ctor_get(v_x_2927_, 0);
v_isSharedCheck_2937_ = !lean_is_exclusive(v_x_2927_);
if (v_isSharedCheck_2937_ == 0)
{
v___x_2931_ = v_x_2927_;
v_isShared_2932_ = v_isSharedCheck_2937_;
goto v_resetjp_2930_;
}
else
{
lean_inc(v_a_2929_);
lean_dec(v_x_2927_);
v___x_2931_ = lean_box(0);
v_isShared_2932_ = v_isSharedCheck_2937_;
goto v_resetjp_2930_;
}
v_resetjp_2930_:
{
lean_object* v___x_2934_; 
if (v_isShared_2932_ == 0)
{
v___x_2934_ = v___x_2931_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2936_; 
v_reuseFailAlloc_2936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2936_, 0, v_a_2929_);
v___x_2934_ = v_reuseFailAlloc_2936_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
lean_object* v___x_2935_; 
v___x_2935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2934_);
return v___x_2935_;
}
}
}
else
{
lean_object* v_a_2938_; lean_object* v___x_2939_; 
v_a_2938_ = lean_ctor_get(v_x_2927_, 0);
lean_inc(v_a_2938_);
lean_dec_ref_known(v_x_2927_, 1);
v___x_2939_ = lean_apply_2(v___f_2926_, v_a_2938_, lean_box(0));
return v___x_2939_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1___boxed(lean_object* v___f_2940_, lean_object* v_x_2941_, lean_object* v___y_2942_){
_start:
{
lean_object* v_res_2943_; 
v_res_2943_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1(v___f_2940_, v_x_2941_);
return v_res_2943_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2(lean_object* v_close_2944_, lean_object* v_body_2945_, uint8_t v___x_2946_, lean_object* v___f_2947_, lean_object* v___f_2948_, lean_object* v_x_2949_){
_start:
{
if (lean_ptr_tag(v_x_2949_) == 0)
{
lean_object* v_a_2951_; lean_object* v___x_2953_; uint8_t v_isShared_2954_; uint8_t v_isSharedCheck_2959_; 
lean_dec_ref(v___f_2948_);
lean_dec_ref(v___f_2947_);
lean_dec(v_body_2945_);
lean_dec_ref(v_close_2944_);
v_a_2951_ = lean_ctor_get(v_x_2949_, 0);
v_isSharedCheck_2959_ = !lean_is_exclusive(v_x_2949_);
if (v_isSharedCheck_2959_ == 0)
{
v___x_2953_ = v_x_2949_;
v_isShared_2954_ = v_isSharedCheck_2959_;
goto v_resetjp_2952_;
}
else
{
lean_inc(v_a_2951_);
lean_dec(v_x_2949_);
v___x_2953_ = lean_box(0);
v_isShared_2954_ = v_isSharedCheck_2959_;
goto v_resetjp_2952_;
}
v_resetjp_2952_:
{
lean_object* v___x_2956_; 
if (v_isShared_2954_ == 0)
{
v___x_2956_ = v___x_2953_;
goto v_reusejp_2955_;
}
else
{
lean_object* v_reuseFailAlloc_2958_; 
v_reuseFailAlloc_2958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2958_, 0, v_a_2951_);
v___x_2956_ = v_reuseFailAlloc_2958_;
goto v_reusejp_2955_;
}
v_reusejp_2955_:
{
lean_object* v___x_2957_; 
v___x_2957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2956_);
return v___x_2957_;
}
}
}
else
{
lean_object* v_a_2960_; uint8_t v___x_2961_; 
v_a_2960_ = lean_ctor_get(v_x_2949_, 0);
lean_inc(v_a_2960_);
lean_dec_ref_known(v_x_2949_, 1);
v___x_2961_ = lean_unbox(v_a_2960_);
lean_dec(v_a_2960_);
if (v___x_2961_ == 0)
{
lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
lean_dec_ref(v___f_2948_);
v___x_2962_ = lean_unsigned_to_nat(0u);
v___x_2963_ = lean_apply_2(v_close_2944_, v_body_2945_, lean_box(0));
v___x_2964_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2962_, v___x_2946_, v___x_2963_, v___f_2947_);
return v___x_2964_;
}
else
{
lean_object* v___x_2965_; lean_object* v___x_2966_; 
lean_dec_ref(v___f_2947_);
lean_dec(v_body_2945_);
lean_dec_ref(v_close_2944_);
v___x_2965_ = lean_box(0);
v___x_2966_ = lean_apply_2(v___f_2948_, v___x_2965_, lean_box(0));
return v___x_2966_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2___boxed(lean_object* v_close_2967_, lean_object* v_body_2968_, lean_object* v___x_2969_, lean_object* v___f_2970_, lean_object* v___f_2971_, lean_object* v_x_2972_, lean_object* v___y_2973_){
_start:
{
uint8_t v___x_1641__boxed_2974_; lean_object* v_res_2975_; 
v___x_1641__boxed_2974_ = lean_unbox(v___x_2969_);
v_res_2975_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2(v_close_2967_, v_body_2968_, v___x_1641__boxed_2974_, v___f_2970_, v___f_2971_, v_x_2972_);
return v_res_2975_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3(lean_object* v_inst_2976_, lean_object* v_env_2977_, lean_object* v_s_2978_, lean_object* v_live_2979_, lean_object* v_a_2980_, lean_object* v___f_2981_, uint8_t v___x_2982_, lean_object* v___f_2983_, lean_object* v_x_2984_){
_start:
{
if (lean_ptr_tag(v_x_2984_) == 0)
{
lean_object* v_a_2989_; lean_object* v___x_2991_; uint8_t v_isShared_2992_; uint8_t v_isSharedCheck_2997_; 
lean_dec_ref(v___f_2983_);
lean_dec_ref(v___f_2981_);
lean_dec(v_a_2980_);
lean_dec_ref(v_live_2979_);
lean_dec_ref(v_s_2978_);
lean_dec_ref(v_env_2977_);
lean_dec_ref(v_inst_2976_);
v_a_2989_ = lean_ctor_get(v_x_2984_, 0);
v_isSharedCheck_2997_ = !lean_is_exclusive(v_x_2984_);
if (v_isSharedCheck_2997_ == 0)
{
v___x_2991_ = v_x_2984_;
v_isShared_2992_ = v_isSharedCheck_2997_;
goto v_resetjp_2990_;
}
else
{
lean_inc(v_a_2989_);
lean_dec(v_x_2984_);
v___x_2991_ = lean_box(0);
v_isShared_2992_ = v_isSharedCheck_2997_;
goto v_resetjp_2990_;
}
v_resetjp_2990_:
{
lean_object* v___x_2994_; 
if (v_isShared_2992_ == 0)
{
v___x_2994_ = v___x_2991_;
goto v_reusejp_2993_;
}
else
{
lean_object* v_reuseFailAlloc_2996_; 
v_reuseFailAlloc_2996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2996_, 0, v_a_2989_);
v___x_2994_ = v_reuseFailAlloc_2996_;
goto v_reusejp_2993_;
}
v_reusejp_2993_:
{
lean_object* v___x_2995_; 
v___x_2995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2995_, 0, v___x_2994_);
return v___x_2995_;
}
}
}
else
{
lean_object* v_a_2998_; uint8_t v___x_2999_; 
v_a_2998_ = lean_ctor_get(v_x_2984_, 0);
lean_inc(v_a_2998_);
lean_dec_ref_known(v_x_2984_, 1);
v___x_2999_ = lean_unbox(v_a_2998_);
lean_dec(v_a_2998_);
if (v___x_2999_ == 0)
{
lean_object* v___x_3000_; 
lean_dec_ref(v___f_2983_);
lean_dec_ref(v___f_2981_);
v___x_3000_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(v_inst_2976_, v_env_2977_, v_s_2978_, v_live_2979_, v_a_2980_);
return v___x_3000_;
}
else
{
lean_dec_ref(v_live_2979_);
lean_dec_ref(v_s_2978_);
lean_dec_ref(v_env_2977_);
if (lean_obj_tag(v_a_2980_) == 1)
{
lean_object* v_result_3001_; 
v_result_3001_ = lean_ctor_get(v_a_2980_, 0);
lean_inc_ref(v_result_3001_);
lean_dec_ref_known(v_a_2980_, 1);
if (lean_ptr_tag(v_result_3001_) == 1)
{
lean_object* v_a_3002_; lean_object* v_close_3003_; lean_object* v_isClosed_3004_; lean_object* v_body_3005_; lean_object* v___x_3006_; lean_object* v___f_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; 
v_a_3002_ = lean_ctor_get(v_result_3001_, 0);
lean_inc(v_a_3002_);
lean_dec_ref_known(v_result_3001_, 1);
v_close_3003_ = lean_ctor_get(v_inst_2976_, 1);
lean_inc_ref(v_close_3003_);
v_isClosed_3004_ = lean_ctor_get(v_inst_2976_, 2);
lean_inc_ref(v_isClosed_3004_);
lean_dec_ref(v_inst_2976_);
v_body_3005_ = lean_ctor_get(v_a_3002_, 1);
lean_inc_n(v_body_3005_, 2);
lean_dec(v_a_3002_);
v___x_3006_ = lean_box(v___x_2982_);
v___f_3007_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_3007_, 0, v_close_3003_);
lean_closure_set(v___f_3007_, 1, v_body_3005_);
lean_closure_set(v___f_3007_, 2, v___x_3006_);
lean_closure_set(v___f_3007_, 3, v___f_2983_);
lean_closure_set(v___f_3007_, 4, v___f_2981_);
v___x_3008_ = lean_unsigned_to_nat(0u);
v___x_3009_ = lean_apply_2(v_isClosed_3004_, v_body_3005_, lean_box(0));
v___x_3010_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3008_, v___x_2982_, v___x_3009_, v___f_3007_);
return v___x_3010_;
}
else
{
lean_dec_ref(v_result_3001_);
lean_dec_ref(v___f_2983_);
lean_dec_ref(v_inst_2976_);
goto v___jp_2986_;
}
}
else
{
lean_dec_ref(v___f_2983_);
lean_dec(v_a_2980_);
lean_dec_ref(v_inst_2976_);
goto v___jp_2986_;
}
}
}
v___jp_2986_:
{
lean_object* v___x_2987_; lean_object* v___x_2988_; 
v___x_2987_ = lean_box(0);
v___x_2988_ = lean_apply_2(v___f_2981_, v___x_2987_, lean_box(0));
return v___x_2988_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3___boxed(lean_object* v_inst_3011_, lean_object* v_env_3012_, lean_object* v_s_3013_, lean_object* v_live_3014_, lean_object* v_a_3015_, lean_object* v___f_3016_, lean_object* v___x_3017_, lean_object* v___f_3018_, lean_object* v_x_3019_, lean_object* v___y_3020_){
_start:
{
uint8_t v___x_1691__boxed_3021_; lean_object* v_res_3022_; 
v___x_1691__boxed_3021_ = lean_unbox(v___x_3017_);
v_res_3022_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3(v_inst_3011_, v_env_3012_, v_s_3013_, v_live_3014_, v_a_3015_, v___f_3016_, v___x_1691__boxed_3021_, v___f_3018_, v_x_3019_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4(lean_object* v_env_3023_, lean_object* v_inst_3024_, lean_object* v_s_3025_, lean_object* v_live_3026_, lean_object* v___f_3027_, uint8_t v___x_3028_, lean_object* v___f_3029_, lean_object* v_x_3030_){
_start:
{
if (lean_ptr_tag(v_x_3030_) == 0)
{
lean_object* v_a_3032_; lean_object* v___x_3034_; uint8_t v_isShared_3035_; uint8_t v_isSharedCheck_3040_; 
lean_dec_ref(v___f_3029_);
lean_dec_ref(v___f_3027_);
lean_dec_ref(v_live_3026_);
lean_dec_ref(v_s_3025_);
lean_dec_ref(v_inst_3024_);
lean_dec_ref(v_env_3023_);
v_a_3032_ = lean_ctor_get(v_x_3030_, 0);
v_isSharedCheck_3040_ = !lean_is_exclusive(v_x_3030_);
if (v_isSharedCheck_3040_ == 0)
{
v___x_3034_ = v_x_3030_;
v_isShared_3035_ = v_isSharedCheck_3040_;
goto v_resetjp_3033_;
}
else
{
lean_inc(v_a_3032_);
lean_dec(v_x_3030_);
v___x_3034_ = lean_box(0);
v_isShared_3035_ = v_isSharedCheck_3040_;
goto v_resetjp_3033_;
}
v_resetjp_3033_:
{
lean_object* v___x_3037_; 
if (v_isShared_3035_ == 0)
{
v___x_3037_ = v___x_3034_;
goto v_reusejp_3036_;
}
else
{
lean_object* v_reuseFailAlloc_3039_; 
v_reuseFailAlloc_3039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3039_, 0, v_a_3032_);
v___x_3037_ = v_reuseFailAlloc_3039_;
goto v_reusejp_3036_;
}
v_reusejp_3036_:
{
lean_object* v___x_3038_; 
v___x_3038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3038_, 0, v___x_3037_);
return v___x_3038_;
}
}
}
else
{
lean_object* v_a_3041_; lean_object* v___x_3043_; uint8_t v_isShared_3044_; uint8_t v_isSharedCheck_3056_; 
v_a_3041_ = lean_ctor_get(v_x_3030_, 0);
v_isSharedCheck_3056_ = !lean_is_exclusive(v_x_3030_);
if (v_isSharedCheck_3056_ == 0)
{
v___x_3043_ = v_x_3030_;
v_isShared_3044_ = v_isSharedCheck_3056_;
goto v_resetjp_3042_;
}
else
{
lean_inc(v_a_3041_);
lean_dec(v_x_3030_);
v___x_3043_ = lean_box(0);
v_isShared_3044_ = v_isSharedCheck_3056_;
goto v_resetjp_3042_;
}
v_resetjp_3042_:
{
lean_object* v_wd_3045_; lean_object* v___x_3046_; lean_object* v___f_3047_; lean_object* v___x_3048_; uint8_t v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3052_; 
v_wd_3045_ = lean_ctor_get(v_env_3023_, 7);
lean_inc_ref(v_wd_3045_);
v___x_3046_ = lean_box(v___x_3028_);
v___f_3047_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3___boxed), 10, 8);
lean_closure_set(v___f_3047_, 0, v_inst_3024_);
lean_closure_set(v___f_3047_, 1, v_env_3023_);
lean_closure_set(v___f_3047_, 2, v_s_3025_);
lean_closure_set(v___f_3047_, 3, v_live_3026_);
lean_closure_set(v___f_3047_, 4, v_a_3041_);
lean_closure_set(v___f_3047_, 5, v___f_3027_);
lean_closure_set(v___f_3047_, 6, v___x_3046_);
lean_closure_set(v___f_3047_, 7, v___f_3029_);
v___x_3048_ = lean_unsigned_to_nat(0u);
v___x_3049_ = l_Std_Async_Watchdog_disarm(v_wd_3045_);
v___x_3050_ = lean_box(v___x_3049_);
if (v_isShared_3044_ == 0)
{
lean_ctor_set(v___x_3043_, 0, v___x_3050_);
v___x_3052_ = v___x_3043_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3055_; 
v_reuseFailAlloc_3055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3055_, 0, v___x_3050_);
v___x_3052_ = v_reuseFailAlloc_3055_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; 
v___x_3053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3053_, 0, v___x_3052_);
v___x_3054_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3048_, v___x_3028_, v___x_3053_, v___f_3047_);
return v___x_3054_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4___boxed(lean_object* v_env_3057_, lean_object* v_inst_3058_, lean_object* v_s_3059_, lean_object* v_live_3060_, lean_object* v___f_3061_, lean_object* v___x_3062_, lean_object* v___f_3063_, lean_object* v_x_3064_, lean_object* v___y_3065_){
_start:
{
uint8_t v___x_1755__boxed_3066_; lean_object* v_res_3067_; 
v___x_1755__boxed_3066_ = lean_unbox(v___x_3062_);
v_res_3067_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4(v_env_3057_, v_inst_3058_, v_s_3059_, v_live_3060_, v___f_3061_, v___x_1755__boxed_3066_, v___f_3063_, v_x_3064_);
return v_res_3067_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5(lean_object* v_inst_3068_, lean_object* v_inst_3069_, lean_object* v_inst_3070_, lean_object* v_env_3071_, lean_object* v_live_3072_, lean_object* v_sources_3073_, uint8_t v___x_3074_, lean_object* v___f_3075_, uint8_t v_watchWrites_3076_){
_start:
{
lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; 
v___x_3078_ = lean_unsigned_to_nat(0u);
v___x_3079_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(v_inst_3068_, v_inst_3069_, v_inst_3070_, v_env_3071_, v_live_3072_, v_sources_3073_, v_watchWrites_3076_);
v___x_3080_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3078_, v___x_3074_, v___x_3079_, v___f_3075_);
return v___x_3080_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5___boxed(lean_object* v_inst_3081_, lean_object* v_inst_3082_, lean_object* v_inst_3083_, lean_object* v_env_3084_, lean_object* v_live_3085_, lean_object* v_sources_3086_, lean_object* v___x_3087_, lean_object* v___f_3088_, lean_object* v_watchWrites_3089_, lean_object* v___y_3090_){
_start:
{
uint8_t v___x_1822__boxed_3091_; uint8_t v_watchWrites_boxed_3092_; lean_object* v_res_3093_; 
v___x_1822__boxed_3091_ = lean_unbox(v___x_3087_);
v_watchWrites_boxed_3092_ = lean_unbox(v_watchWrites_3089_);
v_res_3093_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5(v_inst_3081_, v_inst_3082_, v_inst_3083_, v_env_3084_, v_live_3085_, v_sources_3086_, v___x_1822__boxed_3091_, v___f_3088_, v_watchWrites_boxed_3092_);
lean_dec_ref(v_sources_3086_);
return v_res_3093_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6(lean_object* v___f_3094_, lean_object* v_x_3095_){
_start:
{
if (lean_ptr_tag(v_x_3095_) == 0)
{
lean_object* v_a_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3105_; 
lean_dec_ref(v___f_3094_);
v_a_3097_ = lean_ctor_get(v_x_3095_, 0);
v_isSharedCheck_3105_ = !lean_is_exclusive(v_x_3095_);
if (v_isSharedCheck_3105_ == 0)
{
v___x_3099_ = v_x_3095_;
v_isShared_3100_ = v_isSharedCheck_3105_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_a_3097_);
lean_dec(v_x_3095_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3105_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v___x_3102_; 
if (v_isShared_3100_ == 0)
{
v___x_3102_ = v___x_3099_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3104_; 
v_reuseFailAlloc_3104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3104_, 0, v_a_3097_);
v___x_3102_ = v_reuseFailAlloc_3104_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
lean_object* v___x_3103_; 
v___x_3103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3103_, 0, v___x_3102_);
return v___x_3103_;
}
}
}
else
{
lean_object* v_a_3106_; lean_object* v___x_3107_; 
v_a_3106_ = lean_ctor_get(v_x_3095_, 0);
lean_inc(v_a_3106_);
lean_dec_ref_known(v_x_3095_, 1);
v___x_3107_ = lean_apply_2(v___f_3094_, v_a_3106_, lean_box(0));
return v___x_3107_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed(lean_object* v___f_3108_, lean_object* v_x_3109_, lean_object* v___y_3110_){
_start:
{
lean_object* v_res_3111_; 
v_res_3111_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6(v___f_3108_, v_x_3109_);
return v_res_3111_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8(lean_object* v_env_3112_, lean_object* v_s_3113_, lean_object* v_inst_3114_, lean_object* v_inst_3115_, lean_object* v_inst_3116_, lean_object* v_live_3117_, uint8_t v___x_3118_, lean_object* v___f_3119_, lean_object* v_____x_3120_){
_start:
{
lean_object* v_fst_3122_; lean_object* v_snd_3123_; lean_object* v_config_3124_; lean_object* v_outbox_3125_; lean_object* v_wd_3126_; uint8_t v___x_3127_; uint8_t v___x_3128_; lean_object* v_sources_3129_; lean_object* v_timer_3130_; lean_object* v___x_3131_; lean_object* v___f_3132_; 
v_fst_3122_ = lean_ctor_get(v_____x_3120_, 0);
v_snd_3123_ = lean_ctor_get(v_____x_3120_, 1);
v_config_3124_ = lean_ctor_get(v_env_3112_, 1);
v_outbox_3125_ = lean_ctor_get(v_env_3112_, 4);
lean_inc_ref(v_outbox_3125_);
v_wd_3126_ = lean_ctor_get(v_env_3112_, 7);
lean_inc_ref(v_wd_3126_);
v___x_3127_ = lean_unbox(v_fst_3122_);
v___x_3128_ = lean_unbox(v_snd_3123_);
lean_inc_ref(v_config_3124_);
v_sources_3129_ = l_Std_Http_Server_Driver_sources(v_config_3124_, v_s_3113_, v___x_3127_, v___x_3128_);
v_timer_3130_ = lean_ctor_get(v_sources_3129_, 1);
lean_inc(v_timer_3130_);
v___x_3131_ = lean_box(v___x_3118_);
v___f_3132_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5___boxed), 10, 8);
lean_closure_set(v___f_3132_, 0, v_inst_3114_);
lean_closure_set(v___f_3132_, 1, v_inst_3115_);
lean_closure_set(v___f_3132_, 2, v_inst_3116_);
lean_closure_set(v___f_3132_, 3, v_env_3112_);
lean_closure_set(v___f_3132_, 4, v_live_3117_);
lean_closure_set(v___f_3132_, 5, v_sources_3129_);
lean_closure_set(v___f_3132_, 6, v___x_3131_);
lean_closure_set(v___f_3132_, 7, v___f_3119_);
if (!lean_is_scalar(v_timer_3130_))
{
lean_object* v_val_3139_; lean_object* v___x_3141_; uint8_t v_isShared_3142_; uint8_t v_isSharedCheck_3152_; 
v_val_3139_ = lean_ctor_get(v_timer_3130_, 0);
v_isSharedCheck_3152_ = !lean_is_exclusive(v_timer_3130_);
if (v_isSharedCheck_3152_ == 0)
{
v___x_3141_ = v_timer_3130_;
v_isShared_3142_ = v_isSharedCheck_3152_;
goto v_resetjp_3140_;
}
else
{
lean_inc(v_val_3139_);
lean_dec(v_timer_3130_);
v___x_3141_ = lean_box(0);
v_isShared_3142_ = v_isSharedCheck_3152_;
goto v_resetjp_3140_;
}
v_resetjp_3140_:
{
lean_object* v___f_3143_; lean_object* v___x_3144_; uint8_t v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3148_; 
v___f_3143_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3143_, 0, v___f_3132_);
v___x_3144_ = lean_unsigned_to_nat(0u);
v___x_3145_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(v_wd_3126_, v_outbox_3125_, v_val_3139_);
lean_dec_ref(v_outbox_3125_);
v___x_3146_ = lean_box(v___x_3145_);
if (v_isShared_3142_ == 0)
{
lean_ctor_set(v___x_3141_, 0, v___x_3146_);
v___x_3148_ = v___x_3141_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3151_; 
v_reuseFailAlloc_3151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3151_, 0, v___x_3146_);
v___x_3148_ = v_reuseFailAlloc_3151_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
lean_object* v___x_3149_; lean_object* v___x_3150_; 
v___x_3149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3149_, 0, v___x_3148_);
v___x_3150_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3144_, v___x_3118_, v___x_3149_, v___f_3143_);
return v___x_3150_;
}
}
}
else
{
lean_object* v___f_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; 
lean_dec_ref(v_wd_3126_);
lean_dec_ref(v_outbox_3125_);
v___f_3133_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3133_, 0, v___f_3132_);
v___x_3134_ = lean_unsigned_to_nat(0u);
v___x_3135_ = lean_box(v___x_3118_);
v___x_3136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3136_, 0, v___x_3135_);
v___x_3137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3136_);
v___x_3138_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3134_, v___x_3118_, v___x_3137_, v___f_3133_);
return v___x_3138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8___boxed(lean_object* v_env_3153_, lean_object* v_s_3154_, lean_object* v_inst_3155_, lean_object* v_inst_3156_, lean_object* v_inst_3157_, lean_object* v_live_3158_, lean_object* v___x_3159_, lean_object* v___f_3160_, lean_object* v_____x_3161_, lean_object* v___y_3162_){
_start:
{
uint8_t v___x_1877__boxed_3163_; lean_object* v_res_3164_; 
v___x_1877__boxed_3163_ = lean_unbox(v___x_3159_);
v_res_3164_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8(v_env_3153_, v_s_3154_, v_inst_3155_, v_inst_3156_, v_inst_3157_, v_live_3158_, v___x_1877__boxed_3163_, v___f_3160_, v_____x_3161_);
lean_dec_ref(v_____x_3161_);
return v_res_3164_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7(lean_object* v___f_3165_, lean_object* v_x_3166_){
_start:
{
if (lean_ptr_tag(v_x_3166_) == 0)
{
lean_object* v_a_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3176_; 
lean_dec_ref(v___f_3165_);
v_a_3168_ = lean_ctor_get(v_x_3166_, 0);
v_isSharedCheck_3176_ = !lean_is_exclusive(v_x_3166_);
if (v_isSharedCheck_3176_ == 0)
{
v___x_3170_ = v_x_3166_;
v_isShared_3171_ = v_isSharedCheck_3176_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_a_3168_);
lean_dec(v_x_3166_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3176_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3173_; 
if (v_isShared_3171_ == 0)
{
v___x_3173_ = v___x_3170_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3175_; 
v_reuseFailAlloc_3175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3175_, 0, v_a_3168_);
v___x_3173_ = v_reuseFailAlloc_3175_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
lean_object* v___x_3174_; 
v___x_3174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3174_, 0, v___x_3173_);
return v___x_3174_;
}
}
}
else
{
lean_object* v_a_3177_; lean_object* v___x_3178_; 
v_a_3177_ = lean_ctor_get(v_x_3166_, 0);
lean_inc(v_a_3177_);
lean_dec_ref_known(v_x_3166_, 1);
v___x_3178_ = lean_apply_2(v___f_3165_, v_a_3177_, lean_box(0));
return v___x_3178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed(lean_object* v___f_3179_, lean_object* v_x_3180_, lean_object* v___y_3181_){
_start:
{
lean_object* v_res_3182_; 
v_res_3182_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7(v___f_3179_, v_x_3180_);
return v_res_3182_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10(uint8_t v___x_3183_, uint8_t v___x_3184_, lean_object* v_____do__lift_3185_, lean_object* v___y_3186_){
_start:
{
uint8_t v___y_3189_; lean_object* v_ended_3193_; 
v_ended_3193_ = lean_ctor_get(v_____do__lift_3185_, 4);
if (!lean_is_scalar(v_ended_3193_))
{
v___y_3189_ = v___x_3184_;
goto v___jp_3188_;
}
else
{
v___y_3189_ = v___x_3183_;
goto v___jp_3188_;
}
v___jp_3188_:
{
lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; 
v___x_3190_ = lean_box(v___y_3189_);
v___x_3191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3191_, 0, v___x_3190_);
v___x_3192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3191_);
return v___x_3192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10___boxed(lean_object* v___x_3194_, lean_object* v___x_3195_, lean_object* v_____do__lift_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_){
_start:
{
uint8_t v___x_1978__boxed_3199_; uint8_t v___x_1979__boxed_3200_; lean_object* v_res_3201_; 
v___x_1978__boxed_3199_ = lean_unbox(v___x_3194_);
v___x_1979__boxed_3200_ = lean_unbox(v___x_3195_);
v_res_3201_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10(v___x_1978__boxed_3199_, v___x_1979__boxed_3200_, v_____do__lift_3196_, v___y_3197_);
lean_dec(v___y_3197_);
lean_dec_ref(v_____do__lift_3196_);
return v_res_3201_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9(uint8_t v___y_3202_, uint8_t v___x_3203_, lean_object* v___f_3204_, uint8_t v_____do__lift_3205_){
_start:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v___x_3213_; 
v___x_3207_ = lean_box(v___y_3202_);
v___x_3208_ = lean_box(v_____do__lift_3205_);
v___x_3209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3209_, 0, v___x_3207_);
lean_ctor_set(v___x_3209_, 1, v___x_3208_);
v___x_3210_ = lean_unsigned_to_nat(0u);
v___x_3211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3211_, 0, v___x_3209_);
v___x_3212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3212_, 0, v___x_3211_);
v___x_3213_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3210_, v___x_3203_, v___x_3212_, v___f_3204_);
return v___x_3213_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9___boxed(lean_object* v___y_3214_, lean_object* v___x_3215_, lean_object* v___f_3216_, lean_object* v_____do__lift_3217_, lean_object* v___y_3218_){
_start:
{
uint8_t v___y_2004__boxed_3219_; uint8_t v___x_2005__boxed_3220_; uint8_t v_____do__lift_2007__boxed_3221_; lean_object* v_res_3222_; 
v___y_2004__boxed_3219_ = lean_unbox(v___y_3214_);
v___x_2005__boxed_3220_ = lean_unbox(v___x_3215_);
v_____do__lift_2007__boxed_3221_ = lean_unbox(v_____do__lift_3217_);
v_res_3222_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9(v___y_2004__boxed_3219_, v___x_2005__boxed_3220_, v___f_3216_, v_____do__lift_2007__boxed_3221_);
return v_res_3222_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13(uint8_t v___x_3223_, lean_object* v___f_3224_, lean_object* v_requestStream_3225_, uint8_t v___x_3226_, lean_object* v_x_3227_){
_start:
{
uint8_t v___y_3230_; 
if (lean_ptr_tag(v_x_3227_) == 0)
{
lean_object* v_a_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3252_; 
lean_dec_ref(v_requestStream_3225_);
lean_dec_ref(v___f_3224_);
v_a_3244_ = lean_ctor_get(v_x_3227_, 0);
v_isSharedCheck_3252_ = !lean_is_exclusive(v_x_3227_);
if (v_isSharedCheck_3252_ == 0)
{
v___x_3246_ = v_x_3227_;
v_isShared_3247_ = v_isSharedCheck_3252_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_a_3244_);
lean_dec(v_x_3227_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3252_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v___x_3249_; 
if (v_isShared_3247_ == 0)
{
v___x_3249_ = v___x_3246_;
goto v_reusejp_3248_;
}
else
{
lean_object* v_reuseFailAlloc_3251_; 
v_reuseFailAlloc_3251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3251_, 0, v_a_3244_);
v___x_3249_ = v_reuseFailAlloc_3251_;
goto v_reusejp_3248_;
}
v_reusejp_3248_:
{
lean_object* v___x_3250_; 
v___x_3250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3250_, 0, v___x_3249_);
return v___x_3250_;
}
}
}
else
{
lean_object* v_a_3253_; uint8_t v___x_3254_; 
v_a_3253_ = lean_ctor_get(v_x_3227_, 0);
lean_inc(v_a_3253_);
lean_dec_ref_known(v_x_3227_, 1);
v___x_3254_ = lean_unbox(v_a_3253_);
lean_dec(v_a_3253_);
if (v___x_3254_ == 0)
{
v___y_3230_ = v___x_3226_;
goto v___jp_3229_;
}
else
{
v___y_3230_ = v___x_3223_;
goto v___jp_3229_;
}
}
v___jp_3229_:
{
lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___f_3233_; 
v___x_3231_ = lean_box(v___y_3230_);
v___x_3232_ = lean_box(v___x_3223_);
v___f_3233_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9___boxed), 5, 3);
lean_closure_set(v___f_3233_, 0, v___x_3231_);
lean_closure_set(v___f_3233_, 1, v___x_3232_);
lean_closure_set(v___f_3233_, 2, v___f_3224_);
if (v___y_3230_ == 0)
{
lean_object* v___f_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; 
lean_dec_ref(v_requestStream_3225_);
v___f_3234_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3234_, 0, v___f_3233_);
v___x_3235_ = lean_unsigned_to_nat(0u);
v___x_3236_ = lean_box(v___y_3230_);
v___x_3237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3237_, 0, v___x_3236_);
v___x_3238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3238_, 0, v___x_3237_);
v___x_3239_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3235_, v___y_3230_, v___x_3238_, v___f_3234_);
return v___x_3239_;
}
else
{
lean_object* v___f_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; 
v___f_3240_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3240_, 0, v___f_3233_);
v___x_3241_ = lean_unsigned_to_nat(0u);
v___x_3242_ = l_Std_Http_Body_Stream_hasInterest(v_requestStream_3225_);
v___x_3243_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3241_, v___x_3223_, v___x_3242_, v___f_3240_);
return v___x_3243_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13___boxed(lean_object* v___x_3255_, lean_object* v___f_3256_, lean_object* v_requestStream_3257_, lean_object* v___x_3258_, lean_object* v_x_3259_, lean_object* v___y_3260_){
_start:
{
uint8_t v___x_2033__boxed_3261_; uint8_t v___x_2035__boxed_3262_; lean_object* v_res_3263_; 
v___x_2033__boxed_3261_ = lean_unbox(v___x_3255_);
v___x_2035__boxed_3262_ = lean_unbox(v___x_3258_);
v_res_3263_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13(v___x_2033__boxed_3261_, v___f_3256_, v_requestStream_3257_, v___x_2035__boxed_3262_, v_x_3259_);
return v_res_3263_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3(void){
_start:
{
lean_object* v___x_3271_; lean_object* v___f_3272_; lean_object* v___f_3273_; 
v___x_3271_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4);
v___f_3272_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__2));
v___f_3273_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3273_, 0, v___f_3272_);
lean_closure_set(v___f_3273_, 1, v___x_3271_);
return v___f_3273_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4(void){
_start:
{
lean_object* v___f_3274_; lean_object* v___x_3275_; 
v___f_3274_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3);
v___x_3275_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_3275_, 0, lean_box(0));
lean_closure_set(v___x_3275_, 1, lean_box(0));
lean_closure_set(v___x_3275_, 2, lean_box(0));
lean_closure_set(v___x_3275_, 3, v___f_3274_);
return v___x_3275_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(lean_object* v_inst_3276_, lean_object* v_inst_3277_, lean_object* v_inst_3278_, lean_object* v_env_3279_, lean_object* v_s_3280_, lean_object* v_live_3281_){
_start:
{
uint8_t v___x_3283_; 
v___x_3283_ = l_Std_Http_Server_Driver_State_asksContinue(v_s_3280_);
if (v___x_3283_ == 0)
{
uint8_t v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___f_3287_; lean_object* v___f_3288_; lean_object* v___x_3289_; lean_object* v___f_3290_; lean_object* v___x_3291_; lean_object* v___f_3292_; uint8_t v___x_3293_; 
v___x_3284_ = 1;
v___x_3285_ = lean_box(v___x_3284_);
v___x_3286_ = lean_box(v___x_3283_);
lean_inc_ref_n(v_live_3281_, 3);
v___f_3287_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3287_, 0, v___x_3285_);
lean_closure_set(v___f_3287_, 1, v___x_3286_);
lean_closure_set(v___f_3287_, 2, v_live_3281_);
lean_inc_ref(v___f_3287_);
v___f_3288_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3288_, 0, v___f_3287_);
v___x_3289_ = lean_box(v___x_3283_);
lean_inc_ref_n(v_s_3280_, 2);
lean_inc_ref(v_inst_3278_);
lean_inc_ref(v_env_3279_);
v___f_3290_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4___boxed), 9, 7);
lean_closure_set(v___f_3290_, 0, v_env_3279_);
lean_closure_set(v___f_3290_, 1, v_inst_3278_);
lean_closure_set(v___f_3290_, 2, v_s_3280_);
lean_closure_set(v___f_3290_, 3, v_live_3281_);
lean_closure_set(v___f_3290_, 4, v___f_3287_);
lean_closure_set(v___f_3290_, 5, v___x_3289_);
lean_closure_set(v___f_3290_, 6, v___f_3288_);
v___x_3291_ = lean_box(v___x_3283_);
v___f_3292_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_3292_, 0, v_env_3279_);
lean_closure_set(v___f_3292_, 1, v_s_3280_);
lean_closure_set(v___f_3292_, 2, v_inst_3276_);
lean_closure_set(v___f_3292_, 3, v_inst_3277_);
lean_closure_set(v___f_3292_, 4, v_inst_3278_);
lean_closure_set(v___f_3292_, 5, v_live_3281_);
lean_closure_set(v___f_3292_, 6, v___x_3291_);
lean_closure_set(v___f_3292_, 7, v___f_3290_);
v___x_3293_ = l_Std_Http_Server_Driver_State_readsBodyState(v_s_3280_);
lean_dec_ref(v_s_3280_);
if (v___x_3293_ == 0)
{
lean_object* v___f_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; 
lean_dec_ref(v_live_3281_);
v___f_3294_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_3294_, 0, v___f_3292_);
v___x_3295_ = lean_box(v___x_3293_);
v___x_3296_ = lean_box(v___x_3293_);
v___x_3297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3297_, 0, v___x_3295_);
lean_ctor_set(v___x_3297_, 1, v___x_3296_);
v___x_3298_ = lean_unsigned_to_nat(0u);
v___x_3299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3299_, 0, v___x_3297_);
v___x_3300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3300_, 0, v___x_3299_);
v___x_3301_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3298_, v___x_3293_, v___x_3300_, v___f_3294_);
return v___x_3301_;
}
else
{
lean_object* v_requestStream_3302_; lean_object* v___f_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___f_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___f_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___f_3312_; lean_object* v___f_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_1352__overap_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; 
v_requestStream_3302_ = lean_ctor_get(v_live_3281_, 0);
lean_inc_ref_n(v_requestStream_3302_, 2);
lean_dec_ref(v_live_3281_);
v___f_3303_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_3303_, 0, v___f_3292_);
v___x_3304_ = lean_box(v___x_3283_);
v___x_3305_ = lean_box(v___x_3293_);
v___f_3306_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10___boxed), 5, 2);
lean_closure_set(v___f_3306_, 0, v___x_3304_);
lean_closure_set(v___f_3306_, 1, v___x_3305_);
v___x_3307_ = lean_box(v___x_3283_);
v___x_3308_ = lean_box(v___x_3293_);
v___f_3309_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13___boxed), 6, 4);
lean_closure_set(v___f_3309_, 0, v___x_3307_);
lean_closure_set(v___f_3309_, 1, v___f_3303_);
lean_closure_set(v___f_3309_, 2, v_requestStream_3302_);
lean_closure_set(v___f_3309_, 3, v___x_3308_);
v___x_3310_ = lean_unsigned_to_nat(0u);
v___x_3311_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3);
v___f_3312_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8);
v___f_3313_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__9));
v___x_3314_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4);
v___x_3315_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_3315_, 0, lean_box(0));
lean_closure_set(v___x_3315_, 1, lean_box(0));
lean_closure_set(v___x_3315_, 2, v___x_3311_);
lean_closure_set(v___x_3315_, 3, lean_box(0));
lean_closure_set(v___x_3315_, 4, lean_box(0));
lean_closure_set(v___x_3315_, 5, v___x_3314_);
lean_closure_set(v___x_3315_, 6, v___f_3306_);
v___x_1352__overap_3316_ = l_Std_Mutex_atomically___redArg(v___x_3311_, v___f_3312_, v___f_3313_, v_requestStream_3302_, v___x_3315_);
v___x_3317_ = lean_apply_1(v___x_1352__overap_3316_, lean_box(0));
v___x_3318_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3310_, v___x_3283_, v___x_3317_, v___f_3309_);
return v___x_3318_;
}
}
else
{
lean_object* v___x_3319_; 
lean_dec_ref(v_s_3280_);
lean_dec_ref(v_inst_3278_);
lean_dec_ref(v_inst_3277_);
lean_dec_ref(v_inst_3276_);
v___x_3319_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(v_env_3279_, v_live_3281_);
return v___x_3319_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___boxed(lean_object* v_inst_3320_, lean_object* v_inst_3321_, lean_object* v_inst_3322_, lean_object* v_env_3323_, lean_object* v_s_3324_, lean_object* v_live_3325_, lean_object* v_a_3326_){
_start:
{
lean_object* v_res_3327_; 
v_res_3327_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(v_inst_3320_, v_inst_3321_, v_inst_3322_, v_env_3323_, v_s_3324_, v_live_3325_);
return v_res_3327_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait(lean_object* v_00_u03b1_3328_, lean_object* v_00_u03c3_3329_, lean_object* v_inst_3330_, lean_object* v_inst_3331_, lean_object* v_inst_3332_, lean_object* v_env_3333_, lean_object* v_s_3334_, lean_object* v_live_3335_){
_start:
{
lean_object* v___x_3337_; 
v___x_3337_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(v_inst_3330_, v_inst_3331_, v_inst_3332_, v_env_3333_, v_s_3334_, v_live_3335_);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___boxed(lean_object* v_00_u03b1_3338_, lean_object* v_00_u03c3_3339_, lean_object* v_inst_3340_, lean_object* v_inst_3341_, lean_object* v_inst_3342_, lean_object* v_env_3343_, lean_object* v_s_3344_, lean_object* v_live_3345_, lean_object* v_a_3346_){
_start:
{
lean_object* v_res_3347_; 
v_res_3347_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait(v_00_u03b1_3338_, v_00_u03c3_3339_, v_inst_3340_, v_inst_3341_, v_inst_3342_, v_env_3343_, v_s_3344_, v_live_3345_);
return v_res_3347_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0(lean_object* v_x_3348_){
_start:
{
if (lean_ptr_tag(v_x_3348_) == 0)
{
lean_object* v_a_3350_; lean_object* v___x_3352_; uint8_t v_isShared_3353_; uint8_t v_isSharedCheck_3358_; 
v_a_3350_ = lean_ctor_get(v_x_3348_, 0);
v_isSharedCheck_3358_ = !lean_is_exclusive(v_x_3348_);
if (v_isSharedCheck_3358_ == 0)
{
v___x_3352_ = v_x_3348_;
v_isShared_3353_ = v_isSharedCheck_3358_;
goto v_resetjp_3351_;
}
else
{
lean_inc(v_a_3350_);
lean_dec(v_x_3348_);
v___x_3352_ = lean_box(0);
v_isShared_3353_ = v_isSharedCheck_3358_;
goto v_resetjp_3351_;
}
v_resetjp_3351_:
{
lean_object* v___x_3355_; 
if (v_isShared_3353_ == 0)
{
v___x_3355_ = v___x_3352_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3357_; 
v_reuseFailAlloc_3357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3357_, 0, v_a_3350_);
v___x_3355_ = v_reuseFailAlloc_3357_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
lean_object* v___x_3356_; 
v___x_3356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3356_, 0, v___x_3355_);
return v___x_3356_;
}
}
}
else
{
lean_object* v_a_3359_; lean_object* v___x_3361_; uint8_t v_isShared_3362_; uint8_t v_isSharedCheck_3368_; 
v_a_3359_ = lean_ctor_get(v_x_3348_, 0);
v_isSharedCheck_3368_ = !lean_is_exclusive(v_x_3348_);
if (v_isSharedCheck_3368_ == 0)
{
v___x_3361_ = v_x_3348_;
v_isShared_3362_ = v_isSharedCheck_3368_;
goto v_resetjp_3360_;
}
else
{
lean_inc(v_a_3359_);
lean_dec(v_x_3348_);
v___x_3361_ = lean_box(0);
v_isShared_3362_ = v_isSharedCheck_3368_;
goto v_resetjp_3360_;
}
v_resetjp_3360_:
{
lean_object* v_fst_3363_; lean_object* v___x_3365_; 
v_fst_3363_ = lean_ctor_get(v_a_3359_, 0);
lean_inc(v_fst_3363_);
lean_dec(v_a_3359_);
if (v_isShared_3362_ == 0)
{
lean_ctor_set(v___x_3361_, 0, v_fst_3363_);
v___x_3365_ = v___x_3361_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v_fst_3363_);
v___x_3365_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
lean_object* v___x_3366_; 
v___x_3366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3366_, 0, v___x_3365_);
return v___x_3366_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0___boxed(lean_object* v_x_3369_, lean_object* v___y_3370_){
_start:
{
lean_object* v_res_3371_; 
v_res_3371_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0(v_x_3369_);
return v_res_3371_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1(lean_object* v_x_3372_){
_start:
{
lean_object* v_fst_3373_; 
v_fst_3373_ = lean_ctor_get(v_x_3372_, 0);
lean_inc(v_fst_3373_);
return v_fst_3373_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1___boxed(lean_object* v_x_3374_){
_start:
{
lean_object* v_res_3375_; 
v_res_3375_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1(v_x_3374_);
lean_dec_ref(v_x_3374_);
return v_res_3375_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2(lean_object* v_____s_3376_){
_start:
{
lean_object* v_snd_3378_; lean_object* v_fst_3379_; lean_object* v___x_3381_; uint8_t v_isShared_3382_; uint8_t v_isSharedCheck_3399_; 
v_snd_3378_ = lean_ctor_get(v_____s_3376_, 1);
v_fst_3379_ = lean_ctor_get(v_____s_3376_, 0);
v_isSharedCheck_3399_ = !lean_is_exclusive(v_____s_3376_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3381_ = v_____s_3376_;
v_isShared_3382_ = v_isSharedCheck_3399_;
goto v_resetjp_3380_;
}
else
{
lean_inc(v_snd_3378_);
lean_inc(v_fst_3379_);
lean_dec(v_____s_3376_);
v___x_3381_ = lean_box(0);
v_isShared_3382_ = v_isSharedCheck_3399_;
goto v_resetjp_3380_;
}
v_resetjp_3380_:
{
lean_object* v_fst_3383_; lean_object* v_snd_3384_; lean_object* v___x_3386_; uint8_t v_isShared_3387_; uint8_t v_isSharedCheck_3398_; 
v_fst_3383_ = lean_ctor_get(v_snd_3378_, 0);
v_snd_3384_ = lean_ctor_get(v_snd_3378_, 1);
v_isSharedCheck_3398_ = !lean_is_exclusive(v_snd_3378_);
if (v_isSharedCheck_3398_ == 0)
{
v___x_3386_ = v_snd_3378_;
v_isShared_3387_ = v_isSharedCheck_3398_;
goto v_resetjp_3385_;
}
else
{
lean_inc(v_snd_3384_);
lean_inc(v_fst_3383_);
lean_dec(v_snd_3378_);
v___x_3386_ = lean_box(0);
v_isShared_3387_ = v_isSharedCheck_3398_;
goto v_resetjp_3385_;
}
v_resetjp_3385_:
{
lean_object* v___x_3388_; lean_object* v___x_3390_; 
v___x_3388_ = lean_box(0);
if (v_isShared_3387_ == 0)
{
v___x_3390_ = v___x_3386_;
goto v_reusejp_3389_;
}
else
{
lean_object* v_reuseFailAlloc_3397_; 
v_reuseFailAlloc_3397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3397_, 0, v_fst_3383_);
lean_ctor_set(v_reuseFailAlloc_3397_, 1, v_snd_3384_);
v___x_3390_ = v_reuseFailAlloc_3397_;
goto v_reusejp_3389_;
}
v_reusejp_3389_:
{
lean_object* v___x_3392_; 
if (v_isShared_3382_ == 0)
{
lean_ctor_set(v___x_3381_, 1, v___x_3390_);
v___x_3392_ = v___x_3381_;
goto v_reusejp_3391_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v_fst_3379_);
lean_ctor_set(v_reuseFailAlloc_3396_, 1, v___x_3390_);
v___x_3392_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3391_;
}
v_reusejp_3391_:
{
lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; 
v___x_3393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3393_, 0, v___x_3388_);
lean_ctor_set(v___x_3393_, 1, v___x_3392_);
v___x_3394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3394_, 0, v___x_3393_);
v___x_3395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3395_, 0, v___x_3394_);
return v___x_3395_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2___boxed(lean_object* v_____s_3400_, lean_object* v___y_3401_){
_start:
{
lean_object* v_res_3402_; 
v_res_3402_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2(v_____s_3400_);
return v_res_3402_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3(lean_object* v_a_3403_, lean_object* v_x_3404_){
_start:
{
if (lean_ptr_tag(v_x_3404_) == 0)
{
lean_object* v___x_3406_; 
v___x_3406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3406_, 0, v_x_3404_);
return v___x_3406_;
}
else
{
lean_object* v___x_3408_; uint8_t v_isShared_3409_; uint8_t v_isSharedCheck_3415_; 
v_isSharedCheck_3415_ = !lean_is_exclusive(v_x_3404_);
if (v_isSharedCheck_3415_ == 0)
{
lean_object* v_unused_3416_; 
v_unused_3416_ = lean_ctor_get(v_x_3404_, 0);
lean_dec(v_unused_3416_);
v___x_3408_ = v_x_3404_;
v_isShared_3409_ = v_isSharedCheck_3415_;
goto v_resetjp_3407_;
}
else
{
lean_dec(v_x_3404_);
v___x_3408_ = lean_box(0);
v_isShared_3409_ = v_isSharedCheck_3415_;
goto v_resetjp_3407_;
}
v_resetjp_3407_:
{
lean_object* v___x_3410_; lean_object* v___x_3412_; 
v___x_3410_ = l_Std_Http_Internal_Outbox_stop___redArg(v_a_3403_);
if (v_isShared_3409_ == 0)
{
lean_ctor_set(v___x_3408_, 0, v___x_3410_);
v___x_3412_ = v___x_3408_;
goto v_reusejp_3411_;
}
else
{
lean_object* v_reuseFailAlloc_3414_; 
v_reuseFailAlloc_3414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3414_, 0, v___x_3410_);
v___x_3412_ = v_reuseFailAlloc_3414_;
goto v_reusejp_3411_;
}
v_reusejp_3411_:
{
lean_object* v___x_3413_; 
v___x_3413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3412_);
return v___x_3413_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3___boxed(lean_object* v_a_3417_, lean_object* v_x_3418_, lean_object* v___y_3419_){
_start:
{
lean_object* v_res_3420_; 
v_res_3420_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3(v_a_3417_, v_x_3418_);
lean_dec_ref(v_a_3417_);
return v_res_3420_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4(lean_object* v_fst_3421_, lean_object* v_x_3422_){
_start:
{
if (lean_ptr_tag(v_x_3422_) == 0)
{
lean_object* v_a_3424_; lean_object* v___x_3426_; uint8_t v_isShared_3427_; uint8_t v_isSharedCheck_3432_; 
lean_dec_ref(v_fst_3421_);
v_a_3424_ = lean_ctor_get(v_x_3422_, 0);
v_isSharedCheck_3432_ = !lean_is_exclusive(v_x_3422_);
if (v_isSharedCheck_3432_ == 0)
{
v___x_3426_ = v_x_3422_;
v_isShared_3427_ = v_isSharedCheck_3432_;
goto v_resetjp_3425_;
}
else
{
lean_inc(v_a_3424_);
lean_dec(v_x_3422_);
v___x_3426_ = lean_box(0);
v_isShared_3427_ = v_isSharedCheck_3432_;
goto v_resetjp_3425_;
}
v_resetjp_3425_:
{
lean_object* v___x_3429_; 
if (v_isShared_3427_ == 0)
{
v___x_3429_ = v___x_3426_;
goto v_reusejp_3428_;
}
else
{
lean_object* v_reuseFailAlloc_3431_; 
v_reuseFailAlloc_3431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3431_, 0, v_a_3424_);
v___x_3429_ = v_reuseFailAlloc_3431_;
goto v_reusejp_3428_;
}
v_reusejp_3428_:
{
lean_object* v___x_3430_; 
v___x_3430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3430_, 0, v___x_3429_);
return v___x_3430_;
}
}
}
else
{
lean_object* v_a_3433_; lean_object* v___x_3435_; uint8_t v_isShared_3436_; uint8_t v_isSharedCheck_3452_; 
v_a_3433_ = lean_ctor_get(v_x_3422_, 0);
v_isSharedCheck_3452_ = !lean_is_exclusive(v_x_3422_);
if (v_isSharedCheck_3452_ == 0)
{
v___x_3435_ = v_x_3422_;
v_isShared_3436_ = v_isSharedCheck_3452_;
goto v_resetjp_3434_;
}
else
{
lean_inc(v_a_3433_);
lean_dec(v_x_3422_);
v___x_3435_ = lean_box(0);
v_isShared_3436_ = v_isSharedCheck_3452_;
goto v_resetjp_3434_;
}
v_resetjp_3434_:
{
lean_object* v_fst_3437_; lean_object* v_snd_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3451_; 
v_fst_3437_ = lean_ctor_get(v_a_3433_, 0);
v_snd_3438_ = lean_ctor_get(v_a_3433_, 1);
v_isSharedCheck_3451_ = !lean_is_exclusive(v_a_3433_);
if (v_isSharedCheck_3451_ == 0)
{
v___x_3440_ = v_a_3433_;
v_isShared_3441_ = v_isSharedCheck_3451_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_snd_3438_);
lean_inc(v_fst_3437_);
lean_dec(v_a_3433_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3451_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v___x_3443_; 
if (v_isShared_3441_ == 0)
{
lean_ctor_set(v___x_3440_, 1, v_fst_3437_);
lean_ctor_set(v___x_3440_, 0, v_fst_3421_);
v___x_3443_ = v___x_3440_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v_fst_3421_);
lean_ctor_set(v_reuseFailAlloc_3450_, 1, v_fst_3437_);
v___x_3443_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3447_; 
v___x_3444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3444_, 0, v_snd_3438_);
lean_ctor_set(v___x_3444_, 1, v___x_3443_);
v___x_3445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3445_, 0, v___x_3444_);
if (v_isShared_3436_ == 0)
{
lean_ctor_set(v___x_3435_, 0, v___x_3445_);
v___x_3447_ = v___x_3435_;
goto v_reusejp_3446_;
}
else
{
lean_object* v_reuseFailAlloc_3449_; 
v_reuseFailAlloc_3449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3449_, 0, v___x_3445_);
v___x_3447_ = v_reuseFailAlloc_3449_;
goto v_reusejp_3446_;
}
v_reusejp_3446_:
{
lean_object* v___x_3448_; 
v___x_3448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3448_, 0, v___x_3447_);
return v___x_3448_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4___boxed(lean_object* v_fst_3453_, lean_object* v_x_3454_, lean_object* v___y_3455_){
_start:
{
lean_object* v_res_3456_; 
v_res_3456_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4(v_fst_3453_, v_x_3454_);
return v_res_3456_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5(lean_object* v_fst_3457_, lean_object* v___x_3458_, lean_object* v_inst_3459_, lean_object* v_h_3460_, lean_object* v_responseBodyInstance_3461_, lean_object* v___x_3462_, lean_object* v___f_3463_, lean_object* v_snd_3464_, lean_object* v_x_3465_){
_start:
{
if (lean_ptr_tag(v_x_3465_) == 0)
{
lean_object* v_a_3467_; lean_object* v___x_3469_; uint8_t v_isShared_3470_; uint8_t v_isSharedCheck_3475_; 
lean_dec(v_snd_3464_);
lean_dec_ref(v___f_3463_);
lean_dec_ref(v___x_3462_);
lean_dec_ref(v_responseBodyInstance_3461_);
lean_dec_ref(v_h_3460_);
lean_dec_ref(v_inst_3459_);
lean_dec(v___x_3458_);
lean_dec_ref(v_fst_3457_);
v_a_3467_ = lean_ctor_get(v_x_3465_, 0);
v_isSharedCheck_3475_ = !lean_is_exclusive(v_x_3465_);
if (v_isSharedCheck_3475_ == 0)
{
v___x_3469_ = v_x_3465_;
v_isShared_3470_ = v_isSharedCheck_3475_;
goto v_resetjp_3468_;
}
else
{
lean_inc(v_a_3467_);
lean_dec(v_x_3465_);
v___x_3469_ = lean_box(0);
v_isShared_3470_ = v_isSharedCheck_3475_;
goto v_resetjp_3468_;
}
v_resetjp_3468_:
{
lean_object* v___x_3472_; 
if (v_isShared_3470_ == 0)
{
v___x_3472_ = v___x_3469_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3474_; 
v_reuseFailAlloc_3474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3474_, 0, v_a_3467_);
v___x_3472_ = v_reuseFailAlloc_3474_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
lean_object* v___x_3473_; 
v___x_3473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3473_, 0, v___x_3472_);
return v___x_3473_;
}
}
}
else
{
lean_object* v_a_3476_; lean_object* v___x_3478_; uint8_t v_isShared_3479_; uint8_t v_isSharedCheck_3527_; 
v_a_3476_ = lean_ctor_get(v_x_3465_, 0);
v_isSharedCheck_3527_ = !lean_is_exclusive(v_x_3465_);
if (v_isSharedCheck_3527_ == 0)
{
v___x_3478_ = v_x_3465_;
v_isShared_3479_ = v_isSharedCheck_3527_;
goto v_resetjp_3477_;
}
else
{
lean_inc(v_a_3476_);
lean_dec(v_x_3465_);
v___x_3478_ = lean_box(0);
v_isShared_3479_ = v_isSharedCheck_3527_;
goto v_resetjp_3477_;
}
v_resetjp_3477_:
{
lean_object* v_fst_3480_; lean_object* v_snd_3481_; lean_object* v___x_3483_; uint8_t v_isShared_3484_; uint8_t v_isSharedCheck_3526_; 
v_fst_3480_ = lean_ctor_get(v_a_3476_, 0);
v_snd_3481_ = lean_ctor_get(v_a_3476_, 1);
v_isSharedCheck_3526_ = !lean_is_exclusive(v_a_3476_);
if (v_isSharedCheck_3526_ == 0)
{
v___x_3483_ = v_a_3476_;
v_isShared_3484_ = v_isSharedCheck_3526_;
goto v_resetjp_3482_;
}
else
{
lean_inc(v_snd_3481_);
lean_inc(v_fst_3480_);
lean_dec(v_a_3476_);
v___x_3483_ = lean_box(0);
v_isShared_3484_ = v_isSharedCheck_3526_;
goto v_resetjp_3482_;
}
v_resetjp_3482_:
{
uint8_t v___x_3485_; 
v___x_3485_ = l_Std_Http_Server_Driver_State_isClosed(v_fst_3457_);
if (v___x_3485_ == 0)
{
lean_dec(v_snd_3464_);
if (!lean_is_scalar(v_snd_3481_))
{
lean_object* v_val_3499_; lean_object* v___x_3501_; uint8_t v_isShared_3502_; uint8_t v_isSharedCheck_3516_; 
lean_dec_ref(v___f_3463_);
lean_dec_ref(v___x_3462_);
lean_dec_ref(v_responseBodyInstance_3461_);
lean_dec_ref(v_h_3460_);
lean_dec_ref(v_inst_3459_);
lean_dec(v___x_3458_);
v_val_3499_ = lean_ctor_get(v_snd_3481_, 0);
v_isSharedCheck_3516_ = !lean_is_exclusive(v_snd_3481_);
if (v_isSharedCheck_3516_ == 0)
{
v___x_3501_ = v_snd_3481_;
v_isShared_3502_ = v_isSharedCheck_3516_;
goto v_resetjp_3500_;
}
else
{
lean_inc(v_val_3499_);
lean_dec(v_snd_3481_);
v___x_3501_ = lean_box(0);
v_isShared_3502_ = v_isSharedCheck_3516_;
goto v_resetjp_3500_;
}
v_resetjp_3500_:
{
lean_object* v___x_3503_; uint8_t v___x_3504_; lean_object* v___x_3506_; 
v___x_3503_ = lean_alloc_ctor(2, 0, 1);
v___x_3504_ = lean_unbox(v_val_3499_);
lean_dec(v_val_3499_);
lean_ctor_set_uint8(v___x_3503_, 0, v___x_3504_);
if (v_isShared_3484_ == 0)
{
lean_ctor_set(v___x_3483_, 1, v___x_3503_);
lean_ctor_set(v___x_3483_, 0, v_fst_3457_);
v___x_3506_ = v___x_3483_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3515_; 
v_reuseFailAlloc_3515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3515_, 0, v_fst_3457_);
lean_ctor_set(v_reuseFailAlloc_3515_, 1, v___x_3503_);
v___x_3506_ = v_reuseFailAlloc_3515_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
lean_object* v___x_3507_; lean_object* v___x_3509_; 
v___x_3507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3507_, 0, v_fst_3480_);
lean_ctor_set(v___x_3507_, 1, v___x_3506_);
if (v_isShared_3502_ == 0)
{
lean_ctor_set(v___x_3501_, 0, v___x_3507_);
v___x_3509_ = v___x_3501_;
goto v_reusejp_3508_;
}
else
{
lean_object* v_reuseFailAlloc_3514_; 
v_reuseFailAlloc_3514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3514_, 0, v___x_3507_);
v___x_3509_ = v_reuseFailAlloc_3514_;
goto v_reusejp_3508_;
}
v_reusejp_3508_:
{
lean_object* v___x_3511_; 
if (v_isShared_3479_ == 0)
{
lean_ctor_set(v___x_3478_, 0, v___x_3509_);
v___x_3511_ = v___x_3478_;
goto v_reusejp_3510_;
}
else
{
lean_object* v_reuseFailAlloc_3513_; 
v_reuseFailAlloc_3513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3513_, 0, v___x_3509_);
v___x_3511_ = v_reuseFailAlloc_3513_;
goto v_reusejp_3510_;
}
v_reusejp_3510_:
{
lean_object* v___x_3512_; 
v___x_3512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3512_, 0, v___x_3511_);
return v___x_3512_;
}
}
}
}
}
else
{
uint8_t v___x_3486_; 
v___x_3486_ = l_Std_Http_Server_Driver_State_waits(v_fst_3457_);
if (v___x_3486_ == 0)
{
lean_object* v___x_3488_; 
lean_dec_ref(v___f_3463_);
lean_dec_ref(v___x_3462_);
lean_dec_ref(v_responseBodyInstance_3461_);
lean_dec_ref(v_h_3460_);
lean_dec_ref(v_inst_3459_);
if (v_isShared_3484_ == 0)
{
lean_ctor_set(v___x_3483_, 1, v___x_3458_);
lean_ctor_set(v___x_3483_, 0, v_fst_3457_);
v___x_3488_ = v___x_3483_;
goto v_reusejp_3487_;
}
else
{
lean_object* v_reuseFailAlloc_3495_; 
v_reuseFailAlloc_3495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3495_, 0, v_fst_3457_);
lean_ctor_set(v_reuseFailAlloc_3495_, 1, v___x_3458_);
v___x_3488_ = v_reuseFailAlloc_3495_;
goto v_reusejp_3487_;
}
v_reusejp_3487_:
{
lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3492_; 
v___x_3489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3489_, 0, v_fst_3480_);
lean_ctor_set(v___x_3489_, 1, v___x_3488_);
v___x_3490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3490_, 0, v___x_3489_);
if (v_isShared_3479_ == 0)
{
lean_ctor_set(v___x_3478_, 0, v___x_3490_);
v___x_3492_ = v___x_3478_;
goto v_reusejp_3491_;
}
else
{
lean_object* v_reuseFailAlloc_3494_; 
v_reuseFailAlloc_3494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3494_, 0, v___x_3490_);
v___x_3492_ = v_reuseFailAlloc_3494_;
goto v_reusejp_3491_;
}
v_reusejp_3491_:
{
lean_object* v___x_3493_; 
v___x_3493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3493_, 0, v___x_3492_);
return v___x_3493_;
}
}
}
else
{
lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; 
lean_del_object(v___x_3483_);
lean_del_object(v___x_3478_);
lean_dec(v___x_3458_);
v___x_3496_ = lean_unsigned_to_nat(0u);
v___x_3497_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(v_inst_3459_, v_h_3460_, v_responseBodyInstance_3461_, v___x_3462_, v_fst_3457_, v_fst_3480_);
v___x_3498_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3496_, v___x_3485_, v___x_3497_, v___f_3463_);
return v___x_3498_;
}
}
}
else
{
lean_object* v___x_3518_; 
lean_dec(v_snd_3481_);
lean_dec_ref(v___f_3463_);
lean_dec_ref(v___x_3462_);
lean_dec_ref(v_responseBodyInstance_3461_);
lean_dec_ref(v_h_3460_);
lean_dec_ref(v_inst_3459_);
lean_dec(v___x_3458_);
if (v_isShared_3484_ == 0)
{
lean_ctor_set(v___x_3483_, 1, v_snd_3464_);
lean_ctor_set(v___x_3483_, 0, v_fst_3457_);
v___x_3518_ = v___x_3483_;
goto v_reusejp_3517_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v_fst_3457_);
lean_ctor_set(v_reuseFailAlloc_3525_, 1, v_snd_3464_);
v___x_3518_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3517_;
}
v_reusejp_3517_:
{
lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3522_; 
v___x_3519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3519_, 0, v_fst_3480_);
lean_ctor_set(v___x_3519_, 1, v___x_3518_);
v___x_3520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3520_, 0, v___x_3519_);
if (v_isShared_3479_ == 0)
{
lean_ctor_set(v___x_3478_, 0, v___x_3520_);
v___x_3522_ = v___x_3478_;
goto v_reusejp_3521_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v___x_3520_);
v___x_3522_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3521_;
}
v_reusejp_3521_:
{
lean_object* v___x_3523_; 
v___x_3523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3523_, 0, v___x_3522_);
return v___x_3523_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5___boxed(lean_object* v_fst_3528_, lean_object* v___x_3529_, lean_object* v_inst_3530_, lean_object* v_h_3531_, lean_object* v_responseBodyInstance_3532_, lean_object* v___x_3533_, lean_object* v___f_3534_, lean_object* v_snd_3535_, lean_object* v_x_3536_, lean_object* v___y_3537_){
_start:
{
lean_object* v_res_3538_; 
v_res_3538_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5(v_fst_3528_, v___x_3529_, v_inst_3530_, v_h_3531_, v_responseBodyInstance_3532_, v___x_3533_, v___f_3534_, v_snd_3535_, v_x_3536_);
return v_res_3538_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6(lean_object* v_config_3539_, lean_object* v_fst_3540_, lean_object* v_a_3541_, lean_object* v_snd_3542_, lean_object* v___x_3543_, lean_object* v_inst_3544_, lean_object* v_h_3545_, lean_object* v_responseBodyInstance_3546_, lean_object* v___x_3547_, lean_object* v_fst_3548_, lean_object* v_x_3549_){
_start:
{
if (lean_ptr_tag(v_x_3549_) == 0)
{
lean_object* v_a_3551_; lean_object* v___x_3553_; uint8_t v_isShared_3554_; uint8_t v_isSharedCheck_3559_; 
lean_dec(v_fst_3548_);
lean_dec_ref(v___x_3547_);
lean_dec_ref(v_responseBodyInstance_3546_);
lean_dec_ref(v_h_3545_);
lean_dec_ref(v_inst_3544_);
lean_dec(v___x_3543_);
lean_dec(v_snd_3542_);
lean_dec(v_fst_3540_);
v_a_3551_ = lean_ctor_get(v_x_3549_, 0);
v_isSharedCheck_3559_ = !lean_is_exclusive(v_x_3549_);
if (v_isSharedCheck_3559_ == 0)
{
v___x_3553_ = v_x_3549_;
v_isShared_3554_ = v_isSharedCheck_3559_;
goto v_resetjp_3552_;
}
else
{
lean_inc(v_a_3551_);
lean_dec(v_x_3549_);
v___x_3553_ = lean_box(0);
v_isShared_3554_ = v_isSharedCheck_3559_;
goto v_resetjp_3552_;
}
v_resetjp_3552_:
{
lean_object* v___x_3556_; 
if (v_isShared_3554_ == 0)
{
v___x_3556_ = v___x_3553_;
goto v_reusejp_3555_;
}
else
{
lean_object* v_reuseFailAlloc_3558_; 
v_reuseFailAlloc_3558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3558_, 0, v_a_3551_);
v___x_3556_ = v_reuseFailAlloc_3558_;
goto v_reusejp_3555_;
}
v_reusejp_3555_:
{
lean_object* v___x_3557_; 
v___x_3557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3557_, 0, v___x_3556_);
return v___x_3557_;
}
}
}
else
{
lean_object* v_a_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v_fst_3563_; lean_object* v_snd_3564_; lean_object* v___f_3565_; lean_object* v___f_3566_; lean_object* v___x_3567_; uint8_t v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; 
v_a_3560_ = lean_ctor_get(v_x_3549_, 0);
lean_inc(v_a_3560_);
lean_dec_ref_known(v_x_3549_, 1);
v___x_3561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3561_, 0, v_a_3560_);
lean_inc(v_snd_3542_);
v___x_3562_ = l_Std_Http_Server_Driver_step(v_config_3539_, v_fst_3540_, v_a_3541_, v_snd_3542_, v___x_3561_);
v_fst_3563_ = lean_ctor_get(v___x_3562_, 0);
lean_inc_n(v_fst_3563_, 2);
v_snd_3564_ = lean_ctor_get(v___x_3562_, 1);
lean_inc(v_snd_3564_);
lean_dec_ref(v___x_3562_);
v___f_3565_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_3565_, 0, v_fst_3563_);
lean_inc_ref(v___x_3547_);
lean_inc_ref(v_responseBodyInstance_3546_);
lean_inc_ref(v_h_3545_);
lean_inc_ref(v_inst_3544_);
v___f_3566_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5___boxed), 10, 8);
lean_closure_set(v___f_3566_, 0, v_fst_3563_);
lean_closure_set(v___f_3566_, 1, v___x_3543_);
lean_closure_set(v___f_3566_, 2, v_inst_3544_);
lean_closure_set(v___f_3566_, 3, v_h_3545_);
lean_closure_set(v___f_3566_, 4, v_responseBodyInstance_3546_);
lean_closure_set(v___f_3566_, 5, v___x_3547_);
lean_closure_set(v___f_3566_, 6, v___f_3565_);
lean_closure_set(v___f_3566_, 7, v_snd_3542_);
v___x_3567_ = lean_unsigned_to_nat(0u);
v___x_3568_ = 0;
v___x_3569_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(v_inst_3544_, v_h_3545_, v_responseBodyInstance_3546_, v___x_3547_, v_fst_3548_, v_snd_3564_);
v___x_3570_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3567_, v___x_3568_, v___x_3569_, v___f_3566_);
return v___x_3570_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6___boxed(lean_object* v_config_3571_, lean_object* v_fst_3572_, lean_object* v_a_3573_, lean_object* v_snd_3574_, lean_object* v___x_3575_, lean_object* v_inst_3576_, lean_object* v_h_3577_, lean_object* v_responseBodyInstance_3578_, lean_object* v___x_3579_, lean_object* v_fst_3580_, lean_object* v_x_3581_, lean_object* v___y_3582_){
_start:
{
lean_object* v_res_3583_; 
v_res_3583_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6(v_config_3571_, v_fst_3572_, v_a_3573_, v_snd_3574_, v___x_3575_, v_inst_3576_, v_h_3577_, v_responseBodyInstance_3578_, v___x_3579_, v_fst_3580_, v_x_3581_);
lean_dec(v_a_3573_);
lean_dec_ref(v_config_3571_);
return v_res_3583_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7(lean_object* v_config_3584_, lean_object* v_fst_3585_, lean_object* v_snd_3586_, lean_object* v___x_3587_, lean_object* v_inst_3588_, lean_object* v_h_3589_, lean_object* v_responseBodyInstance_3590_, lean_object* v___x_3591_, lean_object* v_fst_3592_, lean_object* v_x_3593_){
_start:
{
if (lean_ptr_tag(v_x_3593_) == 0)
{
lean_object* v_a_3595_; lean_object* v___x_3597_; uint8_t v_isShared_3598_; uint8_t v_isSharedCheck_3603_; 
lean_dec(v_fst_3592_);
lean_dec_ref(v___x_3591_);
lean_dec_ref(v_responseBodyInstance_3590_);
lean_dec_ref(v_h_3589_);
lean_dec_ref(v_inst_3588_);
lean_dec(v___x_3587_);
lean_dec(v_snd_3586_);
lean_dec(v_fst_3585_);
lean_dec_ref(v_config_3584_);
v_a_3595_ = lean_ctor_get(v_x_3593_, 0);
v_isSharedCheck_3603_ = !lean_is_exclusive(v_x_3593_);
if (v_isSharedCheck_3603_ == 0)
{
v___x_3597_ = v_x_3593_;
v_isShared_3598_ = v_isSharedCheck_3603_;
goto v_resetjp_3596_;
}
else
{
lean_inc(v_a_3595_);
lean_dec(v_x_3593_);
v___x_3597_ = lean_box(0);
v_isShared_3598_ = v_isSharedCheck_3603_;
goto v_resetjp_3596_;
}
v_resetjp_3596_:
{
lean_object* v___x_3600_; 
if (v_isShared_3598_ == 0)
{
v___x_3600_ = v___x_3597_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3602_; 
v_reuseFailAlloc_3602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3602_, 0, v_a_3595_);
v___x_3600_ = v_reuseFailAlloc_3602_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
lean_object* v___x_3601_; 
v___x_3601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3601_, 0, v___x_3600_);
return v___x_3601_;
}
}
}
else
{
lean_object* v_a_3604_; lean_object* v___x_3606_; uint8_t v_isShared_3607_; uint8_t v_isSharedCheck_3624_; 
v_a_3604_ = lean_ctor_get(v_x_3593_, 0);
v_isSharedCheck_3624_ = !lean_is_exclusive(v_x_3593_);
if (v_isSharedCheck_3624_ == 0)
{
v___x_3606_ = v_x_3593_;
v_isShared_3607_ = v_isSharedCheck_3624_;
goto v_resetjp_3605_;
}
else
{
lean_inc(v_a_3604_);
lean_dec(v_x_3593_);
v___x_3606_ = lean_box(0);
v_isShared_3607_ = v_isSharedCheck_3624_;
goto v_resetjp_3605_;
}
v_resetjp_3605_:
{
lean_object* v___f_3608_; lean_object* v___x_3609_; uint8_t v___x_3610_; lean_object* v_val_3612_; lean_object* v___x_3615_; 
v___f_3608_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6___boxed), 12, 10);
lean_closure_set(v___f_3608_, 0, v_config_3584_);
lean_closure_set(v___f_3608_, 1, v_fst_3585_);
lean_closure_set(v___f_3608_, 2, v_a_3604_);
lean_closure_set(v___f_3608_, 3, v_snd_3586_);
lean_closure_set(v___f_3608_, 4, v___x_3587_);
lean_closure_set(v___f_3608_, 5, v_inst_3588_);
lean_closure_set(v___f_3608_, 6, v_h_3589_);
lean_closure_set(v___f_3608_, 7, v_responseBodyInstance_3590_);
lean_closure_set(v___f_3608_, 8, v___x_3591_);
lean_closure_set(v___f_3608_, 9, v_fst_3592_);
v___x_3609_ = lean_unsigned_to_nat(0u);
v___x_3610_ = 0;
v___x_3615_ = lean_get_current_time();
if (lean_ptr_tag(v___x_3615_) == 0)
{
lean_object* v_a_3616_; lean_object* v___x_3618_; 
v_a_3616_ = lean_ctor_get(v___x_3615_, 0);
lean_inc(v_a_3616_);
lean_dec_ref_known(v___x_3615_, 1);
if (v_isShared_3607_ == 0)
{
lean_ctor_set(v___x_3606_, 0, v_a_3616_);
v___x_3618_ = v___x_3606_;
goto v_reusejp_3617_;
}
else
{
lean_object* v_reuseFailAlloc_3619_; 
v_reuseFailAlloc_3619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3619_, 0, v_a_3616_);
v___x_3618_ = v_reuseFailAlloc_3619_;
goto v_reusejp_3617_;
}
v_reusejp_3617_:
{
v_val_3612_ = v___x_3618_;
goto v___jp_3611_;
}
}
else
{
lean_object* v_a_3620_; lean_object* v___x_3622_; 
v_a_3620_ = lean_ctor_get(v___x_3615_, 0);
lean_inc(v_a_3620_);
lean_dec_ref_known(v___x_3615_, 1);
if (v_isShared_3607_ == 0)
{
lean_ctor_set_tag(v___x_3606_, 0);
lean_ctor_set(v___x_3606_, 0, v_a_3620_);
v___x_3622_ = v___x_3606_;
goto v_reusejp_3621_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v_a_3620_);
v___x_3622_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3621_;
}
v_reusejp_3621_:
{
v_val_3612_ = v___x_3622_;
goto v___jp_3611_;
}
}
v___jp_3611_:
{
lean_object* v___x_3613_; lean_object* v___x_3614_; 
v___x_3613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3613_, 0, v_val_3612_);
v___x_3614_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3609_, v___x_3610_, v___x_3613_, v___f_3608_);
return v___x_3614_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7___boxed(lean_object* v_config_3625_, lean_object* v_fst_3626_, lean_object* v_snd_3627_, lean_object* v___x_3628_, lean_object* v_inst_3629_, lean_object* v_h_3630_, lean_object* v_responseBodyInstance_3631_, lean_object* v___x_3632_, lean_object* v_fst_3633_, lean_object* v_x_3634_, lean_object* v___y_3635_){
_start:
{
lean_object* v_res_3636_; 
v_res_3636_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7(v_config_3625_, v_fst_3626_, v_snd_3627_, v___x_3628_, v_inst_3629_, v_h_3630_, v_responseBodyInstance_3631_, v___x_3632_, v_fst_3633_, v_x_3634_);
return v_res_3636_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8(lean_object* v_config_3637_, lean_object* v___x_3638_, lean_object* v_inst_3639_, lean_object* v_h_3640_, lean_object* v_responseBodyInstance_3641_, lean_object* v___x_3642_, lean_object* v_x_3643_, lean_object* v_____s_3644_){
_start:
{
lean_object* v_snd_3646_; lean_object* v_fst_3647_; lean_object* v_fst_3648_; lean_object* v_snd_3649_; lean_object* v___f_3650_; lean_object* v___x_3651_; uint8_t v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; 
v_snd_3646_ = lean_ctor_get(v_____s_3644_, 1);
lean_inc(v_snd_3646_);
v_fst_3647_ = lean_ctor_get(v_____s_3644_, 0);
lean_inc(v_fst_3647_);
lean_dec_ref(v_____s_3644_);
v_fst_3648_ = lean_ctor_get(v_snd_3646_, 0);
lean_inc(v_fst_3648_);
v_snd_3649_ = lean_ctor_get(v_snd_3646_, 1);
lean_inc(v_snd_3649_);
lean_dec(v_snd_3646_);
v___f_3650_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7___boxed), 11, 9);
lean_closure_set(v___f_3650_, 0, v_config_3637_);
lean_closure_set(v___f_3650_, 1, v_fst_3648_);
lean_closure_set(v___f_3650_, 2, v_snd_3649_);
lean_closure_set(v___f_3650_, 3, v___x_3638_);
lean_closure_set(v___f_3650_, 4, v_inst_3639_);
lean_closure_set(v___f_3650_, 5, v_h_3640_);
lean_closure_set(v___f_3650_, 6, v_responseBodyInstance_3641_);
lean_closure_set(v___f_3650_, 7, v___x_3642_);
lean_closure_set(v___f_3650_, 8, v_fst_3647_);
v___x_3651_ = lean_unsigned_to_nat(0u);
v___x_3652_ = 0;
v___x_3653_ = lean_io_mono_ms_now();
v___x_3654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3654_, 0, v___x_3653_);
v___x_3655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3655_, 0, v___x_3654_);
v___x_3656_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3651_, v___x_3652_, v___x_3655_, v___f_3650_);
return v___x_3656_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8___boxed(lean_object* v_config_3657_, lean_object* v___x_3658_, lean_object* v_inst_3659_, lean_object* v_h_3660_, lean_object* v_responseBodyInstance_3661_, lean_object* v___x_3662_, lean_object* v_x_3663_, lean_object* v_____s_3664_, lean_object* v___y_3665_){
_start:
{
lean_object* v_res_3666_; 
v_res_3666_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8(v_config_3657_, v___x_3658_, v_inst_3659_, v_h_3660_, v_responseBodyInstance_3661_, v___x_3662_, v_x_3663_, v_____s_3664_);
return v_res_3666_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10(lean_object* v___f_3667_, lean_object* v___x_3668_){
_start:
{
lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___f_3672_; lean_object* v___x_3673_; 
v___x_3670_ = lean_unsigned_to_nat(0u);
v___x_3671_ = lean_box(0);
v___f_3672_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__0));
v___x_3673_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3672_, v___f_3667_, v___x_3670_, v___x_3671_, v___x_3668_);
return v___x_3673_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10___boxed(lean_object* v___f_3674_, lean_object* v___x_3675_, lean_object* v___y_3676_){
_start:
{
lean_object* v_res_3677_; 
v_res_3677_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10(v___f_3674_, v___x_3675_);
return v_res_3677_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9(lean_object* v___f_3678_, lean_object* v_close_3679_, lean_object* v_socket_3680_, lean_object* v_x_3681_){
_start:
{
lean_object* v___x_3683_; uint8_t v___x_3684_; lean_object* v_val_3686_; lean_object* v___x_3689_; 
v___x_3683_ = lean_unsigned_to_nat(0u);
v___x_3684_ = 0;
v___x_3689_ = lean_apply_2(v_close_3679_, v_socket_3680_, lean_box(0));
if (lean_ptr_tag(v___x_3689_) == 0)
{
lean_object* v_a_3690_; lean_object* v___x_3692_; uint8_t v_isShared_3693_; uint8_t v_isSharedCheck_3697_; 
v_a_3690_ = lean_ctor_get(v___x_3689_, 0);
v_isSharedCheck_3697_ = !lean_is_exclusive(v___x_3689_);
if (v_isSharedCheck_3697_ == 0)
{
v___x_3692_ = v___x_3689_;
v_isShared_3693_ = v_isSharedCheck_3697_;
goto v_resetjp_3691_;
}
else
{
lean_inc(v_a_3690_);
lean_dec(v___x_3689_);
v___x_3692_ = lean_box(0);
v_isShared_3693_ = v_isSharedCheck_3697_;
goto v_resetjp_3691_;
}
v_resetjp_3691_:
{
lean_object* v___x_3695_; 
if (v_isShared_3693_ == 0)
{
lean_ctor_set_tag(v___x_3692_, 1);
v___x_3695_ = v___x_3692_;
goto v_reusejp_3694_;
}
else
{
lean_object* v_reuseFailAlloc_3696_; 
v_reuseFailAlloc_3696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3696_, 0, v_a_3690_);
v___x_3695_ = v_reuseFailAlloc_3696_;
goto v_reusejp_3694_;
}
v_reusejp_3694_:
{
v_val_3686_ = v___x_3695_;
goto v___jp_3685_;
}
}
}
else
{
lean_object* v_a_3698_; lean_object* v___x_3700_; uint8_t v_isShared_3701_; uint8_t v_isSharedCheck_3705_; 
v_a_3698_ = lean_ctor_get(v___x_3689_, 0);
v_isSharedCheck_3705_ = !lean_is_exclusive(v___x_3689_);
if (v_isSharedCheck_3705_ == 0)
{
v___x_3700_ = v___x_3689_;
v_isShared_3701_ = v_isSharedCheck_3705_;
goto v_resetjp_3699_;
}
else
{
lean_inc(v_a_3698_);
lean_dec(v___x_3689_);
v___x_3700_ = lean_box(0);
v_isShared_3701_ = v_isSharedCheck_3705_;
goto v_resetjp_3699_;
}
v_resetjp_3699_:
{
lean_object* v___x_3703_; 
if (v_isShared_3701_ == 0)
{
lean_ctor_set_tag(v___x_3700_, 0);
v___x_3703_ = v___x_3700_;
goto v_reusejp_3702_;
}
else
{
lean_object* v_reuseFailAlloc_3704_; 
v_reuseFailAlloc_3704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3704_, 0, v_a_3698_);
v___x_3703_ = v_reuseFailAlloc_3704_;
goto v_reusejp_3702_;
}
v_reusejp_3702_:
{
v_val_3686_ = v___x_3703_;
goto v___jp_3685_;
}
}
}
v___jp_3685_:
{
lean_object* v___x_3687_; lean_object* v___x_3688_; 
v___x_3687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3687_, 0, v_val_3686_);
v___x_3688_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3683_, v___x_3684_, v___x_3687_, v___f_3678_);
return v___x_3688_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9___boxed(lean_object* v___f_3706_, lean_object* v_close_3707_, lean_object* v_socket_3708_, lean_object* v_x_3709_, lean_object* v___y_3710_){
_start:
{
lean_object* v_res_3711_; 
v_res_3711_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9(v___f_3706_, v_close_3707_, v_socket_3708_, v_x_3709_);
lean_dec(v_x_3709_);
return v_res_3711_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11(lean_object* v_inst_3712_, lean_object* v_a_3713_, lean_object* v_machine_3714_, lean_object* v_config_3715_, lean_object* v_h_3716_, lean_object* v_responseBodyInstance_3717_, lean_object* v___x_3718_, lean_object* v___f_3719_, lean_object* v___f_3720_, lean_object* v_socket_3721_, lean_object* v___f_3722_, lean_object* v___f_3723_, lean_object* v_x_3724_){
_start:
{
if (lean_ptr_tag(v_x_3724_) == 0)
{
lean_object* v_a_3726_; lean_object* v___x_3728_; uint8_t v_isShared_3729_; uint8_t v_isSharedCheck_3734_; 
lean_dec_ref(v___f_3723_);
lean_dec_ref(v___f_3722_);
lean_dec(v_socket_3721_);
lean_dec_ref(v___f_3720_);
lean_dec_ref(v___f_3719_);
lean_dec_ref(v___x_3718_);
lean_dec_ref(v_responseBodyInstance_3717_);
lean_dec_ref(v_h_3716_);
lean_dec_ref(v_config_3715_);
lean_dec_ref(v_machine_3714_);
lean_dec_ref(v_a_3713_);
lean_dec_ref(v_inst_3712_);
v_a_3726_ = lean_ctor_get(v_x_3724_, 0);
v_isSharedCheck_3734_ = !lean_is_exclusive(v_x_3724_);
if (v_isSharedCheck_3734_ == 0)
{
v___x_3728_ = v_x_3724_;
v_isShared_3729_ = v_isSharedCheck_3734_;
goto v_resetjp_3727_;
}
else
{
lean_inc(v_a_3726_);
lean_dec(v_x_3724_);
v___x_3728_ = lean_box(0);
v_isShared_3729_ = v_isSharedCheck_3734_;
goto v_resetjp_3727_;
}
v_resetjp_3727_:
{
lean_object* v___x_3731_; 
if (v_isShared_3729_ == 0)
{
v___x_3731_ = v___x_3728_;
goto v_reusejp_3730_;
}
else
{
lean_object* v_reuseFailAlloc_3733_; 
v_reuseFailAlloc_3733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3733_, 0, v_a_3726_);
v___x_3731_ = v_reuseFailAlloc_3733_;
goto v_reusejp_3730_;
}
v_reusejp_3730_:
{
lean_object* v___x_3732_; 
v___x_3732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3732_, 0, v___x_3731_);
return v___x_3732_;
}
}
}
else
{
lean_object* v_a_3735_; lean_object* v_close_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___f_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___f_3744_; lean_object* v___x_3745_; lean_object* v___f_3746_; lean_object* v___x_3747_; uint8_t v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___y_3752_; 
v_a_3735_ = lean_ctor_get(v_x_3724_, 0);
lean_inc(v_a_3735_);
lean_dec_ref_known(v_x_3724_, 1);
v_close_3736_ = lean_ctor_get(v_inst_3712_, 3);
lean_inc_ref(v_close_3736_);
v___x_3737_ = lean_box(0);
v___x_3738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3738_, 0, v_a_3713_);
lean_ctor_set(v___x_3738_, 1, v_a_3735_);
lean_ctor_set(v___x_3738_, 2, v___x_3737_);
lean_ctor_set(v___x_3738_, 3, v___x_3737_);
lean_ctor_set(v___x_3738_, 4, v___x_3737_);
v___x_3739_ = l_Std_Http_Server_Driver_init(v_machine_3714_);
v___x_3740_ = lean_box(0);
v___f_3741_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8___boxed), 9, 6);
lean_closure_set(v___f_3741_, 0, v_config_3715_);
lean_closure_set(v___f_3741_, 1, v___x_3740_);
lean_closure_set(v___f_3741_, 2, v_inst_3712_);
lean_closure_set(v___f_3741_, 3, v_h_3716_);
lean_closure_set(v___f_3741_, 4, v_responseBodyInstance_3717_);
lean_closure_set(v___f_3741_, 5, v___x_3718_);
v___x_3742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3742_, 0, v___x_3739_);
lean_ctor_set(v___x_3742_, 1, v___x_3740_);
v___x_3743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3743_, 0, v___x_3738_);
lean_ctor_set(v___x_3743_, 1, v___x_3742_);
v___f_3744_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10___boxed), 3, 2);
lean_closure_set(v___f_3744_, 0, v___f_3741_);
lean_closure_set(v___f_3744_, 1, v___x_3743_);
v___x_3745_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_3745_, 0, lean_box(0));
lean_closure_set(v___x_3745_, 1, lean_box(0));
lean_closure_set(v___x_3745_, 2, lean_box(0));
lean_closure_set(v___x_3745_, 3, v___f_3744_);
lean_closure_set(v___x_3745_, 4, v___f_3719_);
v___f_3746_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9___boxed), 5, 3);
lean_closure_set(v___f_3746_, 0, v___f_3720_);
lean_closure_set(v___f_3746_, 1, v_close_3736_);
lean_closure_set(v___f_3746_, 2, v_socket_3721_);
v___x_3747_ = lean_unsigned_to_nat(0u);
v___x_3748_ = 0;
v___x_3749_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_3749_, 0, lean_box(0));
lean_closure_set(v___x_3749_, 1, lean_box(0));
lean_closure_set(v___x_3749_, 2, lean_box(0));
lean_closure_set(v___x_3749_, 3, v___f_3722_);
v___x_3750_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_3745_, v___f_3746_, v___x_3747_, v___x_3748_);
if (lean_ptr_tag(v___x_3750_) == 0)
{
lean_object* v_a_3755_; 
lean_dec_ref(v___x_3749_);
v_a_3755_ = lean_ctor_get(v___x_3750_, 0);
lean_inc(v_a_3755_);
lean_dec_ref_known(v___x_3750_, 1);
if (lean_obj_tag(v_a_3755_) == 0)
{
lean_object* v_a_3756_; lean_object* v___x_3758_; uint8_t v_isShared_3759_; uint8_t v_isSharedCheck_3763_; 
v_a_3756_ = lean_ctor_get(v_a_3755_, 0);
v_isSharedCheck_3763_ = !lean_is_exclusive(v_a_3755_);
if (v_isSharedCheck_3763_ == 0)
{
v___x_3758_ = v_a_3755_;
v_isShared_3759_ = v_isSharedCheck_3763_;
goto v_resetjp_3757_;
}
else
{
lean_inc(v_a_3756_);
lean_dec(v_a_3755_);
v___x_3758_ = lean_box(0);
v_isShared_3759_ = v_isSharedCheck_3763_;
goto v_resetjp_3757_;
}
v_resetjp_3757_:
{
lean_object* v___x_3761_; 
if (v_isShared_3759_ == 0)
{
v___x_3761_ = v___x_3758_;
goto v_reusejp_3760_;
}
else
{
lean_object* v_reuseFailAlloc_3762_; 
v_reuseFailAlloc_3762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3762_, 0, v_a_3756_);
v___x_3761_ = v_reuseFailAlloc_3762_;
goto v_reusejp_3760_;
}
v_reusejp_3760_:
{
v___y_3752_ = v___x_3761_;
goto v___jp_3751_;
}
}
}
else
{
lean_object* v_a_3764_; lean_object* v___x_3766_; uint8_t v_isShared_3767_; uint8_t v_isSharedCheck_3772_; 
v_a_3764_ = lean_ctor_get(v_a_3755_, 0);
v_isSharedCheck_3772_ = !lean_is_exclusive(v_a_3755_);
if (v_isSharedCheck_3772_ == 0)
{
v___x_3766_ = v_a_3755_;
v_isShared_3767_ = v_isSharedCheck_3772_;
goto v_resetjp_3765_;
}
else
{
lean_inc(v_a_3764_);
lean_dec(v_a_3755_);
v___x_3766_ = lean_box(0);
v_isShared_3767_ = v_isSharedCheck_3772_;
goto v_resetjp_3765_;
}
v_resetjp_3765_:
{
lean_object* v_fst_3768_; lean_object* v___x_3770_; 
v_fst_3768_ = lean_ctor_get(v_a_3764_, 0);
lean_inc(v_fst_3768_);
lean_dec(v_a_3764_);
if (v_isShared_3767_ == 0)
{
lean_ctor_set(v___x_3766_, 0, v_fst_3768_);
v___x_3770_ = v___x_3766_;
goto v_reusejp_3769_;
}
else
{
lean_object* v_reuseFailAlloc_3771_; 
v_reuseFailAlloc_3771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3771_, 0, v_fst_3768_);
v___x_3770_ = v_reuseFailAlloc_3771_;
goto v_reusejp_3769_;
}
v_reusejp_3769_:
{
v___y_3752_ = v___x_3770_;
goto v___jp_3751_;
}
}
}
}
else
{
lean_object* v_a_3773_; lean_object* v___x_3775_; uint8_t v_isShared_3776_; uint8_t v_isSharedCheck_3782_; 
v_a_3773_ = lean_ctor_get(v___x_3750_, 0);
v_isSharedCheck_3782_ = !lean_is_exclusive(v___x_3750_);
if (v_isSharedCheck_3782_ == 0)
{
v___x_3775_ = v___x_3750_;
v_isShared_3776_ = v_isSharedCheck_3782_;
goto v_resetjp_3774_;
}
else
{
lean_inc(v_a_3773_);
lean_dec(v___x_3750_);
v___x_3775_ = lean_box(0);
v_isShared_3776_ = v_isSharedCheck_3782_;
goto v_resetjp_3774_;
}
v_resetjp_3774_:
{
lean_object* v___x_3777_; lean_object* v___x_3779_; 
v___x_3777_ = lean_task_map(v___x_3749_, v_a_3773_, v___x_3747_, v___x_3748_);
if (v_isShared_3776_ == 0)
{
lean_ctor_set(v___x_3775_, 0, v___x_3777_);
v___x_3779_ = v___x_3775_;
goto v_reusejp_3778_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v___x_3777_);
v___x_3779_ = v_reuseFailAlloc_3781_;
goto v_reusejp_3778_;
}
v_reusejp_3778_:
{
lean_object* v___x_3780_; 
v___x_3780_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3747_, v___x_3748_, v___x_3779_, v___f_3723_);
return v___x_3780_;
}
}
}
v___jp_3751_:
{
lean_object* v___x_3753_; lean_object* v___x_3754_; 
v___x_3753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3753_, 0, v___y_3752_);
v___x_3754_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3747_, v___x_3748_, v___x_3753_, v___f_3723_);
return v___x_3754_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11___boxed(lean_object* v_inst_3783_, lean_object* v_a_3784_, lean_object* v_machine_3785_, lean_object* v_config_3786_, lean_object* v_h_3787_, lean_object* v_responseBodyInstance_3788_, lean_object* v___x_3789_, lean_object* v___f_3790_, lean_object* v___f_3791_, lean_object* v_socket_3792_, lean_object* v___f_3793_, lean_object* v___f_3794_, lean_object* v_x_3795_, lean_object* v___y_3796_){
_start:
{
lean_object* v_res_3797_; 
v_res_3797_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11(v_inst_3783_, v_a_3784_, v_machine_3785_, v_config_3786_, v_h_3787_, v_responseBodyInstance_3788_, v___x_3789_, v___f_3790_, v___f_3791_, v_socket_3792_, v___f_3793_, v___f_3794_, v_x_3795_);
return v_res_3797_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12(lean_object* v_inst_3798_, lean_object* v_machine_3799_, lean_object* v_config_3800_, lean_object* v_h_3801_, lean_object* v_responseBodyInstance_3802_, lean_object* v___x_3803_, lean_object* v___f_3804_, lean_object* v___f_3805_, lean_object* v_socket_3806_, lean_object* v___f_3807_, lean_object* v___f_3808_, lean_object* v___x_3809_, lean_object* v_x_3810_){
_start:
{
if (lean_ptr_tag(v_x_3810_) == 0)
{
lean_object* v_a_3812_; lean_object* v___x_3814_; uint8_t v_isShared_3815_; uint8_t v_isSharedCheck_3820_; 
lean_dec(v___x_3809_);
lean_dec_ref(v___f_3808_);
lean_dec_ref(v___f_3807_);
lean_dec(v_socket_3806_);
lean_dec_ref(v___f_3805_);
lean_dec_ref(v___f_3804_);
lean_dec_ref(v___x_3803_);
lean_dec_ref(v_responseBodyInstance_3802_);
lean_dec_ref(v_h_3801_);
lean_dec_ref(v_config_3800_);
lean_dec_ref(v_machine_3799_);
lean_dec_ref(v_inst_3798_);
v_a_3812_ = lean_ctor_get(v_x_3810_, 0);
v_isSharedCheck_3820_ = !lean_is_exclusive(v_x_3810_);
if (v_isSharedCheck_3820_ == 0)
{
v___x_3814_ = v_x_3810_;
v_isShared_3815_ = v_isSharedCheck_3820_;
goto v_resetjp_3813_;
}
else
{
lean_inc(v_a_3812_);
lean_dec(v_x_3810_);
v___x_3814_ = lean_box(0);
v_isShared_3815_ = v_isSharedCheck_3820_;
goto v_resetjp_3813_;
}
v_resetjp_3813_:
{
lean_object* v___x_3817_; 
if (v_isShared_3815_ == 0)
{
v___x_3817_ = v___x_3814_;
goto v_reusejp_3816_;
}
else
{
lean_object* v_reuseFailAlloc_3819_; 
v_reuseFailAlloc_3819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3819_, 0, v_a_3812_);
v___x_3817_ = v_reuseFailAlloc_3819_;
goto v_reusejp_3816_;
}
v_reusejp_3816_:
{
lean_object* v___x_3818_; 
v___x_3818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3818_, 0, v___x_3817_);
return v___x_3818_;
}
}
}
else
{
lean_object* v_a_3821_; lean_object* v___x_3823_; uint8_t v_isShared_3824_; uint8_t v_isSharedCheck_3834_; 
v_a_3821_ = lean_ctor_get(v_x_3810_, 0);
v_isSharedCheck_3834_ = !lean_is_exclusive(v_x_3810_);
if (v_isSharedCheck_3834_ == 0)
{
v___x_3823_ = v_x_3810_;
v_isShared_3824_ = v_isSharedCheck_3834_;
goto v_resetjp_3822_;
}
else
{
lean_inc(v_a_3821_);
lean_dec(v_x_3810_);
v___x_3823_ = lean_box(0);
v_isShared_3824_ = v_isSharedCheck_3834_;
goto v_resetjp_3822_;
}
v_resetjp_3822_:
{
lean_object* v___f_3825_; lean_object* v___x_3826_; uint8_t v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3830_; 
v___f_3825_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11___boxed), 14, 12);
lean_closure_set(v___f_3825_, 0, v_inst_3798_);
lean_closure_set(v___f_3825_, 1, v_a_3821_);
lean_closure_set(v___f_3825_, 2, v_machine_3799_);
lean_closure_set(v___f_3825_, 3, v_config_3800_);
lean_closure_set(v___f_3825_, 4, v_h_3801_);
lean_closure_set(v___f_3825_, 5, v_responseBodyInstance_3802_);
lean_closure_set(v___f_3825_, 6, v___x_3803_);
lean_closure_set(v___f_3825_, 7, v___f_3804_);
lean_closure_set(v___f_3825_, 8, v___f_3805_);
lean_closure_set(v___f_3825_, 9, v_socket_3806_);
lean_closure_set(v___f_3825_, 10, v___f_3807_);
lean_closure_set(v___f_3825_, 11, v___f_3808_);
v___x_3826_ = lean_unsigned_to_nat(0u);
v___x_3827_ = 0;
v___x_3828_ = l_Std_CloseableChannel_new___redArg(v___x_3809_);
if (v_isShared_3824_ == 0)
{
lean_ctor_set(v___x_3823_, 0, v___x_3828_);
v___x_3830_ = v___x_3823_;
goto v_reusejp_3829_;
}
else
{
lean_object* v_reuseFailAlloc_3833_; 
v_reuseFailAlloc_3833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3833_, 0, v___x_3828_);
v___x_3830_ = v_reuseFailAlloc_3833_;
goto v_reusejp_3829_;
}
v_reusejp_3829_:
{
lean_object* v___x_3831_; lean_object* v___x_3832_; 
v___x_3831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3831_, 0, v___x_3830_);
v___x_3832_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3826_, v___x_3827_, v___x_3831_, v___f_3825_);
return v___x_3832_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12___boxed(lean_object* v_inst_3835_, lean_object* v_machine_3836_, lean_object* v_config_3837_, lean_object* v_h_3838_, lean_object* v_responseBodyInstance_3839_, lean_object* v___x_3840_, lean_object* v___f_3841_, lean_object* v___f_3842_, lean_object* v_socket_3843_, lean_object* v___f_3844_, lean_object* v___f_3845_, lean_object* v___x_3846_, lean_object* v_x_3847_, lean_object* v___y_3848_){
_start:
{
lean_object* v_res_3849_; 
v_res_3849_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12(v_inst_3835_, v_machine_3836_, v_config_3837_, v_h_3838_, v_responseBodyInstance_3839_, v___x_3840_, v___f_3841_, v___f_3842_, v_socket_3843_, v___f_3844_, v___f_3845_, v___x_3846_, v_x_3847_);
return v_res_3849_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13(lean_object* v_handler_3850_, lean_object* v_config_3851_, lean_object* v_extensions_3852_, lean_object* v_socket_3853_, lean_object* v_serverContext_3854_, lean_object* v_connectionContext_3855_, lean_object* v_wd_3856_, lean_object* v_inst_3857_, lean_object* v_machine_3858_, lean_object* v_h_3859_, lean_object* v_responseBodyInstance_3860_, lean_object* v___f_3861_, lean_object* v___f_3862_, lean_object* v___f_3863_, lean_object* v___x_3864_, lean_object* v_x_3865_){
_start:
{
if (lean_ptr_tag(v_x_3865_) == 0)
{
lean_object* v_a_3867_; lean_object* v___x_3869_; uint8_t v_isShared_3870_; uint8_t v_isSharedCheck_3875_; 
lean_dec(v___x_3864_);
lean_dec_ref(v___f_3863_);
lean_dec_ref(v___f_3862_);
lean_dec_ref(v___f_3861_);
lean_dec_ref(v_responseBodyInstance_3860_);
lean_dec_ref(v_h_3859_);
lean_dec_ref(v_machine_3858_);
lean_dec_ref(v_inst_3857_);
lean_dec_ref(v_wd_3856_);
lean_dec_ref(v_connectionContext_3855_);
lean_dec_ref(v_serverContext_3854_);
lean_dec(v_socket_3853_);
lean_dec(v_extensions_3852_);
lean_dec_ref(v_config_3851_);
lean_dec(v_handler_3850_);
v_a_3867_ = lean_ctor_get(v_x_3865_, 0);
v_isSharedCheck_3875_ = !lean_is_exclusive(v_x_3865_);
if (v_isSharedCheck_3875_ == 0)
{
v___x_3869_ = v_x_3865_;
v_isShared_3870_ = v_isSharedCheck_3875_;
goto v_resetjp_3868_;
}
else
{
lean_inc(v_a_3867_);
lean_dec(v_x_3865_);
v___x_3869_ = lean_box(0);
v_isShared_3870_ = v_isSharedCheck_3875_;
goto v_resetjp_3868_;
}
v_resetjp_3868_:
{
lean_object* v___x_3872_; 
if (v_isShared_3870_ == 0)
{
v___x_3872_ = v___x_3869_;
goto v_reusejp_3871_;
}
else
{
lean_object* v_reuseFailAlloc_3874_; 
v_reuseFailAlloc_3874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3874_, 0, v_a_3867_);
v___x_3872_ = v_reuseFailAlloc_3874_;
goto v_reusejp_3871_;
}
v_reusejp_3871_:
{
lean_object* v___x_3873_; 
v___x_3873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3873_, 0, v___x_3872_);
return v___x_3873_;
}
}
}
else
{
lean_object* v_a_3876_; lean_object* v___f_3877_; lean_object* v___x_3878_; lean_object* v___f_3879_; lean_object* v___x_3880_; uint8_t v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; 
v_a_3876_ = lean_ctor_get(v_x_3865_, 0);
lean_inc_n(v_a_3876_, 2);
lean_dec_ref_known(v_x_3865_, 1);
v___f_3877_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_3877_, 0, v_a_3876_);
lean_inc(v_socket_3853_);
lean_inc_ref(v_config_3851_);
v___x_3878_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3878_, 0, v_handler_3850_);
lean_ctor_set(v___x_3878_, 1, v_config_3851_);
lean_ctor_set(v___x_3878_, 2, v_extensions_3852_);
lean_ctor_set(v___x_3878_, 3, v_socket_3853_);
lean_ctor_set(v___x_3878_, 4, v_a_3876_);
lean_ctor_set(v___x_3878_, 5, v_serverContext_3854_);
lean_ctor_set(v___x_3878_, 6, v_connectionContext_3855_);
lean_ctor_set(v___x_3878_, 7, v_wd_3856_);
v___f_3879_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12___boxed), 14, 12);
lean_closure_set(v___f_3879_, 0, v_inst_3857_);
lean_closure_set(v___f_3879_, 1, v_machine_3858_);
lean_closure_set(v___f_3879_, 2, v_config_3851_);
lean_closure_set(v___f_3879_, 3, v_h_3859_);
lean_closure_set(v___f_3879_, 4, v_responseBodyInstance_3860_);
lean_closure_set(v___f_3879_, 5, v___x_3878_);
lean_closure_set(v___f_3879_, 6, v___f_3861_);
lean_closure_set(v___f_3879_, 7, v___f_3877_);
lean_closure_set(v___f_3879_, 8, v_socket_3853_);
lean_closure_set(v___f_3879_, 9, v___f_3862_);
lean_closure_set(v___f_3879_, 10, v___f_3863_);
lean_closure_set(v___f_3879_, 11, v___x_3864_);
v___x_3880_ = lean_unsigned_to_nat(0u);
v___x_3881_ = 0;
v___x_3882_ = l_Std_Http_Body_mkStream();
v___x_3883_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3880_, v___x_3881_, v___x_3882_, v___f_3879_);
return v___x_3883_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13___boxed(lean_object** _args){
lean_object* v_handler_3884_ = _args[0];
lean_object* v_config_3885_ = _args[1];
lean_object* v_extensions_3886_ = _args[2];
lean_object* v_socket_3887_ = _args[3];
lean_object* v_serverContext_3888_ = _args[4];
lean_object* v_connectionContext_3889_ = _args[5];
lean_object* v_wd_3890_ = _args[6];
lean_object* v_inst_3891_ = _args[7];
lean_object* v_machine_3892_ = _args[8];
lean_object* v_h_3893_ = _args[9];
lean_object* v_responseBodyInstance_3894_ = _args[10];
lean_object* v___f_3895_ = _args[11];
lean_object* v___f_3896_ = _args[12];
lean_object* v___f_3897_ = _args[13];
lean_object* v___x_3898_ = _args[14];
lean_object* v_x_3899_ = _args[15];
lean_object* v___y_3900_ = _args[16];
_start:
{
lean_object* v_res_3901_; 
v_res_3901_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13(v_handler_3884_, v_config_3885_, v_extensions_3886_, v_socket_3887_, v_serverContext_3888_, v_connectionContext_3889_, v_wd_3890_, v_inst_3891_, v_machine_3892_, v_h_3893_, v_responseBodyInstance_3894_, v___f_3895_, v___f_3896_, v___f_3897_, v___x_3898_, v_x_3899_);
return v_res_3901_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(lean_object* v_inst_3905_, lean_object* v_h_3906_, lean_object* v_connection_3907_, lean_object* v_config_3908_, lean_object* v_serverContext_3909_, lean_object* v_connectionContext_3910_, lean_object* v_wd_3911_, lean_object* v_handler_3912_){
_start:
{
lean_object* v_responseBodyInstance_3914_; lean_object* v_socket_3915_; lean_object* v_machine_3916_; lean_object* v_extensions_3917_; lean_object* v_writeTimeout_3918_; lean_object* v___f_3919_; lean_object* v___f_3920_; lean_object* v___f_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___f_3924_; lean_object* v___x_3925_; uint8_t v___x_3926_; lean_object* v_val_3928_; lean_object* v___y_3931_; uint8_t v___y_3932_; 
v_responseBodyInstance_3914_ = lean_ctor_get(v_h_3906_, 0);
lean_inc_ref(v_responseBodyInstance_3914_);
v_socket_3915_ = lean_ctor_get(v_connection_3907_, 0);
lean_inc_n(v_socket_3915_, 2);
v_machine_3916_ = lean_ctor_get(v_connection_3907_, 1);
lean_inc_ref(v_machine_3916_);
v_extensions_3917_ = lean_ctor_get(v_connection_3907_, 2);
lean_inc(v_extensions_3917_);
lean_dec_ref(v_connection_3907_);
v_writeTimeout_3918_ = lean_ctor_get(v_config_3908_, 7);
v___f_3919_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__0));
v___f_3920_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__1));
v___f_3921_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__2));
v___x_3922_ = l_Int_toNat(v_writeTimeout_3918_);
v___x_3923_ = lean_box(0);
v___f_3924_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13___boxed), 17, 15);
lean_closure_set(v___f_3924_, 0, v_handler_3912_);
lean_closure_set(v___f_3924_, 1, v_config_3908_);
lean_closure_set(v___f_3924_, 2, v_extensions_3917_);
lean_closure_set(v___f_3924_, 3, v_socket_3915_);
lean_closure_set(v___f_3924_, 4, v_serverContext_3909_);
lean_closure_set(v___f_3924_, 5, v_connectionContext_3910_);
lean_closure_set(v___f_3924_, 6, v_wd_3911_);
lean_closure_set(v___f_3924_, 7, v_inst_3905_);
lean_closure_set(v___f_3924_, 8, v_machine_3916_);
lean_closure_set(v___f_3924_, 9, v_h_3906_);
lean_closure_set(v___f_3924_, 10, v_responseBodyInstance_3914_);
lean_closure_set(v___f_3924_, 11, v___f_3921_);
lean_closure_set(v___f_3924_, 12, v___f_3920_);
lean_closure_set(v___f_3924_, 13, v___f_3919_);
lean_closure_set(v___f_3924_, 14, v___x_3923_);
v___x_3925_ = lean_unsigned_to_nat(0u);
v___x_3926_ = 0;
{
struct lean_results_1 _res = l_Std_Http_Internal_Outbox_new___redArg(v_socket_3915_, v___x_3922_, v___x_3923_);
v___y_3931_ = _res.v0;
v___y_3932_ = _res.v1;
}
if (v___y_3932_ == 0)
{
lean_object* v___x_3933_; 
v___x_3933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3933_, 0, v___y_3931_);
v_val_3928_ = v___x_3933_;
goto v___jp_3927_;
}
else
{
lean_object* v___x_3934_; 
v___x_3934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3934_, 0, v___y_3931_);
v_val_3928_ = v___x_3934_;
goto v___jp_3927_;
}
v___jp_3927_:
{
lean_object* v___x_3929_; lean_object* v___x_3930_; 
v___x_3929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3929_, 0, v_val_3928_);
v___x_3930_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3925_, v___x_3926_, v___x_3929_, v___f_3924_);
return v___x_3930_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___boxed(lean_object* v_inst_3935_, lean_object* v_h_3936_, lean_object* v_connection_3937_, lean_object* v_config_3938_, lean_object* v_serverContext_3939_, lean_object* v_connectionContext_3940_, lean_object* v_wd_3941_, lean_object* v_handler_3942_, lean_object* v_a_3943_){
_start:
{
lean_object* v_res_3944_; 
v_res_3944_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(v_inst_3935_, v_h_3936_, v_connection_3937_, v_config_3938_, v_serverContext_3939_, v_connectionContext_3940_, v_wd_3941_, v_handler_3942_);
return v_res_3944_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run(lean_object* v_00_u03b1_3945_, lean_object* v_00_u03c3_3946_, lean_object* v_inst_3947_, lean_object* v_h_3948_, lean_object* v_connection_3949_, lean_object* v_config_3950_, lean_object* v_serverContext_3951_, lean_object* v_connectionContext_3952_, lean_object* v_wd_3953_, lean_object* v_handler_3954_){
_start:
{
lean_object* v___x_3956_; 
v___x_3956_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(v_inst_3947_, v_h_3948_, v_connection_3949_, v_config_3950_, v_serverContext_3951_, v_connectionContext_3952_, v_wd_3953_, v_handler_3954_);
return v___x_3956_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___boxed(lean_object* v_00_u03b1_3957_, lean_object* v_00_u03c3_3958_, lean_object* v_inst_3959_, lean_object* v_h_3960_, lean_object* v_connection_3961_, lean_object* v_config_3962_, lean_object* v_serverContext_3963_, lean_object* v_connectionContext_3964_, lean_object* v_wd_3965_, lean_object* v_handler_3966_, lean_object* v_a_3967_){
_start:
{
lean_object* v_res_3968_; 
v_res_3968_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run(v_00_u03b1_3957_, v_00_u03c3_3958_, v_inst_3959_, v_h_3960_, v_connection_3961_, v_config_3962_, v_serverContext_3963_, v_connectionContext_3964_, v_wd_3965_, v_handler_3966_);
return v_res_3968_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0(lean_object* v_x_3969_){
_start:
{
lean_object* v_fst_3970_; 
v_fst_3970_ = lean_ctor_get(v_x_3969_, 0);
lean_inc(v_fst_3970_);
return v_fst_3970_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0___boxed(lean_object* v_x_3971_){
_start:
{
lean_object* v_res_3972_; 
v_res_3972_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0(v_x_3971_);
lean_dec_ref(v_x_3971_);
return v_res_3972_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1(lean_object* v_a_3973_, lean_object* v___x_3974_, lean_object* v_x_3975_){
_start:
{
lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; 
v___x_3977_ = l_Std_CancellationContext_cancel(v_a_3973_, v___x_3974_);
v___x_3978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3978_, 0, v___x_3977_);
v___x_3979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3979_, 0, v___x_3978_);
return v___x_3979_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1___boxed(lean_object* v_a_3980_, lean_object* v___x_3981_, lean_object* v_x_3982_, lean_object* v___y_3983_){
_start:
{
lean_object* v_res_3984_; 
v_res_3984_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1(v_a_3980_, v___x_3981_, v_x_3982_);
lean_dec(v_x_3982_);
return v_res_3984_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2(lean_object* v_inst_3985_, lean_object* v_inst_3986_, lean_object* v_connection_3987_, lean_object* v_config_3988_, lean_object* v_serverContext_3989_, lean_object* v_a_3990_, lean_object* v_handler_3991_, lean_object* v___f_3992_, lean_object* v_x_3993_){
_start:
{
if (lean_ptr_tag(v_x_3993_) == 0)
{
lean_object* v_a_3995_; lean_object* v___x_3997_; uint8_t v_isShared_3998_; uint8_t v_isSharedCheck_4003_; 
lean_dec_ref(v___f_3992_);
lean_dec(v_handler_3991_);
lean_dec_ref(v_a_3990_);
lean_dec_ref(v_serverContext_3989_);
lean_dec_ref(v_config_3988_);
lean_dec_ref(v_connection_3987_);
lean_dec_ref(v_inst_3986_);
lean_dec_ref(v_inst_3985_);
v_a_3995_ = lean_ctor_get(v_x_3993_, 0);
v_isSharedCheck_4003_ = !lean_is_exclusive(v_x_3993_);
if (v_isSharedCheck_4003_ == 0)
{
v___x_3997_ = v_x_3993_;
v_isShared_3998_ = v_isSharedCheck_4003_;
goto v_resetjp_3996_;
}
else
{
lean_inc(v_a_3995_);
lean_dec(v_x_3993_);
v___x_3997_ = lean_box(0);
v_isShared_3998_ = v_isSharedCheck_4003_;
goto v_resetjp_3996_;
}
v_resetjp_3996_:
{
lean_object* v___x_4000_; 
if (v_isShared_3998_ == 0)
{
v___x_4000_ = v___x_3997_;
goto v_reusejp_3999_;
}
else
{
lean_object* v_reuseFailAlloc_4002_; 
v_reuseFailAlloc_4002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4002_, 0, v_a_3995_);
v___x_4000_ = v_reuseFailAlloc_4002_;
goto v_reusejp_3999_;
}
v_reusejp_3999_:
{
lean_object* v___x_4001_; 
v___x_4001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4001_, 0, v___x_4000_);
return v___x_4001_;
}
}
}
else
{
lean_object* v_a_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___f_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; uint8_t v___x_4010_; lean_object* v___x_4011_; lean_object* v___y_4013_; 
v_a_4004_ = lean_ctor_get(v_x_3993_, 0);
lean_inc(v_a_4004_);
lean_dec_ref_known(v_x_3993_, 1);
lean_inc_ref(v_a_3990_);
v___x_4005_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___boxed), 11, 10);
lean_closure_set(v___x_4005_, 0, lean_box(0));
lean_closure_set(v___x_4005_, 1, lean_box(0));
lean_closure_set(v___x_4005_, 2, v_inst_3985_);
lean_closure_set(v___x_4005_, 3, v_inst_3986_);
lean_closure_set(v___x_4005_, 4, v_connection_3987_);
lean_closure_set(v___x_4005_, 5, v_config_3988_);
lean_closure_set(v___x_4005_, 6, v_serverContext_3989_);
lean_closure_set(v___x_4005_, 7, v_a_3990_);
lean_closure_set(v___x_4005_, 8, v_a_4004_);
lean_closure_set(v___x_4005_, 9, v_handler_3991_);
v___x_4006_ = lean_box(2);
v___f_4007_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4007_, 0, v_a_3990_);
lean_closure_set(v___f_4007_, 1, v___x_4006_);
v___x_4008_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_4008_, 0, lean_box(0));
lean_closure_set(v___x_4008_, 1, lean_box(0));
lean_closure_set(v___x_4008_, 2, lean_box(0));
lean_closure_set(v___x_4008_, 3, v___f_3992_);
v___x_4009_ = lean_unsigned_to_nat(0u);
v___x_4010_ = 0;
v___x_4011_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_4005_, v___f_4007_, v___x_4009_, v___x_4010_);
if (lean_ptr_tag(v___x_4011_) == 0)
{
lean_object* v_a_4015_; 
lean_dec_ref(v___x_4008_);
v_a_4015_ = lean_ctor_get(v___x_4011_, 0);
lean_inc(v_a_4015_);
lean_dec_ref_known(v___x_4011_, 1);
if (lean_obj_tag(v_a_4015_) == 0)
{
lean_object* v_a_4016_; lean_object* v___x_4018_; uint8_t v_isShared_4019_; uint8_t v_isSharedCheck_4023_; 
v_a_4016_ = lean_ctor_get(v_a_4015_, 0);
v_isSharedCheck_4023_ = !lean_is_exclusive(v_a_4015_);
if (v_isSharedCheck_4023_ == 0)
{
v___x_4018_ = v_a_4015_;
v_isShared_4019_ = v_isSharedCheck_4023_;
goto v_resetjp_4017_;
}
else
{
lean_inc(v_a_4016_);
lean_dec(v_a_4015_);
v___x_4018_ = lean_box(0);
v_isShared_4019_ = v_isSharedCheck_4023_;
goto v_resetjp_4017_;
}
v_resetjp_4017_:
{
lean_object* v___x_4021_; 
if (v_isShared_4019_ == 0)
{
v___x_4021_ = v___x_4018_;
goto v_reusejp_4020_;
}
else
{
lean_object* v_reuseFailAlloc_4022_; 
v_reuseFailAlloc_4022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4022_, 0, v_a_4016_);
v___x_4021_ = v_reuseFailAlloc_4022_;
goto v_reusejp_4020_;
}
v_reusejp_4020_:
{
v___y_4013_ = v___x_4021_;
goto v___jp_4012_;
}
}
}
else
{
lean_object* v_a_4024_; lean_object* v___x_4026_; uint8_t v_isShared_4027_; uint8_t v_isSharedCheck_4032_; 
v_a_4024_ = lean_ctor_get(v_a_4015_, 0);
v_isSharedCheck_4032_ = !lean_is_exclusive(v_a_4015_);
if (v_isSharedCheck_4032_ == 0)
{
v___x_4026_ = v_a_4015_;
v_isShared_4027_ = v_isSharedCheck_4032_;
goto v_resetjp_4025_;
}
else
{
lean_inc(v_a_4024_);
lean_dec(v_a_4015_);
v___x_4026_ = lean_box(0);
v_isShared_4027_ = v_isSharedCheck_4032_;
goto v_resetjp_4025_;
}
v_resetjp_4025_:
{
lean_object* v_fst_4028_; lean_object* v___x_4030_; 
v_fst_4028_ = lean_ctor_get(v_a_4024_, 0);
lean_inc(v_fst_4028_);
lean_dec(v_a_4024_);
if (v_isShared_4027_ == 0)
{
lean_ctor_set(v___x_4026_, 0, v_fst_4028_);
v___x_4030_ = v___x_4026_;
goto v_reusejp_4029_;
}
else
{
lean_object* v_reuseFailAlloc_4031_; 
v_reuseFailAlloc_4031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4031_, 0, v_fst_4028_);
v___x_4030_ = v_reuseFailAlloc_4031_;
goto v_reusejp_4029_;
}
v_reusejp_4029_:
{
v___y_4013_ = v___x_4030_;
goto v___jp_4012_;
}
}
}
}
else
{
lean_object* v_a_4033_; lean_object* v___x_4035_; uint8_t v_isShared_4036_; uint8_t v_isSharedCheck_4041_; 
v_a_4033_ = lean_ctor_get(v___x_4011_, 0);
v_isSharedCheck_4041_ = !lean_is_exclusive(v___x_4011_);
if (v_isSharedCheck_4041_ == 0)
{
v___x_4035_ = v___x_4011_;
v_isShared_4036_ = v_isSharedCheck_4041_;
goto v_resetjp_4034_;
}
else
{
lean_inc(v_a_4033_);
lean_dec(v___x_4011_);
v___x_4035_ = lean_box(0);
v_isShared_4036_ = v_isSharedCheck_4041_;
goto v_resetjp_4034_;
}
v_resetjp_4034_:
{
lean_object* v___x_4037_; lean_object* v___x_4039_; 
v___x_4037_ = lean_task_map(v___x_4008_, v_a_4033_, v___x_4009_, v___x_4010_);
if (v_isShared_4036_ == 0)
{
lean_ctor_set(v___x_4035_, 0, v___x_4037_);
v___x_4039_ = v___x_4035_;
goto v_reusejp_4038_;
}
else
{
lean_object* v_reuseFailAlloc_4040_; 
v_reuseFailAlloc_4040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4040_, 0, v___x_4037_);
v___x_4039_ = v_reuseFailAlloc_4040_;
goto v_reusejp_4038_;
}
v_reusejp_4038_:
{
return v___x_4039_;
}
}
}
v___jp_4012_:
{
lean_object* v___x_4014_; 
v___x_4014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4014_, 0, v___y_4013_);
return v___x_4014_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2___boxed(lean_object* v_inst_4042_, lean_object* v_inst_4043_, lean_object* v_connection_4044_, lean_object* v_config_4045_, lean_object* v_serverContext_4046_, lean_object* v_a_4047_, lean_object* v_handler_4048_, lean_object* v___f_4049_, lean_object* v_x_4050_, lean_object* v___y_4051_){
_start:
{
lean_object* v_res_4052_; 
v_res_4052_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2(v_inst_4042_, v_inst_4043_, v_connection_4044_, v_config_4045_, v_serverContext_4046_, v_a_4047_, v_handler_4048_, v___f_4049_, v_x_4050_);
return v_res_4052_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3(lean_object* v_inst_4053_, lean_object* v_inst_4054_, lean_object* v_connection_4055_, lean_object* v_config_4056_, lean_object* v_serverContext_4057_, lean_object* v_handler_4058_, lean_object* v___f_4059_, lean_object* v_x_4060_){
_start:
{
if (lean_ptr_tag(v_x_4060_) == 0)
{
lean_object* v_a_4062_; lean_object* v___x_4064_; uint8_t v_isShared_4065_; uint8_t v_isSharedCheck_4070_; 
lean_dec_ref(v___f_4059_);
lean_dec(v_handler_4058_);
lean_dec_ref(v_serverContext_4057_);
lean_dec_ref(v_config_4056_);
lean_dec_ref(v_connection_4055_);
lean_dec_ref(v_inst_4054_);
lean_dec_ref(v_inst_4053_);
v_a_4062_ = lean_ctor_get(v_x_4060_, 0);
v_isSharedCheck_4070_ = !lean_is_exclusive(v_x_4060_);
if (v_isSharedCheck_4070_ == 0)
{
v___x_4064_ = v_x_4060_;
v_isShared_4065_ = v_isSharedCheck_4070_;
goto v_resetjp_4063_;
}
else
{
lean_inc(v_a_4062_);
lean_dec(v_x_4060_);
v___x_4064_ = lean_box(0);
v_isShared_4065_ = v_isSharedCheck_4070_;
goto v_resetjp_4063_;
}
v_resetjp_4063_:
{
lean_object* v___x_4067_; 
if (v_isShared_4065_ == 0)
{
v___x_4067_ = v___x_4064_;
goto v_reusejp_4066_;
}
else
{
lean_object* v_reuseFailAlloc_4069_; 
v_reuseFailAlloc_4069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4069_, 0, v_a_4062_);
v___x_4067_ = v_reuseFailAlloc_4069_;
goto v_reusejp_4066_;
}
v_reusejp_4066_:
{
lean_object* v___x_4068_; 
v___x_4068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4068_, 0, v___x_4067_);
return v___x_4068_;
}
}
}
else
{
lean_object* v_a_4071_; lean_object* v___x_4073_; uint8_t v_isShared_4074_; uint8_t v_isSharedCheck_4090_; 
v_a_4071_ = lean_ctor_get(v_x_4060_, 0);
v_isSharedCheck_4090_ = !lean_is_exclusive(v_x_4060_);
if (v_isSharedCheck_4090_ == 0)
{
v___x_4073_ = v_x_4060_;
v_isShared_4074_ = v_isSharedCheck_4090_;
goto v_resetjp_4072_;
}
else
{
lean_inc(v_a_4071_);
lean_dec(v_x_4060_);
v___x_4073_ = lean_box(0);
v_isShared_4074_ = v_isSharedCheck_4090_;
goto v_resetjp_4072_;
}
v_resetjp_4072_:
{
lean_object* v___f_4075_; lean_object* v___x_4076_; uint8_t v___x_4077_; lean_object* v_val_4079_; lean_object* v___y_4082_; uint8_t v___y_4083_; 
lean_inc(v_a_4071_);
v___f_4075_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2___boxed), 10, 8);
lean_closure_set(v___f_4075_, 0, v_inst_4053_);
lean_closure_set(v___f_4075_, 1, v_inst_4054_);
lean_closure_set(v___f_4075_, 2, v_connection_4055_);
lean_closure_set(v___f_4075_, 3, v_config_4056_);
lean_closure_set(v___f_4075_, 4, v_serverContext_4057_);
lean_closure_set(v___f_4075_, 5, v_a_4071_);
lean_closure_set(v___f_4075_, 6, v_handler_4058_);
lean_closure_set(v___f_4075_, 7, v___f_4059_);
v___x_4076_ = lean_unsigned_to_nat(0u);
v___x_4077_ = 0;
{
struct lean_results_1 _res = l_Std_Async_Watchdog_new(v_a_4071_);
v___y_4082_ = _res.v0;
v___y_4083_ = _res.v1;
}
if (v___y_4083_ == 0)
{
lean_object* v___x_4085_; 
if (v_isShared_4074_ == 0)
{
lean_ctor_set(v___x_4073_, 0, v___y_4082_);
v___x_4085_ = v___x_4073_;
goto v_reusejp_4084_;
}
else
{
lean_object* v_reuseFailAlloc_4086_; 
v_reuseFailAlloc_4086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4086_, 0, v___y_4082_);
v___x_4085_ = v_reuseFailAlloc_4086_;
goto v_reusejp_4084_;
}
v_reusejp_4084_:
{
v_val_4079_ = v___x_4085_;
goto v___jp_4078_;
}
}
else
{
lean_object* v___x_4088_; 
if (v_isShared_4074_ == 0)
{
lean_ctor_set_tag(v___x_4073_, 0);
lean_ctor_set(v___x_4073_, 0, v___y_4082_);
v___x_4088_ = v___x_4073_;
goto v_reusejp_4087_;
}
else
{
lean_object* v_reuseFailAlloc_4089_; 
v_reuseFailAlloc_4089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4089_, 0, v___y_4082_);
v___x_4088_ = v_reuseFailAlloc_4089_;
goto v_reusejp_4087_;
}
v_reusejp_4087_:
{
v_val_4079_ = v___x_4088_;
goto v___jp_4078_;
}
}
v___jp_4078_:
{
lean_object* v___x_4080_; lean_object* v___x_4081_; 
v___x_4080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4080_, 0, v_val_4079_);
v___x_4081_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4076_, v___x_4077_, v___x_4080_, v___f_4075_);
return v___x_4081_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3___boxed(lean_object* v_inst_4091_, lean_object* v_inst_4092_, lean_object* v_connection_4093_, lean_object* v_config_4094_, lean_object* v_serverContext_4095_, lean_object* v_handler_4096_, lean_object* v___f_4097_, lean_object* v_x_4098_, lean_object* v___y_4099_){
_start:
{
lean_object* v_res_4100_; 
v_res_4100_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3(v_inst_4091_, v_inst_4092_, v_connection_4093_, v_config_4094_, v_serverContext_4095_, v_handler_4096_, v___f_4097_, v_x_4098_);
return v_res_4100_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(lean_object* v_inst_4102_, lean_object* v_inst_4103_, lean_object* v_connection_4104_, lean_object* v_config_4105_, lean_object* v_serverContext_4106_, lean_object* v_handler_4107_){
_start:
{
lean_object* v___f_4109_; lean_object* v___f_4110_; lean_object* v___x_4111_; uint8_t v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; 
v___f_4109_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___closed__0));
lean_inc_ref(v_serverContext_4106_);
v___f_4110_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3___boxed), 9, 7);
lean_closure_set(v___f_4110_, 0, v_inst_4102_);
lean_closure_set(v___f_4110_, 1, v_inst_4103_);
lean_closure_set(v___f_4110_, 2, v_connection_4104_);
lean_closure_set(v___f_4110_, 3, v_config_4105_);
lean_closure_set(v___f_4110_, 4, v_serverContext_4106_);
lean_closure_set(v___f_4110_, 5, v_handler_4107_);
lean_closure_set(v___f_4110_, 6, v___f_4109_);
v___x_4111_ = lean_unsigned_to_nat(0u);
v___x_4112_ = 0;
v___x_4113_ = l_Std_CancellationContext_fork(v_serverContext_4106_);
v___x_4114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4114_, 0, v___x_4113_);
v___x_4115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4115_, 0, v___x_4114_);
v___x_4116_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4111_, v___x_4112_, v___x_4115_, v___f_4110_);
return v___x_4116_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___boxed(lean_object* v_inst_4117_, lean_object* v_inst_4118_, lean_object* v_connection_4119_, lean_object* v_config_4120_, lean_object* v_serverContext_4121_, lean_object* v_handler_4122_, lean_object* v_a_4123_){
_start:
{
lean_object* v_res_4124_; 
v_res_4124_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(v_inst_4117_, v_inst_4118_, v_connection_4119_, v_config_4120_, v_serverContext_4121_, v_handler_4122_);
return v_res_4124_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle(lean_object* v_00_u03b1_4125_, lean_object* v_00_u03c3_4126_, lean_object* v_inst_4127_, lean_object* v_inst_4128_, lean_object* v_connection_4129_, lean_object* v_config_4130_, lean_object* v_serverContext_4131_, lean_object* v_handler_4132_){
_start:
{
lean_object* v___x_4134_; 
v___x_4134_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(v_inst_4127_, v_inst_4128_, v_connection_4129_, v_config_4130_, v_serverContext_4131_, v_handler_4132_);
return v___x_4134_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___boxed(lean_object* v_00_u03b1_4135_, lean_object* v_00_u03c3_4136_, lean_object* v_inst_4137_, lean_object* v_inst_4138_, lean_object* v_connection_4139_, lean_object* v_config_4140_, lean_object* v_serverContext_4141_, lean_object* v_handler_4142_, lean_object* v_a_4143_){
_start:
{
lean_object* v_res_4144_; 
v_res_4144_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle(v_00_u03b1_4135_, v_00_u03c3_4136_, v_inst_4137_, v_inst_4138_, v_connection_4139_, v_config_4140_, v_serverContext_4141_, v_handler_4142_);
return v_res_4144_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4147_; lean_object* v___x_4148_; 
v___x_4147_ = lean_unsigned_to_nat(4096u);
v___x_4148_ = lean_mk_empty_byte_array(v___x_4147_);
return v___x_4148_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4149_; lean_object* v___x_4150_; 
v___x_4149_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1);
v___x_4150_ = l_ByteArray_mkIterator(v___x_4149_);
return v___x_4150_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_4156_; lean_object* v___x_4157_; uint8_t v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; 
v___x_4156_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__3));
v___x_4157_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__0));
v___x_4158_ = 0;
v___x_4159_ = lean_unsigned_to_nat(0u);
v___x_4160_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2);
v___x_4161_ = lean_box(1);
v___x_4162_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v___x_4162_, 0, v___x_4161_);
lean_ctor_set(v___x_4162_, 1, v___x_4160_);
lean_ctor_set(v___x_4162_, 2, v___x_4159_);
lean_ctor_set(v___x_4162_, 3, v___x_4159_);
lean_ctor_set(v___x_4162_, 4, v___x_4159_);
lean_ctor_set(v___x_4162_, 5, v___x_4157_);
lean_ctor_set(v___x_4162_, 6, v___x_4156_);
lean_ctor_set_uint8(v___x_4162_, sizeof(void*)*7, v___x_4158_);
lean_ctor_set_uint8(v___x_4162_, sizeof(void*)*7 + 1, v___x_4158_);
return v___x_4162_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_4168_; lean_object* v___x_4169_; uint8_t v___x_4170_; uint8_t v___x_4171_; lean_object* v___x_4172_; 
v___x_4168_ = l_Std_Http_Headers_empty;
v___x_4169_ = lean_box(3);
v___x_4170_ = 1;
v___x_4171_ = 8;
v___x_4172_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_4172_, 0, v___x_4169_);
lean_ctor_set(v___x_4172_, 1, v___x_4168_);
lean_ctor_set_uint8(v___x_4172_, sizeof(void*)*2, v___x_4171_);
lean_ctor_set_uint8(v___x_4172_, sizeof(void*)*2 + 1, v___x_4170_);
return v___x_4172_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_4180_; uint8_t v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; 
v___x_4180_ = l_Std_Http_Headers_empty;
v___x_4181_ = 1;
v___x_4182_ = lean_box(4);
v___x_4183_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_4183_, 0, v___x_4182_);
lean_ctor_set(v___x_4183_, 1, v___x_4180_);
lean_ctor_set_uint8(v___x_4183_, sizeof(void*)*2, v___x_4181_);
return v___x_4183_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0(lean_object* v_config_4184_, lean_object* v_client_4185_, lean_object* v_extensions_4186_, lean_object* v_inst_4187_, lean_object* v_inst_4188_, lean_object* v_handler_4189_, lean_object* v_x_4190_){
_start:
{
if (lean_ptr_tag(v_x_4190_) == 0)
{
lean_object* v_a_4192_; lean_object* v___x_4194_; uint8_t v_isShared_4195_; uint8_t v_isSharedCheck_4200_; 
lean_dec(v_handler_4189_);
lean_dec_ref(v_inst_4188_);
lean_dec_ref(v_inst_4187_);
lean_dec(v_extensions_4186_);
lean_dec(v_client_4185_);
lean_dec_ref(v_config_4184_);
v_a_4192_ = lean_ctor_get(v_x_4190_, 0);
v_isSharedCheck_4200_ = !lean_is_exclusive(v_x_4190_);
if (v_isSharedCheck_4200_ == 0)
{
v___x_4194_ = v_x_4190_;
v_isShared_4195_ = v_isSharedCheck_4200_;
goto v_resetjp_4193_;
}
else
{
lean_inc(v_a_4192_);
lean_dec(v_x_4190_);
v___x_4194_ = lean_box(0);
v_isShared_4195_ = v_isSharedCheck_4200_;
goto v_resetjp_4193_;
}
v_resetjp_4193_:
{
lean_object* v___x_4197_; 
if (v_isShared_4195_ == 0)
{
v___x_4197_ = v___x_4194_;
goto v_reusejp_4196_;
}
else
{
lean_object* v_reuseFailAlloc_4199_; 
v_reuseFailAlloc_4199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4199_, 0, v_a_4192_);
v___x_4197_ = v_reuseFailAlloc_4199_;
goto v_reusejp_4196_;
}
v_reusejp_4196_:
{
lean_object* v___x_4198_; 
v___x_4198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4198_, 0, v___x_4197_);
return v___x_4198_;
}
}
}
else
{
lean_object* v_a_4201_; lean_object* v___x_4202_; uint8_t v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; uint8_t v_enableKeepAlive_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; 
v_a_4201_ = lean_ctor_get(v_x_4190_, 0);
lean_inc(v_a_4201_);
lean_dec_ref_known(v_x_4190_, 1);
v___x_4202_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__0));
v___x_4203_ = 0;
v___x_4204_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4);
v___x_4205_ = l_Std_Http_Config_toH1Config(v_config_4184_);
v_enableKeepAlive_4206_ = lean_ctor_get_uint8(v___x_4205_, sizeof(void*)*22);
v___x_4207_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7);
v___x_4208_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__8));
v___x_4209_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9);
v___x_4210_ = lean_box(0);
v___x_4211_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_4211_, 0, v___x_4204_);
lean_ctor_set(v___x_4211_, 1, v___x_4208_);
lean_ctor_set(v___x_4211_, 2, v___x_4205_);
lean_ctor_set(v___x_4211_, 3, v___x_4207_);
lean_ctor_set(v___x_4211_, 4, v___x_4209_);
lean_ctor_set(v___x_4211_, 5, v___x_4202_);
lean_ctor_set(v___x_4211_, 6, v___x_4210_);
lean_ctor_set(v___x_4211_, 7, v___x_4210_);
lean_ctor_set_uint8(v___x_4211_, sizeof(void*)*8, v_enableKeepAlive_4206_);
lean_ctor_set_uint8(v___x_4211_, sizeof(void*)*8 + 1, v___x_4203_);
v___x_4212_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4212_, 0, v_client_4185_);
lean_ctor_set(v___x_4212_, 1, v___x_4211_);
lean_ctor_set(v___x_4212_, 2, v_extensions_4186_);
v___x_4213_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(v_inst_4187_, v_inst_4188_, v___x_4212_, v_config_4184_, v_a_4201_, v_handler_4189_);
return v___x_4213_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___boxed(lean_object* v_config_4214_, lean_object* v_client_4215_, lean_object* v_extensions_4216_, lean_object* v_inst_4217_, lean_object* v_inst_4218_, lean_object* v_handler_4219_, lean_object* v_x_4220_, lean_object* v___y_4221_){
_start:
{
lean_object* v_res_4222_; 
v_res_4222_ = l_Std_Http_Server_serveConnection___redArg___lam__0(v_config_4214_, v_client_4215_, v_extensions_4216_, v_inst_4217_, v_inst_4218_, v_handler_4219_, v_x_4220_);
return v_res_4222_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg(lean_object* v_inst_4223_, lean_object* v_inst_4224_, lean_object* v_client_4225_, lean_object* v_handler_4226_, lean_object* v_config_4227_, lean_object* v_extensions_4228_, lean_object* v_a_4229_){
_start:
{
lean_object* v___f_4231_; lean_object* v___x_4232_; uint8_t v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; 
v___f_4231_ = lean_alloc_closure((void*)(l_Std_Http_Server_serveConnection___redArg___lam__0___boxed), 8, 6);
lean_closure_set(v___f_4231_, 0, v_config_4227_);
lean_closure_set(v___f_4231_, 1, v_client_4225_);
lean_closure_set(v___f_4231_, 2, v_extensions_4228_);
lean_closure_set(v___f_4231_, 3, v_inst_4223_);
lean_closure_set(v___f_4231_, 4, v_inst_4224_);
lean_closure_set(v___f_4231_, 5, v_handler_4226_);
v___x_4232_ = lean_unsigned_to_nat(0u);
v___x_4233_ = 0;
lean_inc_ref(v_a_4229_);
v___x_4234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4234_, 0, v_a_4229_);
v___x_4235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4235_, 0, v___x_4234_);
v___x_4236_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4232_, v___x_4233_, v___x_4235_, v___f_4231_);
return v___x_4236_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___boxed(lean_object* v_inst_4237_, lean_object* v_inst_4238_, lean_object* v_client_4239_, lean_object* v_handler_4240_, lean_object* v_config_4241_, lean_object* v_extensions_4242_, lean_object* v_a_4243_, lean_object* v_a_4244_){
_start:
{
lean_object* v_res_4245_; 
v_res_4245_ = l_Std_Http_Server_serveConnection___redArg(v_inst_4237_, v_inst_4238_, v_client_4239_, v_handler_4240_, v_config_4241_, v_extensions_4242_, v_a_4243_);
lean_dec_ref(v_a_4243_);
return v_res_4245_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection(lean_object* v_t_4246_, lean_object* v_00_u03c3_4247_, lean_object* v_inst_4248_, lean_object* v_inst_4249_, lean_object* v_client_4250_, lean_object* v_handler_4251_, lean_object* v_config_4252_, lean_object* v_extensions_4253_, lean_object* v_a_4254_){
_start:
{
lean_object* v___x_4256_; 
v___x_4256_ = l_Std_Http_Server_serveConnection___redArg(v_inst_4248_, v_inst_4249_, v_client_4250_, v_handler_4251_, v_config_4252_, v_extensions_4253_, v_a_4254_);
return v___x_4256_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___boxed(lean_object* v_t_4257_, lean_object* v_00_u03c3_4258_, lean_object* v_inst_4259_, lean_object* v_inst_4260_, lean_object* v_client_4261_, lean_object* v_handler_4262_, lean_object* v_config_4263_, lean_object* v_extensions_4264_, lean_object* v_a_4265_, lean_object* v_a_4266_){
_start:
{
lean_object* v_res_4267_; 
v_res_4267_ = l_Std_Http_Server_serveConnection(v_t_4257_, v_00_u03c3_4258_, v_inst_4259_, v_inst_4260_, v_client_4261_, v_handler_4262_, v_config_4263_, v_extensions_4264_, v_a_4265_);
lean_dec_ref(v_a_4265_);
return v_res_4267_;
}
}
lean_object* runtime_initialize_Std_Async_TCP(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_ContextAsync(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Transport(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Transport_Outbox(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Protocol_H1(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Server_Config(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Server_Driver(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Server_Handler(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_Watchdog(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Server_Connection(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Async_TCP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_ContextAsync(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Transport(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Transport_Outbox(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server_Driver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server_Handler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_Watchdog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Server_Connection(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Async_TCP(uint8_t builtin);
lean_object* initialize_Std_Async_ContextAsync(uint8_t builtin);
lean_object* initialize_Std_Http_Transport(uint8_t builtin);
lean_object* initialize_Std_Http_Transport_Outbox(uint8_t builtin);
lean_object* initialize_Std_Http_Protocol_H1(uint8_t builtin);
lean_object* initialize_Std_Http_Server_Config(uint8_t builtin);
lean_object* initialize_Std_Http_Server_Driver(uint8_t builtin);
lean_object* initialize_Std_Http_Server_Handler(uint8_t builtin);
lean_object* initialize_Std_Async_Watchdog(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Server_Connection(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Async_TCP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_ContextAsync(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Transport(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Transport_Outbox(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Protocol_H1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Server_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Server_Driver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Server_Handler(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_Watchdog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server_Connection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Server_Connection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Server_Connection(builtin);
}
#ifdef __cplusplus
}
#endif
