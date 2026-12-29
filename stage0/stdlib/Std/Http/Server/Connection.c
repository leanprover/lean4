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
lean_object* l_Except_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Std_Http_Internal_Outbox_new___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_CancellationContext_cancel(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_mk_empty_byte_array(lean_object*);
lean_object* l_ByteArray_mkIterator(lean_object*);
lean_object* l_Std_Http_Config_toH1Config(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_Async_Watchdog_new(lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__0_value)} };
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
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0(lean_object* v___y_210_){
_start:
{
if (lean_ptr_tag(v___y_210_) == 0)
{
lean_object* v_a_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_218_; 
v_a_211_ = lean_ctor_get(v___y_210_, 0);
v_isSharedCheck_218_ = !lean_is_exclusive(v___y_210_);
if (v_isSharedCheck_218_ == 0)
{
v___x_213_ = v___y_210_;
v_isShared_214_ = v_isSharedCheck_218_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_a_211_);
lean_dec(v___y_210_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_218_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v___x_216_; 
if (v_isShared_214_ == 0)
{
v___x_216_ = v___x_213_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v_a_211_);
v___x_216_ = v_reuseFailAlloc_217_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
return v___x_216_;
}
}
}
else
{
lean_object* v_a_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_227_; 
v_a_219_ = lean_ctor_get(v___y_210_, 0);
v_isSharedCheck_227_ = !lean_is_exclusive(v___y_210_);
if (v_isSharedCheck_227_ == 0)
{
v___x_221_ = v___y_210_;
v_isShared_222_ = v_isSharedCheck_227_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_a_219_);
lean_dec(v___y_210_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_227_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v_fst_223_; lean_object* v___x_225_; 
v_fst_223_ = lean_ctor_get(v_a_219_, 0);
lean_inc(v_fst_223_);
lean_dec(v_a_219_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 0, v_fst_223_);
v___x_225_ = v___x_221_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v_fst_223_);
v___x_225_ = v_reuseFailAlloc_226_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
return v___x_225_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1(lean_object* v_mutex_228_, lean_object* v_x_229_){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_231_ = lean_io_basemutex_unlock(v_mutex_228_);
v___x_232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_232_, 0, v___x_231_);
v___x_233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1___boxed(lean_object* v_mutex_234_, lean_object* v_x_235_, lean_object* v___y_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1(v_mutex_234_, v_x_235_);
lean_dec(v_x_235_);
lean_dec(v_mutex_234_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2(lean_object* v_k_238_, lean_object* v_ref_239_, lean_object* v_x_240_){
_start:
{
if (lean_ptr_tag(v_x_240_) == 0)
{
lean_object* v_a_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_250_; 
lean_dec(v_ref_239_);
lean_dec_ref(v_k_238_);
v_a_242_ = lean_ctor_get(v_x_240_, 0);
v_isSharedCheck_250_ = !lean_is_exclusive(v_x_240_);
if (v_isSharedCheck_250_ == 0)
{
v___x_244_ = v_x_240_;
v_isShared_245_ = v_isSharedCheck_250_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_a_242_);
lean_dec(v_x_240_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_250_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v___x_247_; 
if (v_isShared_245_ == 0)
{
v___x_247_ = v___x_244_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_a_242_);
v___x_247_ = v_reuseFailAlloc_249_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
lean_object* v___x_248_; 
v___x_248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
return v___x_248_;
}
}
}
else
{
lean_object* v___x_251_; 
lean_dec_ref_known(v_x_240_, 1);
v___x_251_ = lean_apply_2(v_k_238_, v_ref_239_, lean_box(0));
return v___x_251_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2___boxed(lean_object* v_k_252_, lean_object* v_ref_253_, lean_object* v_x_254_, lean_object* v___y_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2(v_k_252_, v_ref_253_, v_x_254_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3(lean_object* v_mutex_257_, lean_object* v___f_258_){
_start:
{
lean_object* v___x_260_; uint8_t v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_260_ = lean_unsigned_to_nat(0u);
v___x_261_ = 0;
v___x_262_ = lean_io_basemutex_lock(v_mutex_257_);
v___x_263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_263_, 0, v___x_262_);
v___x_264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_264_, 0, v___x_263_);
v___x_265_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_260_, v___x_261_, v___x_264_, v___f_258_);
return v___x_265_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3___boxed(lean_object* v_mutex_266_, lean_object* v___f_267_, lean_object* v___y_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3(v_mutex_266_, v___f_267_);
lean_dec(v_mutex_266_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(lean_object* v_mutex_271_, lean_object* v_k_272_){
_start:
{
lean_object* v_ref_274_; lean_object* v_mutex_275_; lean_object* v___f_276_; lean_object* v___f_277_; lean_object* v___f_278_; lean_object* v___f_279_; lean_object* v___x_280_; uint8_t v___x_281_; lean_object* v___x_282_; lean_object* v___y_284_; 
v_ref_274_ = lean_ctor_get(v_mutex_271_, 0);
lean_inc(v_ref_274_);
v_mutex_275_ = lean_ctor_get(v_mutex_271_, 1);
lean_inc_n(v_mutex_275_, 2);
lean_dec_ref(v_mutex_271_);
v___f_276_ = ((lean_object*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___closed__0));
v___f_277_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_277_, 0, v_mutex_275_);
v___f_278_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_278_, 0, v_k_272_);
lean_closure_set(v___f_278_, 1, v_ref_274_);
v___f_279_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_279_, 0, v_mutex_275_);
lean_closure_set(v___f_279_, 1, v___f_278_);
v___x_280_ = lean_unsigned_to_nat(0u);
v___x_281_ = 0;
v___x_282_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_279_, v___f_277_, v___x_280_, v___x_281_);
if (lean_ptr_tag(v___x_282_) == 0)
{
lean_object* v_a_286_; 
v_a_286_ = lean_ctor_get(v___x_282_, 0);
lean_inc(v_a_286_);
lean_dec_ref_known(v___x_282_, 1);
if (lean_obj_tag(v_a_286_) == 0)
{
lean_object* v_a_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_294_; 
v_a_287_ = lean_ctor_get(v_a_286_, 0);
v_isSharedCheck_294_ = !lean_is_exclusive(v_a_286_);
if (v_isSharedCheck_294_ == 0)
{
v___x_289_ = v_a_286_;
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_a_287_);
lean_dec(v_a_286_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_292_; 
if (v_isShared_290_ == 0)
{
v___x_292_ = v___x_289_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v_a_287_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
v___y_284_ = v___x_292_;
goto v___jp_283_;
}
}
}
else
{
lean_object* v_a_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_303_; 
v_a_295_ = lean_ctor_get(v_a_286_, 0);
v_isSharedCheck_303_ = !lean_is_exclusive(v_a_286_);
if (v_isSharedCheck_303_ == 0)
{
v___x_297_ = v_a_286_;
v_isShared_298_ = v_isSharedCheck_303_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_a_295_);
lean_dec(v_a_286_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_303_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v_fst_299_; lean_object* v___x_301_; 
v_fst_299_ = lean_ctor_get(v_a_295_, 0);
lean_inc(v_fst_299_);
lean_dec(v_a_295_);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 0, v_fst_299_);
v___x_301_ = v___x_297_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_fst_299_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
v___y_284_ = v___x_301_;
goto v___jp_283_;
}
}
}
}
else
{
lean_object* v_a_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_312_; 
v_a_304_ = lean_ctor_get(v___x_282_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v___x_282_);
if (v_isSharedCheck_312_ == 0)
{
v___x_306_ = v___x_282_;
v_isShared_307_ = v_isSharedCheck_312_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_a_304_);
lean_dec(v___x_282_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_312_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; lean_object* v___x_310_; 
v___x_308_ = lean_task_map(v___f_276_, v_a_304_, v___x_280_, v___x_281_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 0, v___x_308_);
v___x_310_ = v___x_306_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_308_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
return v___x_310_;
}
}
}
v___jp_283_:
{
lean_object* v___x_285_; 
v___x_285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_285_, 0, v___y_284_);
return v___x_285_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___boxed(lean_object* v_mutex_313_, lean_object* v_k_314_, lean_object* v___y_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_mutex_313_, v_k_314_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1(lean_object* v_00_u03b1_317_, lean_object* v_00_u03b2_318_, lean_object* v_mutex_319_, lean_object* v_k_320_){
_start:
{
lean_object* v___x_322_; 
v___x_322_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_mutex_319_, v_k_320_);
return v___x_322_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___boxed(lean_object* v_00_u03b1_323_, lean_object* v_00_u03b2_324_, lean_object* v_mutex_325_, lean_object* v_k_326_, lean_object* v___y_327_){
_start:
{
lean_object* v_res_328_; 
v_res_328_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1(v_00_u03b1_323_, v_00_u03b2_324_, v_mutex_325_, v_k_326_);
return v_res_328_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0(lean_object* v_x_329_){
_start:
{
if (lean_ptr_tag(v_x_329_) == 0)
{
lean_object* v_a_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_339_; 
v_a_331_ = lean_ctor_get(v_x_329_, 0);
v_isSharedCheck_339_ = !lean_is_exclusive(v_x_329_);
if (v_isSharedCheck_339_ == 0)
{
v___x_333_ = v_x_329_;
v_isShared_334_ = v_isSharedCheck_339_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_a_331_);
lean_dec(v_x_329_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_339_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_336_; 
if (v_isShared_334_ == 0)
{
v___x_336_ = v___x_333_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_a_331_);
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
else
{
lean_object* v_a_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_349_; 
v_a_340_ = lean_ctor_get(v_x_329_, 0);
v_isSharedCheck_349_ = !lean_is_exclusive(v_x_329_);
if (v_isSharedCheck_349_ == 0)
{
v___x_342_ = v_x_329_;
v_isShared_343_ = v_isSharedCheck_349_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_a_340_);
lean_dec(v_x_329_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_349_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v_knownSize_344_; lean_object* v___x_346_; 
v_knownSize_344_ = lean_ctor_get(v_a_340_, 5);
lean_inc(v_knownSize_344_);
lean_dec(v_a_340_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 0, v_knownSize_344_);
v___x_346_ = v___x_342_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_knownSize_344_);
v___x_346_ = v_reuseFailAlloc_348_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
lean_object* v___x_347_; 
v___x_347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_347_, 0, v___x_346_);
return v___x_347_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0___boxed(lean_object* v_x_350_, lean_object* v___y_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0(v_x_350_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1(lean_object* v_reason_357_, lean_object* v_stream_358_, lean_object* v_x_359_){
_start:
{
if (lean_ptr_tag(v_x_359_) == 0)
{
lean_object* v_a_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_369_; 
lean_dec_ref(v_stream_358_);
lean_dec_ref(v_reason_357_);
v_a_361_ = lean_ctor_get(v_x_359_, 0);
v_isSharedCheck_369_ = !lean_is_exclusive(v_x_359_);
if (v_isSharedCheck_369_ == 0)
{
v___x_363_ = v_x_359_;
v_isShared_364_ = v_isSharedCheck_369_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_a_361_);
lean_dec(v_x_359_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_369_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_366_; 
if (v_isShared_364_ == 0)
{
v___x_366_ = v___x_363_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v_a_361_);
v___x_366_ = v_reuseFailAlloc_368_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
lean_object* v___x_367_; 
v___x_367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
return v___x_367_;
}
}
}
else
{
lean_object* v_a_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v_a_370_ = lean_ctor_get(v_x_359_, 0);
lean_inc(v_a_370_);
lean_dec_ref_known(v_x_359_, 1);
v___x_371_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__1));
v___x_372_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0(v_a_370_, v___x_371_);
lean_dec(v_a_370_);
if (v___x_372_ == 0)
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_373_, 0, v_reason_357_);
v___x_374_ = l_Std_Http_Body_Stream_closeWithError(v_stream_358_, v___x_373_);
return v___x_374_;
}
else
{
lean_object* v___x_375_; 
lean_dec_ref(v_reason_357_);
v___x_375_ = l_Std_Http_Body_Stream_close(v_stream_358_);
return v___x_375_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___boxed(lean_object* v_reason_376_, lean_object* v_stream_377_, lean_object* v_x_378_, lean_object* v___y_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1(v_reason_376_, v_stream_377_, v_x_378_);
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2(lean_object* v___x_381_, uint8_t v_a_382_, lean_object* v___f_383_, lean_object* v___y_384_){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_386_ = lean_st_ref_get(v___y_384_);
v___x_387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
v___x_388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
v___x_389_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_381_, v_a_382_, v___x_388_, v___f_383_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2___boxed(lean_object* v___x_390_, lean_object* v_a_391_, lean_object* v___f_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
uint8_t v_a_1371__boxed_395_; lean_object* v_res_396_; 
v_a_1371__boxed_395_ = lean_unbox(v_a_391_);
v_res_396_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2(v___x_390_, v_a_1371__boxed_395_, v___f_392_, v___y_393_);
lean_dec(v___y_393_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3(lean_object* v___f_397_, lean_object* v_stream_398_, lean_object* v___f_399_, lean_object* v_x_400_){
_start:
{
if (lean_ptr_tag(v_x_400_) == 0)
{
lean_object* v_a_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_410_; 
lean_dec_ref(v___f_399_);
lean_dec_ref(v_stream_398_);
lean_dec_ref(v___f_397_);
v_a_402_ = lean_ctor_get(v_x_400_, 0);
v_isSharedCheck_410_ = !lean_is_exclusive(v_x_400_);
if (v_isSharedCheck_410_ == 0)
{
v___x_404_ = v_x_400_;
v_isShared_405_ = v_isSharedCheck_410_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_a_402_);
lean_dec(v_x_400_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_410_;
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
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_a_402_);
v___x_407_ = v_reuseFailAlloc_409_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
lean_object* v___x_408_; 
v___x_408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_408_, 0, v___x_407_);
return v___x_408_;
}
}
}
else
{
lean_object* v_a_411_; uint8_t v___x_412_; 
v_a_411_ = lean_ctor_get(v_x_400_, 0);
lean_inc(v_a_411_);
lean_dec_ref_known(v_x_400_, 1);
v___x_412_ = lean_unbox(v_a_411_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; lean_object* v___f_414_; lean_object* v___x_415_; uint8_t v___x_416_; lean_object* v___x_417_; 
v___x_413_ = lean_unsigned_to_nat(0u);
lean_inc(v_a_411_);
v___f_414_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2___boxed), 5, 3);
lean_closure_set(v___f_414_, 0, v___x_413_);
lean_closure_set(v___f_414_, 1, v_a_411_);
lean_closure_set(v___f_414_, 2, v___f_397_);
v___x_415_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_stream_398_, v___f_414_);
v___x_416_ = lean_unbox(v_a_411_);
lean_dec(v_a_411_);
v___x_417_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_413_, v___x_416_, v___x_415_, v___f_399_);
return v___x_417_;
}
else
{
lean_object* v___x_418_; 
lean_dec(v_a_411_);
lean_dec_ref(v___f_399_);
lean_dec_ref(v_stream_398_);
lean_dec_ref(v___f_397_);
v___x_418_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_418_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3___boxed(lean_object* v___f_419_, lean_object* v_stream_420_, lean_object* v___f_421_, lean_object* v_x_422_, lean_object* v___y_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3(v___f_419_, v_stream_420_, v___f_421_, v_x_422_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4(uint8_t v___x_425_, lean_object* v_x_426_){
_start:
{
uint8_t v___y_429_; 
if (lean_ptr_tag(v_x_426_) == 0)
{
lean_object* v_a_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_441_; 
v_a_433_ = lean_ctor_get(v_x_426_, 0);
v_isSharedCheck_441_ = !lean_is_exclusive(v_x_426_);
if (v_isSharedCheck_441_ == 0)
{
v___x_435_ = v_x_426_;
v_isShared_436_ = v_isSharedCheck_441_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_a_433_);
lean_dec(v_x_426_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_441_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_438_; 
if (v_isShared_436_ == 0)
{
v___x_438_ = v___x_435_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v_a_433_);
v___x_438_ = v_reuseFailAlloc_440_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
lean_object* v___x_439_; 
v___x_439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
return v___x_439_;
}
}
}
else
{
lean_object* v_a_442_; lean_object* v_ended_443_; 
v_a_442_ = lean_ctor_get(v_x_426_, 0);
lean_inc(v_a_442_);
lean_dec_ref_known(v_x_426_, 1);
v_ended_443_ = lean_ctor_get(v_a_442_, 4);
lean_inc(v_ended_443_);
lean_dec(v_a_442_);
if (!lean_is_scalar(v_ended_443_))
{
uint8_t v___x_444_; 
lean_dec_ref_known(v_ended_443_, 1);
v___x_444_ = 1;
v___y_429_ = v___x_444_;
goto v___jp_428_;
}
else
{
v___y_429_ = v___x_425_;
goto v___jp_428_;
}
}
v___jp_428_:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_430_ = lean_box(v___y_429_);
v___x_431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
v___x_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_432_, 0, v___x_431_);
return v___x_432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4___boxed(lean_object* v___x_445_, lean_object* v_x_446_, lean_object* v___y_447_){
_start:
{
uint8_t v___x_1445__boxed_448_; lean_object* v_res_449_; 
v___x_1445__boxed_448_ = lean_unbox(v___x_445_);
v_res_449_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4(v___x_1445__boxed_448_, v_x_446_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5(lean_object* v___x_450_, uint8_t v___x_451_, lean_object* v___f_452_, lean_object* v___y_453_){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_455_ = lean_st_ref_get(v___y_453_);
v___x_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_456_, 0, v___x_455_);
v___x_457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
v___x_458_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_450_, v___x_451_, v___x_457_, v___f_452_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5___boxed(lean_object* v___x_459_, lean_object* v___x_460_, lean_object* v___f_461_, lean_object* v___y_462_, lean_object* v___y_463_){
_start:
{
uint8_t v___x_1488__boxed_464_; lean_object* v_res_465_; 
v___x_1488__boxed_464_ = lean_unbox(v___x_460_);
v_res_465_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5(v___x_459_, v___x_1488__boxed_464_, v___f_461_, v___y_462_);
lean_dec(v___y_462_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(lean_object* v_stream_475_, lean_object* v_reason_476_){
_start:
{
lean_object* v___f_478_; lean_object* v___f_479_; lean_object* v___f_480_; lean_object* v___x_481_; uint8_t v___x_482_; lean_object* v___f_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___f_478_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__0));
lean_inc_ref_n(v_stream_475_, 2);
v___f_479_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___boxed), 4, 2);
lean_closure_set(v___f_479_, 0, v_reason_476_);
lean_closure_set(v___f_479_, 1, v_stream_475_);
v___f_480_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3___boxed), 5, 3);
lean_closure_set(v___f_480_, 0, v___f_478_);
lean_closure_set(v___f_480_, 1, v_stream_475_);
lean_closure_set(v___f_480_, 2, v___f_479_);
v___x_481_ = lean_unsigned_to_nat(0u);
v___x_482_ = 0;
v___f_483_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__2));
v___x_484_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_stream_475_, v___f_483_);
v___x_485_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_481_, v___x_482_, v___x_484_, v___f_480_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___boxed(lean_object* v_stream_486_, lean_object* v_reason_487_, lean_object* v_a_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(v_stream_486_, v_reason_487_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0(lean_object* v_x_490_){
_start:
{
if (lean_ptr_tag(v_x_490_) == 0)
{
lean_object* v___x_492_; 
v___x_492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_492_, 0, v_x_490_);
return v___x_492_;
}
else
{
lean_object* v___x_493_; 
lean_dec_ref_known(v_x_490_, 1);
v___x_493_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_493_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0___boxed(lean_object* v_x_494_, lean_object* v___y_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0(v_x_494_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__1(lean_object* v___x_497_, lean_object* v_x_498_){
_start:
{
lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_499_, 0, v___x_497_);
lean_ctor_set(v___x_499_, 1, v___x_497_);
v___x_500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_500_, 0, v___x_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2(lean_object* v___x_501_, lean_object* v_x_502_){
_start:
{
if (lean_ptr_tag(v_x_502_) == 0)
{
lean_object* v_a_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_512_; 
v_a_504_ = lean_ctor_get(v_x_502_, 0);
v_isSharedCheck_512_ = !lean_is_exclusive(v_x_502_);
if (v_isSharedCheck_512_ == 0)
{
v___x_506_ = v_x_502_;
v_isShared_507_ = v_isSharedCheck_512_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_a_504_);
lean_dec(v_x_502_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_512_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v___x_509_; 
if (v_isShared_507_ == 0)
{
v___x_509_ = v___x_506_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v_a_504_);
v___x_509_ = v_reuseFailAlloc_511_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
lean_object* v___x_510_; 
v___x_510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
return v___x_510_;
}
}
}
else
{
lean_object* v_a_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_528_; 
v_a_513_ = lean_ctor_get(v_x_502_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v_x_502_);
if (v_isSharedCheck_528_ == 0)
{
v___x_515_ = v_x_502_;
v_isShared_516_ = v_isSharedCheck_528_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_a_513_);
lean_dec(v_x_502_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_528_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
uint8_t v___x_517_; 
v___x_517_ = lean_unbox(v_a_513_);
lean_dec(v_a_513_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_518_, 0, v___x_501_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 0, v___x_518_);
v___x_520_ = v___x_515_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v___x_518_);
v___x_520_ = v_reuseFailAlloc_522_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_521_; 
v___x_521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
return v___x_521_;
}
}
else
{
lean_object* v___x_523_; lean_object* v___x_525_; 
v___x_523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_523_, 0, v___x_501_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 0, v___x_523_);
v___x_525_ = v___x_515_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_523_);
v___x_525_ = v_reuseFailAlloc_527_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
lean_object* v___x_526_; 
v___x_526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_526_, 0, v___x_525_);
return v___x_526_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2___boxed(lean_object* v___x_529_, lean_object* v_x_530_, lean_object* v___y_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2(v___x_529_, v_x_530_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3(uint8_t v___x_533_, lean_object* v_x_534_){
_start:
{
if (lean_ptr_tag(v_x_534_) == 0)
{
lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_544_; 
v_isSharedCheck_544_ = !lean_is_exclusive(v_x_534_);
if (v_isSharedCheck_544_ == 0)
{
lean_object* v_unused_545_; 
v_unused_545_ = lean_ctor_get(v_x_534_, 0);
lean_dec(v_unused_545_);
v___x_537_ = v_x_534_;
v_isShared_538_ = v_isSharedCheck_544_;
goto v_resetjp_536_;
}
else
{
lean_dec(v_x_534_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_544_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_539_; lean_object* v___x_541_; 
v___x_539_ = lean_box(v___x_533_);
if (v_isShared_538_ == 0)
{
lean_ctor_set_tag(v___x_537_, 1);
lean_ctor_set(v___x_537_, 0, v___x_539_);
v___x_541_ = v___x_537_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v___x_539_);
v___x_541_ = v_reuseFailAlloc_543_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
lean_object* v___x_542_; 
v___x_542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_542_, 0, v___x_541_);
return v___x_542_;
}
}
}
else
{
lean_object* v___x_546_; 
v___x_546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_546_, 0, v_x_534_);
return v___x_546_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3___boxed(lean_object* v___x_547_, lean_object* v_x_548_, lean_object* v___y_549_){
_start:
{
uint8_t v___x_1434__boxed_550_; lean_object* v_res_551_; 
v___x_1434__boxed_550_ = lean_unbox(v___x_547_);
v_res_551_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3(v___x_1434__boxed_550_, v_x_548_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4(uint8_t v___x_552_, uint8_t v_a_553_, lean_object* v_data_554_){
_start:
{
uint8_t v___y_557_; 
if (!lean_is_scalar(v_data_554_))
{
v___y_557_ = v_a_553_;
goto v___jp_556_;
}
else
{
v___y_557_ = v___x_552_;
goto v___jp_556_;
}
v___jp_556_:
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_558_ = lean_box(v___y_557_);
v___x_559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_559_, 0, v___x_558_);
v___x_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
return v___x_560_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4___boxed(lean_object* v___x_561_, lean_object* v_a_562_, lean_object* v_data_563_, lean_object* v___y_564_){
_start:
{
uint8_t v___x_1467__boxed_565_; uint8_t v_a_1468__boxed_566_; lean_object* v_res_567_; 
v___x_1467__boxed_565_ = lean_unbox(v___x_561_);
v_a_1468__boxed_566_ = lean_unbox(v_a_562_);
v_res_567_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4(v___x_1467__boxed_565_, v_a_1468__boxed_566_, v_data_563_);
lean_dec(v_data_563_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5(uint8_t v___x_568_, lean_object* v_x_569_){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_571_ = lean_box(v___x_568_);
v___x_572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
v___x_573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_573_, 0, v___x_572_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5___boxed(lean_object* v___x_574_, lean_object* v_x_575_, lean_object* v___y_576_){
_start:
{
uint8_t v___x_1487__boxed_577_; lean_object* v_res_578_; 
v___x_1487__boxed_577_ = lean_unbox(v___x_574_);
v_res_578_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5(v___x_1487__boxed_577_, v_x_575_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6(lean_object* v_connectionContext_579_, lean_object* v_recvSelector_580_, lean_object* v_socket_581_, uint64_t v_readSize_582_, lean_object* v___f_583_, lean_object* v___f_584_, lean_object* v_x_585_){
_start:
{
if (lean_ptr_tag(v_x_585_) == 0)
{
lean_object* v_a_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_595_; 
lean_dec_ref(v___f_584_);
lean_dec_ref(v___f_583_);
lean_dec(v_socket_581_);
lean_dec_ref(v_recvSelector_580_);
lean_dec_ref(v_connectionContext_579_);
v_a_587_ = lean_ctor_get(v_x_585_, 0);
v_isSharedCheck_595_ = !lean_is_exclusive(v_x_585_);
if (v_isSharedCheck_595_ == 0)
{
v___x_589_ = v_x_585_;
v_isShared_590_ = v_isSharedCheck_595_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_a_587_);
lean_dec(v_x_585_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_595_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_592_; 
if (v_isShared_590_ == 0)
{
v___x_592_ = v___x_589_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_a_587_);
v___x_592_ = v_reuseFailAlloc_594_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
lean_object* v___x_593_; 
v___x_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_593_, 0, v___x_592_);
return v___x_593_;
}
}
}
else
{
lean_object* v_a_596_; lean_object* v_token_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v_a_596_ = lean_ctor_get(v_x_585_, 0);
lean_inc(v_a_596_);
lean_dec_ref_known(v_x_585_, 1);
v_token_597_ = lean_ctor_get(v_connectionContext_579_, 1);
lean_inc_ref(v_token_597_);
lean_dec_ref(v_connectionContext_579_);
v___x_598_ = lean_box_uint64(v_readSize_582_);
v___x_599_ = lean_apply_2(v_recvSelector_580_, v_socket_581_, v___x_598_);
v___x_600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_600_, 0, v___x_599_);
lean_ctor_set(v___x_600_, 1, v___f_583_);
v___x_601_ = l_Std_CancellationToken_selector(v_token_597_);
lean_inc_ref(v___f_584_);
v___x_602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
lean_ctor_set(v___x_602_, 1, v___f_584_);
v___x_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_603_, 0, v_a_596_);
lean_ctor_set(v___x_603_, 1, v___f_584_);
v___x_604_ = lean_unsigned_to_nat(3u);
v___x_605_ = lean_mk_empty_array_with_capacity(v___x_604_);
v___x_606_ = lean_array_push(v___x_605_, v___x_600_);
v___x_607_ = lean_array_push(v___x_606_, v___x_602_);
v___x_608_ = lean_array_push(v___x_607_, v___x_603_);
v___x_609_ = l_Std_Async_Selectable_one___redArg(v___x_608_);
return v___x_609_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6___boxed(lean_object* v_connectionContext_610_, lean_object* v_recvSelector_611_, lean_object* v_socket_612_, lean_object* v_readSize_613_, lean_object* v___f_614_, lean_object* v___f_615_, lean_object* v_x_616_, lean_object* v___y_617_){
_start:
{
uint64_t v_readSize_boxed_618_; lean_object* v_res_619_; 
v_readSize_boxed_618_ = lean_unbox_uint64(v_readSize_613_);
lean_dec_ref(v_readSize_613_);
v_res_619_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6(v_connectionContext_610_, v_recvSelector_611_, v_socket_612_, v_readSize_boxed_618_, v___f_614_, v___f_615_, v_x_616_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7(lean_object* v___x_620_, uint8_t v_a_621_, lean_object* v_connectionContext_622_, lean_object* v_recvSelector_623_, lean_object* v_socket_624_, uint64_t v_readSize_625_, lean_object* v___f_626_, lean_object* v___x_627_, lean_object* v_x_628_){
_start:
{
if (lean_ptr_tag(v_x_628_) == 0)
{
lean_object* v_a_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_638_; 
lean_dec_ref(v___f_626_);
lean_dec(v_socket_624_);
lean_dec_ref(v_recvSelector_623_);
lean_dec_ref(v_connectionContext_622_);
v_a_630_ = lean_ctor_get(v_x_628_, 0);
v_isSharedCheck_638_ = !lean_is_exclusive(v_x_628_);
if (v_isSharedCheck_638_ == 0)
{
v___x_632_ = v_x_628_;
v_isShared_633_ = v_isSharedCheck_638_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_a_630_);
lean_dec(v_x_628_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_638_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_635_; 
if (v_isShared_633_ == 0)
{
v___x_635_ = v___x_632_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_a_630_);
v___x_635_ = v_reuseFailAlloc_637_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
lean_object* v___x_636_; 
v___x_636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
return v___x_636_;
}
}
}
else
{
lean_object* v_a_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_665_; 
v_a_639_ = lean_ctor_get(v_x_628_, 0);
v_isSharedCheck_665_ = !lean_is_exclusive(v_x_628_);
if (v_isSharedCheck_665_ == 0)
{
v___x_641_ = v_x_628_;
v_isShared_642_ = v_isSharedCheck_665_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_a_639_);
lean_dec(v_x_628_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_665_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
uint8_t v___x_643_; 
v___x_643_ = lean_nat_dec_le(v___x_620_, v_a_639_);
if (v___x_643_ == 0)
{
lean_object* v___x_644_; lean_object* v___f_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___f_648_; lean_object* v___x_649_; lean_object* v___f_650_; lean_object* v___x_651_; lean_object* v___f_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; 
lean_del_object(v___x_641_);
v___x_644_ = lean_box(v___x_643_);
v___f_645_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_645_, 0, v___x_644_);
v___x_646_ = lean_box(v___x_643_);
v___x_647_ = lean_box(v_a_621_);
v___f_648_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_648_, 0, v___x_646_);
lean_closure_set(v___f_648_, 1, v___x_647_);
v___x_649_ = lean_box(v___x_643_);
v___f_650_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_650_, 0, v___x_649_);
v___x_651_ = lean_box_uint64(v_readSize_625_);
v___f_652_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6___boxed), 8, 6);
lean_closure_set(v___f_652_, 0, v_connectionContext_622_);
lean_closure_set(v___f_652_, 1, v_recvSelector_623_);
lean_closure_set(v___f_652_, 2, v_socket_624_);
lean_closure_set(v___f_652_, 3, v___x_651_);
lean_closure_set(v___f_652_, 4, v___f_648_);
lean_closure_set(v___f_652_, 5, v___f_650_);
v___x_653_ = lean_nat_sub(v___x_620_, v_a_639_);
lean_dec(v_a_639_);
v___x_654_ = lean_nat_to_int(v___x_653_);
v___x_655_ = lean_unsigned_to_nat(0u);
v___x_656_ = l_Std_Async_Selector_sleep(v___x_654_);
lean_dec(v___x_654_);
v___x_657_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_655_, v___x_643_, v___x_656_, v___f_652_);
v___x_658_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_655_, v___x_643_, v___x_657_, v___f_645_);
v___x_659_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_655_, v___x_643_, v___x_658_, v___f_626_);
return v___x_659_;
}
else
{
lean_object* v___x_660_; lean_object* v___x_662_; 
lean_dec(v_a_639_);
lean_dec_ref(v___f_626_);
lean_dec(v_socket_624_);
lean_dec_ref(v_recvSelector_623_);
lean_dec_ref(v_connectionContext_622_);
v___x_660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_660_, 0, v___x_627_);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 0, v___x_660_);
v___x_662_ = v___x_641_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v___x_660_);
v___x_662_ = v_reuseFailAlloc_664_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_663_; 
v___x_663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_663_, 0, v___x_662_);
return v___x_663_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7___boxed(lean_object* v___x_666_, lean_object* v_a_667_, lean_object* v_connectionContext_668_, lean_object* v_recvSelector_669_, lean_object* v_socket_670_, lean_object* v_readSize_671_, lean_object* v___f_672_, lean_object* v___x_673_, lean_object* v_x_674_, lean_object* v___y_675_){
_start:
{
uint8_t v_a_1559__boxed_676_; uint64_t v_readSize_boxed_677_; lean_object* v_res_678_; 
v_a_1559__boxed_676_ = lean_unbox(v_a_667_);
v_readSize_boxed_677_ = lean_unbox_uint64(v_readSize_671_);
lean_dec_ref(v_readSize_671_);
v_res_678_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7(v___x_666_, v_a_1559__boxed_676_, v_connectionContext_668_, v_recvSelector_669_, v_socket_670_, v_readSize_boxed_677_, v___f_672_, v___x_673_, v_x_674_);
lean_dec(v___x_666_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8(lean_object* v___f_679_, lean_object* v_x_680_, lean_object* v_____s_681_){
_start:
{
lean_object* v___x_683_; uint8_t v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; 
v___x_683_ = lean_unsigned_to_nat(0u);
v___x_684_ = 0;
v___x_685_ = lean_io_mono_ms_now();
v___x_686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_686_, 0, v___x_685_);
v___x_687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_687_, 0, v___x_686_);
v___x_688_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_683_, v___x_684_, v___x_687_, v___f_679_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8___boxed(lean_object* v___f_689_, lean_object* v_x_690_, lean_object* v_____s_691_, lean_object* v___y_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8(v___f_689_, v_x_690_, v_____s_691_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9(lean_object* v_timeout_698_, uint8_t v_a_699_, lean_object* v_connectionContext_700_, lean_object* v_recvSelector_701_, lean_object* v_socket_702_, uint64_t v_readSize_703_, lean_object* v___f_704_, lean_object* v_x_705_){
_start:
{
if (lean_ptr_tag(v_x_705_) == 0)
{
lean_object* v_a_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_715_; 
lean_dec_ref(v___f_704_);
lean_dec(v_socket_702_);
lean_dec_ref(v_recvSelector_701_);
lean_dec_ref(v_connectionContext_700_);
v_a_707_ = lean_ctor_get(v_x_705_, 0);
v_isSharedCheck_715_ = !lean_is_exclusive(v_x_705_);
if (v_isSharedCheck_715_ == 0)
{
v___x_709_ = v_x_705_;
v_isShared_710_ = v_isSharedCheck_715_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_a_707_);
lean_dec(v_x_705_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_715_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___x_712_; 
if (v_isShared_710_ == 0)
{
v___x_712_ = v___x_709_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v_a_707_);
v___x_712_ = v_reuseFailAlloc_714_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
lean_object* v___x_713_; 
v___x_713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
return v___x_713_;
}
}
}
else
{
lean_object* v_a_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___f_720_; lean_object* v___f_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___f_724_; lean_object* v___f_725_; lean_object* v___x_726_; uint8_t v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; 
v_a_716_ = lean_ctor_get(v_x_705_, 0);
lean_inc(v_a_716_);
lean_dec_ref_known(v_x_705_, 1);
v___x_717_ = l_Int_toNat(v_timeout_698_);
v___x_718_ = lean_nat_add(v_a_716_, v___x_717_);
lean_dec(v___x_717_);
lean_dec(v_a_716_);
v___x_719_ = lean_box(0);
v___f_720_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__0));
v___f_721_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__1));
v___x_722_ = lean_box(v_a_699_);
v___x_723_ = lean_box_uint64(v_readSize_703_);
v___f_724_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_724_, 0, v___x_718_);
lean_closure_set(v___f_724_, 1, v___x_722_);
lean_closure_set(v___f_724_, 2, v_connectionContext_700_);
lean_closure_set(v___f_724_, 3, v_recvSelector_701_);
lean_closure_set(v___f_724_, 4, v_socket_702_);
lean_closure_set(v___f_724_, 5, v___x_723_);
lean_closure_set(v___f_724_, 6, v___f_721_);
lean_closure_set(v___f_724_, 7, v___x_719_);
v___f_725_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8___boxed), 4, 1);
lean_closure_set(v___f_725_, 0, v___f_724_);
v___x_726_ = lean_unsigned_to_nat(0u);
v___x_727_ = 0;
v___x_728_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_720_, v___f_725_, v___x_726_, v___x_719_, v___x_719_);
v___x_729_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_726_, v___x_727_, v___x_728_, v___f_704_);
return v___x_729_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___boxed(lean_object* v_timeout_730_, lean_object* v_a_731_, lean_object* v_connectionContext_732_, lean_object* v_recvSelector_733_, lean_object* v_socket_734_, lean_object* v_readSize_735_, lean_object* v___f_736_, lean_object* v_x_737_, lean_object* v___y_738_){
_start:
{
uint8_t v_a_1680__boxed_739_; uint64_t v_readSize_boxed_740_; lean_object* v_res_741_; 
v_a_1680__boxed_739_ = lean_unbox(v_a_731_);
v_readSize_boxed_740_ = lean_unbox_uint64(v_readSize_735_);
lean_dec_ref(v_readSize_735_);
v_res_741_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9(v_timeout_730_, v_a_1680__boxed_739_, v_connectionContext_732_, v_recvSelector_733_, v_socket_734_, v_readSize_boxed_740_, v___f_736_, v_x_737_);
lean_dec(v_timeout_730_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10(lean_object* v_timeout_742_, lean_object* v_connectionContext_743_, lean_object* v_recvSelector_744_, lean_object* v_socket_745_, uint64_t v_readSize_746_, lean_object* v___f_747_, lean_object* v_x_748_){
_start:
{
if (lean_ptr_tag(v_x_748_) == 0)
{
lean_object* v_a_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_758_; 
lean_dec_ref(v___f_747_);
lean_dec(v_socket_745_);
lean_dec_ref(v_recvSelector_744_);
lean_dec_ref(v_connectionContext_743_);
lean_dec(v_timeout_742_);
v_a_750_ = lean_ctor_get(v_x_748_, 0);
v_isSharedCheck_758_ = !lean_is_exclusive(v_x_748_);
if (v_isSharedCheck_758_ == 0)
{
v___x_752_ = v_x_748_;
v_isShared_753_ = v_isSharedCheck_758_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_a_750_);
lean_dec(v_x_748_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_758_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_755_; 
if (v_isShared_753_ == 0)
{
v___x_755_ = v___x_752_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_a_750_);
v___x_755_ = v_reuseFailAlloc_757_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
lean_object* v___x_756_; 
v___x_756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
return v___x_756_;
}
}
}
else
{
lean_object* v_a_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_775_; 
v_a_759_ = lean_ctor_get(v_x_748_, 0);
v_isSharedCheck_775_ = !lean_is_exclusive(v_x_748_);
if (v_isSharedCheck_775_ == 0)
{
v___x_761_ = v_x_748_;
v_isShared_762_ = v_isSharedCheck_775_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_a_759_);
lean_dec(v_x_748_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_775_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
uint8_t v___x_763_; 
v___x_763_ = lean_unbox(v_a_759_);
if (v___x_763_ == 0)
{
lean_object* v___x_764_; 
lean_del_object(v___x_761_);
lean_dec(v_a_759_);
lean_dec_ref(v___f_747_);
lean_dec(v_socket_745_);
lean_dec_ref(v_recvSelector_744_);
lean_dec_ref(v_connectionContext_743_);
lean_dec(v_timeout_742_);
v___x_764_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_764_;
}
else
{
lean_object* v___x_765_; lean_object* v___f_766_; lean_object* v___x_767_; uint8_t v___x_768_; lean_object* v___x_769_; lean_object* v___x_771_; 
v___x_765_ = lean_box_uint64(v_readSize_746_);
v___f_766_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___boxed), 9, 7);
lean_closure_set(v___f_766_, 0, v_timeout_742_);
lean_closure_set(v___f_766_, 1, v_a_759_);
lean_closure_set(v___f_766_, 2, v_connectionContext_743_);
lean_closure_set(v___f_766_, 3, v_recvSelector_744_);
lean_closure_set(v___f_766_, 4, v_socket_745_);
lean_closure_set(v___f_766_, 5, v___x_765_);
lean_closure_set(v___f_766_, 6, v___f_747_);
v___x_767_ = lean_unsigned_to_nat(0u);
v___x_768_ = 0;
v___x_769_ = lean_io_mono_ms_now();
if (v_isShared_762_ == 0)
{
lean_ctor_set(v___x_761_, 0, v___x_769_);
v___x_771_ = v___x_761_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_769_);
v___x_771_ = v_reuseFailAlloc_774_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
lean_object* v___x_772_; lean_object* v___x_773_; 
v___x_772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_772_, 0, v___x_771_);
v___x_773_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_767_, v___x_768_, v___x_772_, v___f_766_);
return v___x_773_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10___boxed(lean_object* v_timeout_776_, lean_object* v_connectionContext_777_, lean_object* v_recvSelector_778_, lean_object* v_socket_779_, lean_object* v_readSize_780_, lean_object* v___f_781_, lean_object* v_x_782_, lean_object* v___y_783_){
_start:
{
uint64_t v_readSize_boxed_784_; lean_object* v_res_785_; 
v_readSize_boxed_784_ = lean_unbox_uint64(v_readSize_780_);
lean_dec_ref(v_readSize_780_);
v_res_785_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10(v_timeout_776_, v_connectionContext_777_, v_recvSelector_778_, v_socket_779_, v_readSize_boxed_784_, v___f_781_, v_x_782_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11(lean_object* v_x_791_){
_start:
{
if (lean_ptr_tag(v_x_791_) == 0)
{
lean_object* v___x_793_; 
lean_dec_ref_known(v_x_791_, 1);
v___x_793_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1));
return v___x_793_;
}
else
{
lean_object* v___x_794_; 
v___x_794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_794_, 0, v_x_791_);
return v___x_794_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___boxed(lean_object* v_x_795_, lean_object* v___y_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11(v_x_795_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(lean_object* v_inst_800_, lean_object* v_socket_801_, lean_object* v_timeout_802_, uint64_t v_readSize_803_, lean_object* v_connectionContext_804_){
_start:
{
lean_object* v_recvSelector_806_; lean_object* v_shutdown_807_; lean_object* v___f_808_; lean_object* v___x_809_; lean_object* v___f_810_; lean_object* v___f_811_; lean_object* v___x_812_; uint8_t v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v_recvSelector_806_ = lean_ctor_get(v_inst_800_, 2);
lean_inc_ref(v_recvSelector_806_);
v_shutdown_807_ = lean_ctor_get(v_inst_800_, 4);
lean_inc_ref(v_shutdown_807_);
lean_dec_ref(v_inst_800_);
v___f_808_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__0));
v___x_809_ = lean_box_uint64(v_readSize_803_);
lean_inc(v_socket_801_);
v___f_810_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10___boxed), 8, 6);
lean_closure_set(v___f_810_, 0, v_timeout_802_);
lean_closure_set(v___f_810_, 1, v_connectionContext_804_);
lean_closure_set(v___f_810_, 2, v_recvSelector_806_);
lean_closure_set(v___f_810_, 3, v_socket_801_);
lean_closure_set(v___f_810_, 4, v___x_809_);
lean_closure_set(v___f_810_, 5, v___f_808_);
v___f_811_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__1));
v___x_812_ = lean_unsigned_to_nat(0u);
v___x_813_ = 0;
v___x_814_ = lean_apply_2(v_shutdown_807_, v_socket_801_, lean_box(0));
v___x_815_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_812_, v___x_813_, v___x_814_, v___f_811_);
v___x_816_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_812_, v___x_813_, v___x_815_, v___f_810_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___boxed(lean_object* v_inst_817_, lean_object* v_socket_818_, lean_object* v_timeout_819_, lean_object* v_readSize_820_, lean_object* v_connectionContext_821_, lean_object* v_a_822_){
_start:
{
uint64_t v_readSize_boxed_823_; lean_object* v_res_824_; 
v_readSize_boxed_823_ = lean_unbox_uint64(v_readSize_820_);
lean_dec_ref(v_readSize_820_);
v_res_824_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(v_inst_817_, v_socket_818_, v_timeout_819_, v_readSize_boxed_823_, v_connectionContext_821_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger(lean_object* v_00_u03b1_825_, lean_object* v_inst_826_, lean_object* v_socket_827_, lean_object* v_timeout_828_, uint64_t v_readSize_829_, lean_object* v_connectionContext_830_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(v_inst_826_, v_socket_827_, v_timeout_828_, v_readSize_829_, v_connectionContext_830_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___boxed(lean_object* v_00_u03b1_833_, lean_object* v_inst_834_, lean_object* v_socket_835_, lean_object* v_timeout_836_, lean_object* v_readSize_837_, lean_object* v_connectionContext_838_, lean_object* v_a_839_){
_start:
{
uint64_t v_readSize_boxed_840_; lean_object* v_res_841_; 
v_readSize_boxed_840_ = lean_unbox_uint64(v_readSize_837_);
lean_dec_ref(v_readSize_837_);
v_res_841_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger(v_00_u03b1_833_, v_inst_834_, v_socket_835_, v_timeout_836_, v_readSize_boxed_840_, v_connectionContext_838_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(uint8_t v_a_842_, lean_object* v_live_843_, lean_object* v_____r_844_){
_start:
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_846_ = lean_box(v_a_842_);
v___x_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_847_, 0, v___x_846_);
v___x_848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_848_, 0, v_live_843_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
v___x_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
v___x_850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_850_, 0, v___x_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0___boxed(lean_object* v_a_851_, lean_object* v_live_852_, lean_object* v_____r_853_, lean_object* v___y_854_){
_start:
{
uint8_t v_a_163__boxed_855_; lean_object* v_res_856_; 
v_a_163__boxed_855_ = lean_unbox(v_a_851_);
v_res_856_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(v_a_163__boxed_855_, v_live_852_, v_____r_853_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1(lean_object* v___f_857_, lean_object* v_x_858_){
_start:
{
if (lean_ptr_tag(v_x_858_) == 0)
{
lean_object* v_a_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_868_; 
lean_dec_ref(v___f_857_);
v_a_860_ = lean_ctor_get(v_x_858_, 0);
v_isSharedCheck_868_ = !lean_is_exclusive(v_x_858_);
if (v_isSharedCheck_868_ == 0)
{
v___x_862_ = v_x_858_;
v_isShared_863_ = v_isSharedCheck_868_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_a_860_);
lean_dec(v_x_858_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_868_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
lean_object* v___x_865_; 
if (v_isShared_863_ == 0)
{
v___x_865_ = v___x_862_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v_a_860_);
v___x_865_ = v_reuseFailAlloc_867_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
lean_object* v___x_866_; 
v___x_866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_866_, 0, v___x_865_);
return v___x_866_;
}
}
}
else
{
lean_object* v_a_869_; lean_object* v___x_870_; 
v_a_869_ = lean_ctor_get(v_x_858_, 0);
lean_inc(v_a_869_);
lean_dec_ref_known(v_x_858_, 1);
v___x_870_ = lean_apply_2(v___f_857_, v_a_869_, lean_box(0));
return v___x_870_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed(lean_object* v___f_871_, lean_object* v_x_872_, lean_object* v___y_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1(v___f_871_, v_x_872_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2(lean_object* v_live_875_, lean_object* v_env_876_, lean_object* v_inst_877_, lean_object* v_x_878_){
_start:
{
if (lean_ptr_tag(v_x_878_) == 0)
{
lean_object* v_a_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_888_; 
lean_dec_ref(v_inst_877_);
lean_dec_ref(v_env_876_);
lean_dec_ref(v_live_875_);
v_a_880_ = lean_ctor_get(v_x_878_, 0);
v_isSharedCheck_888_ = !lean_is_exclusive(v_x_878_);
if (v_isSharedCheck_888_ == 0)
{
v___x_882_ = v_x_878_;
v_isShared_883_ = v_isSharedCheck_888_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_a_880_);
lean_dec(v_x_878_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_888_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v___x_885_; 
if (v_isShared_883_ == 0)
{
v___x_885_ = v___x_882_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_a_880_);
v___x_885_ = v_reuseFailAlloc_887_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_886_; 
v___x_886_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_886_, 0, v___x_885_);
return v___x_886_;
}
}
}
else
{
lean_object* v_a_889_; lean_object* v___f_890_; uint8_t v___x_891_; 
v_a_889_ = lean_ctor_get(v_x_878_, 0);
lean_inc_n(v_a_889_, 2);
lean_dec_ref_known(v_x_878_, 1);
lean_inc_ref(v_live_875_);
v___f_890_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_890_, 0, v_a_889_);
lean_closure_set(v___f_890_, 1, v_live_875_);
v___x_891_ = lean_unbox(v_a_889_);
if (v___x_891_ == 0)
{
lean_object* v_handler_892_; lean_object* v_outbox_893_; lean_object* v___f_894_; lean_object* v___x_895_; lean_object* v___x_896_; uint8_t v___x_897_; lean_object* v___x_898_; 
lean_dec_ref(v_live_875_);
v_handler_892_ = lean_ctor_get(v_env_876_, 0);
lean_inc(v_handler_892_);
v_outbox_893_ = lean_ctor_get(v_env_876_, 4);
lean_inc_ref(v_outbox_893_);
lean_dec_ref(v_env_876_);
v___f_894_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_894_, 0, v___f_890_);
v___x_895_ = lean_unsigned_to_nat(0u);
v___x_896_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(v_inst_877_, v_handler_892_, v_outbox_893_);
lean_dec_ref(v_outbox_893_);
v___x_897_ = lean_unbox(v_a_889_);
lean_dec(v_a_889_);
v___x_898_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_895_, v___x_897_, v___x_896_, v___f_894_);
return v___x_898_;
}
else
{
lean_object* v___x_899_; uint8_t v___x_900_; lean_object* v___x_901_; 
lean_dec_ref(v___f_890_);
lean_dec_ref(v_inst_877_);
lean_dec_ref(v_env_876_);
v___x_899_ = lean_box(0);
v___x_900_ = lean_unbox(v_a_889_);
lean_dec(v_a_889_);
v___x_901_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(v___x_900_, v_live_875_, v___x_899_);
return v___x_901_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2___boxed(lean_object* v_live_902_, lean_object* v_env_903_, lean_object* v_inst_904_, lean_object* v_x_905_, lean_object* v___y_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2(v_live_902_, v_env_903_, v_inst_904_, v_x_905_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(lean_object* v_inst_908_, lean_object* v_env_909_, lean_object* v_live_910_, lean_object* v_write_911_){
_start:
{
lean_object* v___f_913_; lean_object* v___x_914_; uint8_t v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v___f_913_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_913_, 0, v_live_910_);
lean_closure_set(v___f_913_, 1, v_env_909_);
lean_closure_set(v___f_913_, 2, v_inst_908_);
v___x_914_ = lean_unsigned_to_nat(0u);
v___x_915_ = 0;
v___x_916_ = lean_apply_1(v_write_911_, lean_box(0));
v___x_917_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_914_, v___x_915_, v___x_916_, v___f_913_);
return v___x_917_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___boxed(lean_object* v_inst_918_, lean_object* v_env_919_, lean_object* v_live_920_, lean_object* v_write_921_, lean_object* v_a_922_){
_start:
{
lean_object* v_res_923_; 
v_res_923_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_918_, v_env_919_, v_live_920_, v_write_921_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written(lean_object* v_00_u03b1_924_, lean_object* v_00_u03c3_925_, lean_object* v_inst_926_, lean_object* v_env_927_, lean_object* v_live_928_, lean_object* v_write_929_){
_start:
{
lean_object* v___x_931_; 
v___x_931_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_926_, v_env_927_, v_live_928_, v_write_929_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___boxed(lean_object* v_00_u03b1_932_, lean_object* v_00_u03c3_933_, lean_object* v_inst_934_, lean_object* v_env_935_, lean_object* v_live_936_, lean_object* v_write_937_, lean_object* v_a_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written(v_00_u03b1_932_, v_00_u03c3_933_, v_inst_934_, v_env_935_, v_live_936_, v_write_937_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0(lean_object* v_x_940_){
_start:
{
uint8_t v___y_943_; 
if (lean_ptr_tag(v_x_940_) == 0)
{
lean_object* v___x_947_; 
v___x_947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_947_, 0, v_x_940_);
return v___x_947_;
}
else
{
lean_object* v_a_948_; uint8_t v___x_949_; 
v_a_948_ = lean_ctor_get(v_x_940_, 0);
lean_inc(v_a_948_);
lean_dec_ref_known(v_x_940_, 1);
v___x_949_ = lean_unbox(v_a_948_);
lean_dec(v_a_948_);
if (v___x_949_ == 0)
{
uint8_t v___x_950_; 
v___x_950_ = 1;
v___y_943_ = v___x_950_;
goto v___jp_942_;
}
else
{
uint8_t v___x_951_; 
v___x_951_ = 0;
v___y_943_ = v___x_951_;
goto v___jp_942_;
}
}
v___jp_942_:
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_944_ = lean_box(v___y_943_);
v___x_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_945_, 0, v___x_944_);
v___x_946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_946_, 0, v___x_945_);
return v___x_946_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0___boxed(lean_object* v_x_952_, lean_object* v___y_953_){
_start:
{
lean_object* v_res_954_; 
v_res_954_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0(v_x_952_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1(lean_object* v_outbox_955_, lean_object* v___f_956_, lean_object* v_____r_957_){
_start:
{
lean_object* v___x_959_; uint8_t v___x_960_; uint8_t v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_959_ = lean_unsigned_to_nat(0u);
v___x_960_ = 0;
v___x_961_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_955_);
v___x_962_ = lean_box(v___x_961_);
v___x_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
v___x_964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_964_, 0, v___x_963_);
v___x_965_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_959_, v___x_960_, v___x_964_, v___f_956_);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1___boxed(lean_object* v_outbox_966_, lean_object* v___f_967_, lean_object* v_____r_968_, lean_object* v___y_969_){
_start:
{
lean_object* v_res_970_; 
v_res_970_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1(v_outbox_966_, v___f_967_, v_____r_968_);
lean_dec_ref(v_outbox_966_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__2(lean_object* v_x_971_){
_start:
{
if (lean_ptr_tag(v_x_971_) == 0)
{
lean_object* v_a_972_; lean_object* v___x_973_; 
v_a_972_ = lean_ctor_get(v_x_971_, 0);
lean_inc(v_a_972_);
lean_dec_ref_known(v_x_971_, 1);
v___x_973_ = lean_task_pure(v_a_972_);
return v___x_973_;
}
else
{
lean_object* v_a_974_; 
v_a_974_ = lean_ctor_get(v_x_971_, 0);
lean_inc_ref(v_a_974_);
lean_dec_ref_known(v_x_971_, 1);
return v_a_974_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3(lean_object* v_a_975_, lean_object* v_requestStream_976_, lean_object* v_response_977_, lean_object* v_responseBody_978_, lean_object* v_continueAnswer_979_, lean_object* v_x_980_){
_start:
{
if (lean_ptr_tag(v_x_980_) == 0)
{
lean_object* v_a_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_990_; 
lean_dec(v_continueAnswer_979_);
lean_dec(v_responseBody_978_);
lean_dec_ref(v_response_977_);
lean_dec_ref(v_requestStream_976_);
lean_dec_ref(v_a_975_);
v_a_982_ = lean_ctor_get(v_x_980_, 0);
v_isSharedCheck_990_ = !lean_is_exclusive(v_x_980_);
if (v_isSharedCheck_990_ == 0)
{
v___x_984_ = v_x_980_;
v_isShared_985_ = v_isSharedCheck_990_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_a_982_);
lean_dec(v_x_980_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_990_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_987_; 
if (v_isShared_985_ == 0)
{
v___x_987_ = v___x_984_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v_a_982_);
v___x_987_ = v_reuseFailAlloc_989_;
goto v_reusejp_986_;
}
v_reusejp_986_:
{
lean_object* v___x_988_; 
v___x_988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_988_, 0, v___x_987_);
return v___x_988_;
}
}
}
else
{
lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1002_; 
v_isSharedCheck_1002_ = !lean_is_exclusive(v_x_980_);
if (v_isSharedCheck_1002_ == 0)
{
lean_object* v_unused_1003_; 
v_unused_1003_ = lean_ctor_get(v_x_980_, 0);
lean_dec(v_unused_1003_);
v___x_992_ = v_x_980_;
v_isShared_993_ = v_isSharedCheck_1002_;
goto v_resetjp_991_;
}
else
{
lean_dec(v_x_980_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1002_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_999_; 
v___x_994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_994_, 0, v_a_975_);
v___x_995_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_995_, 0, v_requestStream_976_);
lean_ctor_set(v___x_995_, 1, v_response_977_);
lean_ctor_set(v___x_995_, 2, v_responseBody_978_);
lean_ctor_set(v___x_995_, 3, v___x_994_);
lean_ctor_set(v___x_995_, 4, v_continueAnswer_979_);
v___x_996_ = lean_box(0);
v___x_997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_997_, 0, v___x_995_);
lean_ctor_set(v___x_997_, 1, v___x_996_);
if (v_isShared_993_ == 0)
{
lean_ctor_set(v___x_992_, 0, v___x_997_);
v___x_999_ = v___x_992_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_997_);
v___x_999_ = v_reuseFailAlloc_1001_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
lean_object* v___x_1000_; 
v___x_1000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1000_, 0, v___x_999_);
return v___x_1000_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3___boxed(lean_object* v_a_1004_, lean_object* v_requestStream_1005_, lean_object* v_response_1006_, lean_object* v_responseBody_1007_, lean_object* v_continueAnswer_1008_, lean_object* v_x_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v_res_1011_; 
v_res_1011_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3(v_a_1004_, v_requestStream_1005_, v_response_1006_, v_responseBody_1007_, v_continueAnswer_1008_, v_x_1009_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4(lean_object* v_requestStream_1012_, lean_object* v_response_1013_, lean_object* v_responseBody_1014_, lean_object* v_continueAnswer_1015_, lean_object* v_toFunctor_1016_, lean_object* v___x_1017_, lean_object* v_x_1018_){
_start:
{
if (lean_ptr_tag(v_x_1018_) == 0)
{
lean_object* v_a_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1028_; 
lean_dec(v___x_1017_);
lean_dec_ref(v_toFunctor_1016_);
lean_dec(v_continueAnswer_1015_);
lean_dec(v_responseBody_1014_);
lean_dec_ref(v_response_1013_);
lean_dec_ref(v_requestStream_1012_);
v_a_1020_ = lean_ctor_get(v_x_1018_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v_x_1018_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1022_ = v_x_1018_;
v_isShared_1023_ = v_isSharedCheck_1028_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_a_1020_);
lean_dec(v_x_1018_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1028_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___x_1025_; 
if (v_isShared_1023_ == 0)
{
v___x_1025_ = v___x_1022_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v_a_1020_);
v___x_1025_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
lean_object* v___x_1026_; 
v___x_1026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
return v___x_1026_;
}
}
}
else
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1044_; 
v_a_1029_ = lean_ctor_get(v_x_1018_, 0);
v_isSharedCheck_1044_ = !lean_is_exclusive(v_x_1018_);
if (v_isSharedCheck_1044_ == 0)
{
v___x_1031_ = v_x_1018_;
v_isShared_1032_ = v_isSharedCheck_1044_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v_x_1018_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1044_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___f_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1040_; 
lean_inc_ref(v_response_1013_);
lean_inc(v_a_1029_);
v___f_1033_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3___boxed), 7, 5);
lean_closure_set(v___f_1033_, 0, v_a_1029_);
lean_closure_set(v___f_1033_, 1, v_requestStream_1012_);
lean_closure_set(v___f_1033_, 2, v_response_1013_);
lean_closure_set(v___f_1033_, 3, v_responseBody_1014_);
lean_closure_set(v___f_1033_, 4, v_continueAnswer_1015_);
v___x_1034_ = lean_alloc_closure((void*)(l_Functor_discard), 4, 3);
lean_closure_set(v___x_1034_, 0, lean_box(0));
lean_closure_set(v___x_1034_, 1, lean_box(0));
lean_closure_set(v___x_1034_, 2, v_toFunctor_1016_);
v___x_1035_ = lean_alloc_closure((void*)(l_Std_Channel_send___boxed), 4, 2);
lean_closure_set(v___x_1035_, 0, lean_box(0));
lean_closure_set(v___x_1035_, 1, v_response_1013_);
v___x_1036_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_1036_, 0, lean_box(0));
lean_closure_set(v___x_1036_, 1, lean_box(0));
lean_closure_set(v___x_1036_, 2, lean_box(0));
lean_closure_set(v___x_1036_, 3, v___x_1034_);
lean_closure_set(v___x_1036_, 4, v___x_1035_);
v___x_1037_ = 0;
lean_inc(v___x_1017_);
v___x_1038_ = l_BaseIO_chainTask___redArg(v_a_1029_, v___x_1036_, v___x_1017_, v___x_1037_);
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 0, v___x_1038_);
v___x_1040_ = v___x_1031_;
goto v_reusejp_1039_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v___x_1038_);
v___x_1040_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1039_;
}
v_reusejp_1039_:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1040_);
v___x_1042_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1017_, v___x_1037_, v___x_1041_, v___f_1033_);
return v___x_1042_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4___boxed(lean_object* v_requestStream_1045_, lean_object* v_response_1046_, lean_object* v_responseBody_1047_, lean_object* v_continueAnswer_1048_, lean_object* v_toFunctor_1049_, lean_object* v___x_1050_, lean_object* v_x_1051_, lean_object* v___y_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4(v_requestStream_1045_, v_response_1046_, v_responseBody_1047_, v_continueAnswer_1048_, v_toFunctor_1049_, v___x_1050_, v_x_1051_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__5(lean_object* v_x_1054_){
_start:
{
if (lean_ptr_tag(v_x_1054_) == 0)
{
lean_object* v_a_1055_; lean_object* v___x_1056_; 
v_a_1055_ = lean_ctor_get(v_x_1054_, 0);
lean_inc(v_a_1055_);
lean_dec_ref_known(v_x_1054_, 1);
v___x_1056_ = lean_task_pure(v_a_1055_);
return v___x_1056_;
}
else
{
lean_object* v_a_1057_; 
v_a_1057_ = lean_ctor_get(v_x_1054_, 0);
lean_inc_ref(v_a_1057_);
lean_dec_ref_known(v_x_1054_, 1);
return v_a_1057_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6(lean_object* v_a_1058_, lean_object* v_x_1059_){
_start:
{
if (lean_ptr_tag(v_x_1059_) == 0)
{
uint8_t v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
lean_dec_ref_known(v_x_1059_, 1);
v___x_1061_ = 0;
v___x_1062_ = lean_box(0);
v___x_1063_ = lean_box(v___x_1061_);
v___x_1064_ = l_Std_Channel_send___redArg(v_a_1058_, v___x_1063_);
lean_dec_ref(v___x_1064_);
return v___x_1062_;
}
else
{
lean_object* v_a_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v_a_1065_ = lean_ctor_get(v_x_1059_, 0);
lean_inc(v_a_1065_);
lean_dec_ref_known(v_x_1059_, 1);
v___x_1066_ = lean_box(0);
v___x_1067_ = l_Std_Channel_send___redArg(v_a_1058_, v_a_1065_);
lean_dec_ref(v___x_1067_);
return v___x_1066_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6___boxed(lean_object* v_a_1068_, lean_object* v_x_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v_res_1071_; 
v_res_1071_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6(v_a_1068_, v_x_1069_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7(lean_object* v_live_1072_, lean_object* v_a_1073_, lean_object* v_x_1074_){
_start:
{
if (lean_ptr_tag(v_x_1074_) == 0)
{
lean_object* v_a_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1084_; 
lean_dec_ref(v_a_1073_);
lean_dec_ref(v_live_1072_);
v_a_1076_ = lean_ctor_get(v_x_1074_, 0);
v_isSharedCheck_1084_ = !lean_is_exclusive(v_x_1074_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1078_ = v_x_1074_;
v_isShared_1079_ = v_isSharedCheck_1084_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_a_1076_);
lean_dec(v_x_1074_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1084_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1081_; 
if (v_isShared_1079_ == 0)
{
v___x_1081_ = v___x_1078_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v_a_1076_);
v___x_1081_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
lean_object* v___x_1082_; 
v___x_1082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1082_, 0, v___x_1081_);
return v___x_1082_;
}
}
}
else
{
lean_object* v___x_1086_; uint8_t v_isShared_1087_; uint8_t v_isSharedCheck_1107_; 
v_isSharedCheck_1107_ = !lean_is_exclusive(v_x_1074_);
if (v_isSharedCheck_1107_ == 0)
{
lean_object* v_unused_1108_; 
v_unused_1108_ = lean_ctor_get(v_x_1074_, 0);
lean_dec(v_unused_1108_);
v___x_1086_ = v_x_1074_;
v_isShared_1087_ = v_isSharedCheck_1107_;
goto v_resetjp_1085_;
}
else
{
lean_dec(v_x_1074_);
v___x_1086_ = lean_box(0);
v_isShared_1087_ = v_isSharedCheck_1107_;
goto v_resetjp_1085_;
}
v_resetjp_1085_:
{
lean_object* v_requestStream_1088_; lean_object* v_response_1089_; lean_object* v_responseBody_1090_; lean_object* v_handlerTask_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1105_; 
v_requestStream_1088_ = lean_ctor_get(v_live_1072_, 0);
v_response_1089_ = lean_ctor_get(v_live_1072_, 1);
v_responseBody_1090_ = lean_ctor_get(v_live_1072_, 2);
v_handlerTask_1091_ = lean_ctor_get(v_live_1072_, 3);
v_isSharedCheck_1105_ = !lean_is_exclusive(v_live_1072_);
if (v_isSharedCheck_1105_ == 0)
{
lean_object* v_unused_1106_; 
v_unused_1106_ = lean_ctor_get(v_live_1072_, 4);
lean_dec(v_unused_1106_);
v___x_1093_ = v_live_1072_;
v_isShared_1094_ = v_isSharedCheck_1105_;
goto v_resetjp_1092_;
}
else
{
lean_inc(v_handlerTask_1091_);
lean_inc(v_responseBody_1090_);
lean_inc(v_response_1089_);
lean_inc(v_requestStream_1088_);
lean_dec(v_live_1072_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1105_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___x_1095_; lean_object* v___x_1097_; 
v___x_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1095_, 0, v_a_1073_);
if (v_isShared_1094_ == 0)
{
lean_ctor_set(v___x_1093_, 4, v___x_1095_);
v___x_1097_ = v___x_1093_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v_requestStream_1088_);
lean_ctor_set(v_reuseFailAlloc_1104_, 1, v_response_1089_);
lean_ctor_set(v_reuseFailAlloc_1104_, 2, v_responseBody_1090_);
lean_ctor_set(v_reuseFailAlloc_1104_, 3, v_handlerTask_1091_);
lean_ctor_set(v_reuseFailAlloc_1104_, 4, v___x_1095_);
v___x_1097_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1101_; 
v___x_1098_ = lean_box(0);
v___x_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1097_);
lean_ctor_set(v___x_1099_, 1, v___x_1098_);
if (v_isShared_1087_ == 0)
{
lean_ctor_set(v___x_1086_, 0, v___x_1099_);
v___x_1101_ = v___x_1086_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v___x_1099_);
v___x_1101_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
lean_object* v___x_1102_; 
v___x_1102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1101_);
return v___x_1102_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7___boxed(lean_object* v_live_1109_, lean_object* v_a_1110_, lean_object* v_x_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v_res_1113_; 
v_res_1113_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7(v_live_1109_, v_a_1110_, v_x_1111_);
return v_res_1113_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8(lean_object* v___f_1114_, lean_object* v___x_1115_, lean_object* v___f_1116_, lean_object* v_x_1117_){
_start:
{
if (lean_ptr_tag(v_x_1117_) == 0)
{
lean_object* v_a_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1127_; 
lean_dec_ref(v___f_1116_);
lean_dec(v___x_1115_);
lean_dec_ref(v___f_1114_);
v_a_1119_ = lean_ctor_get(v_x_1117_, 0);
v_isSharedCheck_1127_ = !lean_is_exclusive(v_x_1117_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1121_ = v_x_1117_;
v_isShared_1122_ = v_isSharedCheck_1127_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_a_1119_);
lean_dec(v_x_1117_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1127_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1124_; 
if (v_isShared_1122_ == 0)
{
v___x_1124_ = v___x_1121_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v_a_1119_);
v___x_1124_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
lean_object* v___x_1125_; 
v___x_1125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1125_, 0, v___x_1124_);
return v___x_1125_;
}
}
}
else
{
lean_object* v_a_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1139_; 
v_a_1128_ = lean_ctor_get(v_x_1117_, 0);
v_isSharedCheck_1139_ = !lean_is_exclusive(v_x_1117_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1130_ = v_x_1117_;
v_isShared_1131_ = v_isSharedCheck_1139_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_a_1128_);
lean_dec(v_x_1117_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1139_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
uint8_t v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1135_; 
v___x_1132_ = 0;
lean_inc(v___x_1115_);
v___x_1133_ = l_BaseIO_chainTask___redArg(v_a_1128_, v___f_1114_, v___x_1115_, v___x_1132_);
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 0, v___x_1133_);
v___x_1135_ = v___x_1130_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v___x_1133_);
v___x_1135_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; 
v___x_1136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1136_, 0, v___x_1135_);
v___x_1137_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1115_, v___x_1132_, v___x_1136_, v___f_1116_);
return v___x_1137_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8___boxed(lean_object* v___f_1140_, lean_object* v___x_1141_, lean_object* v___f_1142_, lean_object* v_x_1143_, lean_object* v___y_1144_){
_start:
{
lean_object* v_res_1145_; 
v_res_1145_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8(v___f_1140_, v___x_1141_, v___f_1142_, v_x_1143_);
return v_res_1145_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9(lean_object* v_inst_1146_, lean_object* v_env_1147_, lean_object* v_live_1148_, lean_object* v_head_1149_, lean_object* v___f_1150_, lean_object* v_x_1151_){
_start:
{
if (lean_ptr_tag(v_x_1151_) == 0)
{
lean_object* v_a_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1161_; 
lean_dec_ref(v___f_1150_);
lean_dec_ref(v_head_1149_);
lean_dec_ref(v_live_1148_);
lean_dec_ref(v_env_1147_);
lean_dec_ref(v_inst_1146_);
v_a_1153_ = lean_ctor_get(v_x_1151_, 0);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_x_1151_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1155_ = v_x_1151_;
v_isShared_1156_ = v_isSharedCheck_1161_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_a_1153_);
lean_dec(v_x_1151_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1161_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1158_; 
if (v_isShared_1156_ == 0)
{
v___x_1158_ = v___x_1155_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_a_1153_);
v___x_1158_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
lean_object* v___x_1159_; 
v___x_1159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
return v___x_1159_;
}
}
}
else
{
lean_object* v_a_1162_; lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1183_; 
v_a_1162_ = lean_ctor_get(v_x_1151_, 0);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_x_1151_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1164_ = v_x_1151_;
v_isShared_1165_ = v_isSharedCheck_1183_;
goto v_resetjp_1163_;
}
else
{
lean_inc(v_a_1162_);
lean_dec(v_x_1151_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1183_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v_onContinue_1166_; lean_object* v_handler_1167_; lean_object* v___f_1168_; lean_object* v___f_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___f_1172_; uint8_t v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1179_; 
v_onContinue_1166_ = lean_ctor_get(v_inst_1146_, 3);
lean_inc_ref(v_onContinue_1166_);
lean_dec_ref(v_inst_1146_);
v_handler_1167_ = lean_ctor_get(v_env_1147_, 0);
lean_inc(v_handler_1167_);
lean_dec_ref(v_env_1147_);
lean_inc(v_a_1162_);
v___f_1168_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_1168_, 0, v_a_1162_);
v___f_1169_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_1169_, 0, v_live_1148_);
lean_closure_set(v___f_1169_, 1, v_a_1162_);
v___x_1170_ = lean_apply_2(v_onContinue_1166_, v_handler_1167_, v_head_1149_);
v___x_1171_ = lean_unsigned_to_nat(0u);
v___f_1172_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_1172_, 0, v___f_1168_);
lean_closure_set(v___f_1172_, 1, v___x_1171_);
lean_closure_set(v___f_1172_, 2, v___f_1169_);
v___x_1173_ = 0;
v___x_1174_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1174_, 0, lean_box(0));
lean_closure_set(v___x_1174_, 1, v___x_1170_);
v___x_1175_ = lean_io_as_task(v___x_1174_, v___x_1171_);
v___x_1176_ = 1;
v___x_1177_ = lean_task_bind(v___x_1175_, v___f_1150_, v___x_1171_, v___x_1176_);
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 0, v___x_1177_);
v___x_1179_ = v___x_1164_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v___x_1177_);
v___x_1179_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
v___x_1181_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1171_, v___x_1173_, v___x_1180_, v___f_1172_);
return v___x_1181_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9___boxed(lean_object* v_inst_1184_, lean_object* v_env_1185_, lean_object* v_live_1186_, lean_object* v_head_1187_, lean_object* v___f_1188_, lean_object* v_x_1189_, lean_object* v___y_1190_){
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9(v_inst_1184_, v_env_1185_, v_live_1186_, v_head_1187_, v___f_1188_, v_x_1189_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10(lean_object* v_live_1192_, lean_object* v_x_1193_){
_start:
{
if (lean_ptr_tag(v_x_1193_) == 0)
{
lean_object* v_a_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1203_; 
lean_dec_ref(v_live_1192_);
v_a_1195_ = lean_ctor_get(v_x_1193_, 0);
v_isSharedCheck_1203_ = !lean_is_exclusive(v_x_1193_);
if (v_isSharedCheck_1203_ == 0)
{
v___x_1197_ = v_x_1193_;
v_isShared_1198_ = v_isSharedCheck_1203_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_a_1195_);
lean_dec(v_x_1193_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1203_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v___x_1200_; 
if (v_isShared_1198_ == 0)
{
v___x_1200_ = v___x_1197_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_a_1195_);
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
else
{
lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1213_; 
v_isSharedCheck_1213_ = !lean_is_exclusive(v_x_1193_);
if (v_isSharedCheck_1213_ == 0)
{
lean_object* v_unused_1214_; 
v_unused_1214_ = lean_ctor_get(v_x_1193_, 0);
lean_dec(v_unused_1214_);
v___x_1205_ = v_x_1193_;
v_isShared_1206_ = v_isSharedCheck_1213_;
goto v_resetjp_1204_;
}
else
{
lean_dec(v_x_1193_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1213_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1210_; 
v___x_1207_ = lean_box(0);
v___x_1208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1208_, 0, v_live_1192_);
lean_ctor_set(v___x_1208_, 1, v___x_1207_);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 0, v___x_1208_);
v___x_1210_ = v___x_1205_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v___x_1208_);
v___x_1210_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
lean_object* v___x_1211_; 
v___x_1211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1210_);
return v___x_1211_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed(lean_object* v_live_1215_, lean_object* v_x_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v_res_1218_; 
v_res_1218_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10(v_live_1215_, v_x_1216_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11(lean_object* v___x_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v___x_1222_; lean_object* v_pendingProducer_1223_; lean_object* v_pendingConsumer_1224_; lean_object* v_interestWaiter_1225_; lean_object* v_closedWaiter_1226_; lean_object* v_ended_1227_; lean_object* v_pendingIncomplete_1228_; uint8_t v_closeAfterProducer_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1238_; 
v___x_1222_ = lean_st_ref_take(v___y_1220_);
v_pendingProducer_1223_ = lean_ctor_get(v___x_1222_, 0);
v_pendingConsumer_1224_ = lean_ctor_get(v___x_1222_, 1);
v_interestWaiter_1225_ = lean_ctor_get(v___x_1222_, 2);
v_closedWaiter_1226_ = lean_ctor_get(v___x_1222_, 3);
v_ended_1227_ = lean_ctor_get(v___x_1222_, 4);
v_pendingIncomplete_1228_ = lean_ctor_get(v___x_1222_, 6);
v_closeAfterProducer_1229_ = lean_ctor_get_uint8(v___x_1222_, sizeof(void*)*7);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1238_ == 0)
{
lean_object* v_unused_1239_; 
v_unused_1239_ = lean_ctor_get(v___x_1222_, 5);
lean_dec(v_unused_1239_);
v___x_1231_ = v___x_1222_;
v_isShared_1232_ = v_isSharedCheck_1238_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_pendingIncomplete_1228_);
lean_inc(v_ended_1227_);
lean_inc(v_closedWaiter_1226_);
lean_inc(v_interestWaiter_1225_);
lean_inc(v_pendingConsumer_1224_);
lean_inc(v_pendingProducer_1223_);
lean_dec(v___x_1222_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1238_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1234_; 
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 5, v___x_1219_);
v___x_1234_ = v___x_1231_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_pendingProducer_1223_);
lean_ctor_set(v_reuseFailAlloc_1237_, 1, v_pendingConsumer_1224_);
lean_ctor_set(v_reuseFailAlloc_1237_, 2, v_interestWaiter_1225_);
lean_ctor_set(v_reuseFailAlloc_1237_, 3, v_closedWaiter_1226_);
lean_ctor_set(v_reuseFailAlloc_1237_, 4, v_ended_1227_);
lean_ctor_set(v_reuseFailAlloc_1237_, 5, v___x_1219_);
lean_ctor_set(v_reuseFailAlloc_1237_, 6, v_pendingIncomplete_1228_);
lean_ctor_set_uint8(v_reuseFailAlloc_1237_, sizeof(void*)*7, v_closeAfterProducer_1229_);
v___x_1234_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1235_ = lean_st_ref_put(v___y_1220_, v___x_1234_);
v___x_1236_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_1236_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11___boxed(lean_object* v___x_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11(v___x_1240_, v___y_1241_);
lean_dec(v___y_1241_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13(lean_object* v_env_1244_, lean_object* v_inst_1245_, lean_object* v_x_1246_){
_start:
{
if (lean_ptr_tag(v_x_1246_) == 0)
{
lean_object* v_a_1248_; lean_object* v_handler_1249_; lean_object* v___x_1250_; 
v_a_1248_ = lean_ctor_get(v_x_1246_, 0);
lean_inc(v_a_1248_);
lean_dec_ref_known(v_x_1246_, 1);
v_handler_1249_ = lean_ctor_get(v_env_1244_, 0);
lean_inc(v_handler_1249_);
lean_dec_ref(v_env_1244_);
v___x_1250_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_1245_, v_handler_1249_, v_a_1248_);
return v___x_1250_;
}
else
{
lean_object* v___x_1251_; 
lean_dec_ref(v_inst_1245_);
lean_dec_ref(v_env_1244_);
v___x_1251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1251_, 0, v_x_1246_);
return v___x_1251_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13___boxed(lean_object* v_env_1252_, lean_object* v_inst_1253_, lean_object* v_x_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13(v_env_1252_, v_inst_1253_, v_x_1254_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14(lean_object* v_live_1257_, lean_object* v_a_1258_, lean_object* v_x_1259_){
_start:
{
if (lean_ptr_tag(v_x_1259_) == 0)
{
lean_object* v_a_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1269_; 
lean_dec_ref(v_a_1258_);
lean_dec_ref(v_live_1257_);
v_a_1261_ = lean_ctor_get(v_x_1259_, 0);
v_isSharedCheck_1269_ = !lean_is_exclusive(v_x_1259_);
if (v_isSharedCheck_1269_ == 0)
{
v___x_1263_ = v_x_1259_;
v_isShared_1264_ = v_isSharedCheck_1269_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_a_1261_);
lean_dec(v_x_1259_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1269_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v___x_1266_; 
if (v_isShared_1264_ == 0)
{
v___x_1266_ = v___x_1263_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v_a_1261_);
v___x_1266_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1267_; 
v___x_1267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
return v___x_1267_;
}
}
}
else
{
lean_object* v_a_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1292_; 
v_a_1270_ = lean_ctor_get(v_x_1259_, 0);
v_isSharedCheck_1292_ = !lean_is_exclusive(v_x_1259_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1272_ = v_x_1259_;
v_isShared_1273_ = v_isSharedCheck_1292_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_a_1270_);
lean_dec(v_x_1259_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1292_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v_responseBody_1274_; lean_object* v_handlerTask_1275_; lean_object* v_continueAnswer_1276_; lean_object* v___x_1278_; uint8_t v_isShared_1279_; uint8_t v_isSharedCheck_1289_; 
v_responseBody_1274_ = lean_ctor_get(v_live_1257_, 2);
v_handlerTask_1275_ = lean_ctor_get(v_live_1257_, 3);
v_continueAnswer_1276_ = lean_ctor_get(v_live_1257_, 4);
v_isSharedCheck_1289_ = !lean_is_exclusive(v_live_1257_);
if (v_isSharedCheck_1289_ == 0)
{
lean_object* v_unused_1290_; lean_object* v_unused_1291_; 
v_unused_1290_ = lean_ctor_get(v_live_1257_, 1);
lean_dec(v_unused_1290_);
v_unused_1291_ = lean_ctor_get(v_live_1257_, 0);
lean_dec(v_unused_1291_);
v___x_1278_ = v_live_1257_;
v_isShared_1279_ = v_isSharedCheck_1289_;
goto v_resetjp_1277_;
}
else
{
lean_inc(v_continueAnswer_1276_);
lean_inc(v_handlerTask_1275_);
lean_inc(v_responseBody_1274_);
lean_dec(v_live_1257_);
v___x_1278_ = lean_box(0);
v_isShared_1279_ = v_isSharedCheck_1289_;
goto v_resetjp_1277_;
}
v_resetjp_1277_:
{
lean_object* v___x_1281_; 
if (v_isShared_1279_ == 0)
{
lean_ctor_set(v___x_1278_, 1, v_a_1270_);
lean_ctor_set(v___x_1278_, 0, v_a_1258_);
v___x_1281_ = v___x_1278_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v_a_1258_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_a_1270_);
lean_ctor_set(v_reuseFailAlloc_1288_, 2, v_responseBody_1274_);
lean_ctor_set(v_reuseFailAlloc_1288_, 3, v_handlerTask_1275_);
lean_ctor_set(v_reuseFailAlloc_1288_, 4, v_continueAnswer_1276_);
v___x_1281_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1285_; 
v___x_1282_ = lean_box(0);
v___x_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1281_);
lean_ctor_set(v___x_1283_, 1, v___x_1282_);
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 0, v___x_1283_);
v___x_1285_ = v___x_1272_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v___x_1283_);
v___x_1285_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1284_;
}
v_reusejp_1284_:
{
lean_object* v___x_1286_; 
v___x_1286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1286_, 0, v___x_1285_);
return v___x_1286_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14___boxed(lean_object* v_live_1293_, lean_object* v_a_1294_, lean_object* v_x_1295_, lean_object* v___y_1296_){
_start:
{
lean_object* v_res_1297_; 
v_res_1297_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14(v_live_1293_, v_a_1294_, v_x_1295_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12(lean_object* v_live_1298_, lean_object* v_x_1299_){
_start:
{
if (lean_ptr_tag(v_x_1299_) == 0)
{
lean_object* v_a_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1309_; 
lean_dec_ref(v_live_1298_);
v_a_1301_ = lean_ctor_get(v_x_1299_, 0);
v_isSharedCheck_1309_ = !lean_is_exclusive(v_x_1299_);
if (v_isSharedCheck_1309_ == 0)
{
v___x_1303_ = v_x_1299_;
v_isShared_1304_ = v_isSharedCheck_1309_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_a_1301_);
lean_dec(v_x_1299_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1309_;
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
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v_a_1301_);
v___x_1306_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1306_);
return v___x_1307_;
}
}
}
else
{
lean_object* v_a_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1324_; 
v_a_1310_ = lean_ctor_get(v_x_1299_, 0);
v_isSharedCheck_1324_ = !lean_is_exclusive(v_x_1299_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1312_ = v_x_1299_;
v_isShared_1313_ = v_isSharedCheck_1324_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_a_1310_);
lean_dec(v_x_1299_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1324_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v___f_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; uint8_t v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1320_; 
v___f_1314_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14___boxed), 4, 2);
lean_closure_set(v___f_1314_, 0, v_live_1298_);
lean_closure_set(v___f_1314_, 1, v_a_1310_);
v___x_1315_ = lean_box(0);
v___x_1316_ = lean_unsigned_to_nat(0u);
v___x_1317_ = 0;
v___x_1318_ = l_Std_CloseableChannel_new___redArg(v___x_1315_);
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 0, v___x_1318_);
v___x_1320_ = v___x_1312_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v___x_1318_);
v___x_1320_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
v___x_1322_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1316_, v___x_1317_, v___x_1321_, v___f_1314_);
return v___x_1322_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12___boxed(lean_object* v_live_1325_, lean_object* v_x_1326_, lean_object* v___y_1327_){
_start:
{
lean_object* v_res_1328_; 
v_res_1328_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12(v_live_1325_, v_x_1326_);
return v_res_1328_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(lean_object* v_requestStream_1329_, lean_object* v_response_1330_, lean_object* v_handlerTask_1331_, lean_object* v_continueAnswer_1332_, lean_object* v_____r_1333_){
_start:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1335_ = lean_box(0);
v___x_1336_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1336_, 0, v_requestStream_1329_);
lean_ctor_set(v___x_1336_, 1, v_response_1330_);
lean_ctor_set(v___x_1336_, 2, v___x_1335_);
lean_ctor_set(v___x_1336_, 3, v_handlerTask_1331_);
lean_ctor_set(v___x_1336_, 4, v_continueAnswer_1332_);
v___x_1337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1336_);
lean_ctor_set(v___x_1337_, 1, v___x_1335_);
v___x_1338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1337_);
v___x_1339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15___boxed(lean_object* v_requestStream_1340_, lean_object* v_response_1341_, lean_object* v_handlerTask_1342_, lean_object* v_continueAnswer_1343_, lean_object* v_____r_1344_, lean_object* v___y_1345_){
_start:
{
lean_object* v_res_1346_; 
v_res_1346_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(v_requestStream_1340_, v_response_1341_, v_handlerTask_1342_, v_continueAnswer_1343_, v_____r_1344_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17(lean_object* v_close_1347_, lean_object* v_val_1348_, lean_object* v___f_1349_, lean_object* v___f_1350_, lean_object* v_x_1351_){
_start:
{
if (lean_ptr_tag(v_x_1351_) == 0)
{
lean_object* v_a_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1361_; 
lean_dec_ref(v___f_1350_);
lean_dec_ref(v___f_1349_);
lean_dec(v_val_1348_);
lean_dec_ref(v_close_1347_);
v_a_1353_ = lean_ctor_get(v_x_1351_, 0);
v_isSharedCheck_1361_ = !lean_is_exclusive(v_x_1351_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1355_ = v_x_1351_;
v_isShared_1356_ = v_isSharedCheck_1361_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_a_1353_);
lean_dec(v_x_1351_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1361_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
lean_object* v___x_1358_; 
if (v_isShared_1356_ == 0)
{
v___x_1358_ = v___x_1355_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v_a_1353_);
v___x_1358_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
lean_object* v___x_1359_; 
v___x_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1358_);
return v___x_1359_;
}
}
}
else
{
lean_object* v_a_1362_; uint8_t v___x_1363_; 
v_a_1362_ = lean_ctor_get(v_x_1351_, 0);
lean_inc(v_a_1362_);
lean_dec_ref_known(v_x_1351_, 1);
v___x_1363_ = lean_unbox(v_a_1362_);
if (v___x_1363_ == 0)
{
lean_object* v___x_1364_; lean_object* v___x_1365_; uint8_t v___x_1366_; lean_object* v___x_1367_; 
lean_dec_ref(v___f_1350_);
v___x_1364_ = lean_unsigned_to_nat(0u);
v___x_1365_ = lean_apply_2(v_close_1347_, v_val_1348_, lean_box(0));
v___x_1366_ = lean_unbox(v_a_1362_);
lean_dec(v_a_1362_);
v___x_1367_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1364_, v___x_1366_, v___x_1365_, v___f_1349_);
return v___x_1367_;
}
else
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
lean_dec(v_a_1362_);
lean_dec_ref(v___f_1349_);
lean_dec(v_val_1348_);
lean_dec_ref(v_close_1347_);
v___x_1368_ = lean_box(0);
v___x_1369_ = lean_apply_2(v___f_1350_, v___x_1368_, lean_box(0));
return v___x_1369_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17___boxed(lean_object* v_close_1370_, lean_object* v_val_1371_, lean_object* v___f_1372_, lean_object* v___f_1373_, lean_object* v_x_1374_, lean_object* v___y_1375_){
_start:
{
lean_object* v_res_1376_; 
v_res_1376_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17(v_close_1370_, v_val_1371_, v___f_1372_, v___f_1373_, v_x_1374_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(lean_object* v_live_1377_, lean_object* v_____r_1378_){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1380_ = lean_box(0);
v___x_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1381_, 0, v_live_1377_);
lean_ctor_set(v___x_1381_, 1, v___x_1380_);
v___x_1382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
v___x_1383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed(lean_object* v_live_1384_, lean_object* v_____r_1385_, lean_object* v___y_1386_){
_start:
{
lean_object* v_res_1387_; 
v_res_1387_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(v_live_1384_, v_____r_1385_);
return v_res_1387_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18(lean_object* v_inst_1388_, lean_object* v_____do__lift_1389_){
_start:
{
if (lean_ptr_tag(v_____do__lift_1389_) == 1)
{
lean_object* v_a_1391_; lean_object* v_close_1392_; lean_object* v_body_1393_; lean_object* v___x_1394_; 
v_a_1391_ = lean_ctor_get(v_____do__lift_1389_, 0);
lean_inc(v_a_1391_);
lean_dec_ref_known(v_____do__lift_1389_, 1);
v_close_1392_ = lean_ctor_get(v_inst_1388_, 1);
lean_inc_ref(v_close_1392_);
lean_dec_ref(v_inst_1388_);
v_body_1393_ = lean_ctor_get(v_a_1391_, 1);
lean_inc(v_body_1393_);
lean_dec(v_a_1391_);
v___x_1394_ = lean_apply_2(v_close_1392_, v_body_1393_, lean_box(0));
return v___x_1394_;
}
else
{
lean_object* v___x_1395_; 
lean_dec_ref(v_____do__lift_1389_);
lean_dec_ref(v_inst_1388_);
v___x_1395_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_1395_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18___boxed(lean_object* v_inst_1396_, lean_object* v_____do__lift_1397_, lean_object* v___y_1398_){
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18(v_inst_1396_, v_____do__lift_1397_);
return v_res_1399_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3(void){
_start:
{
lean_object* v___x_1403_; 
v___x_1403_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_1403_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4(void){
_start:
{
lean_object* v___x_1404_; 
v___x_1404_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v___x_1404_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8(void){
_start:
{
lean_object* v___x_1410_; lean_object* v___f_1411_; lean_object* v___f_1412_; 
v___x_1410_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4);
v___f_1411_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__7));
v___f_1412_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1412_, 0, v___f_1411_);
lean_closure_set(v___f_1412_, 1, v___x_1410_);
return v___f_1412_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(lean_object* v_inst_1414_, lean_object* v_inst_1415_, lean_object* v_inst_1416_, lean_object* v_env_1417_, lean_object* v_live_1418_, lean_object* v_x_1419_){
_start:
{
lean_object* v___x_1421_; 
v___x_1421_ = l_instMonadBaseIO;
switch(lean_obj_tag(v_x_1419_))
{
case 0:
{
lean_object* v_data_1422_; lean_object* v_outbox_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; 
lean_dec_ref(v_inst_1416_);
v_data_1422_ = lean_ctor_get(v_x_1419_, 0);
lean_inc_ref(v_data_1422_);
lean_dec_ref_known(v_x_1419_, 1);
v_outbox_1423_ = lean_ctor_get(v_env_1417_, 4);
v___x_1424_ = lean_unsigned_to_nat(65536u);
lean_inc_ref(v_outbox_1423_);
v___x_1425_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_push___boxed), 6, 5);
lean_closure_set(v___x_1425_, 0, lean_box(0));
lean_closure_set(v___x_1425_, 1, v_inst_1414_);
lean_closure_set(v___x_1425_, 2, v_outbox_1423_);
lean_closure_set(v___x_1425_, 3, v_data_1422_);
lean_closure_set(v___x_1425_, 4, v___x_1424_);
v___x_1426_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_1415_, v_env_1417_, v_live_1418_, v___x_1425_);
return v___x_1426_;
}
case 1:
{
lean_object* v_outbox_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; 
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1414_);
v_outbox_1427_ = lean_ctor_get(v_env_1417_, 4);
lean_inc_ref(v_outbox_1427_);
v___x_1428_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitWritten___boxed), 3, 2);
lean_closure_set(v___x_1428_, 0, lean_box(0));
lean_closure_set(v___x_1428_, 1, v_outbox_1427_);
v___x_1429_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_1415_, v_env_1417_, v_live_1418_, v___x_1428_);
return v___x_1429_;
}
case 2:
{
lean_object* v_outbox_1430_; lean_object* v___f_1431_; lean_object* v___f_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1414_);
v_outbox_1430_ = lean_ctor_get(v_env_1417_, 4);
v___f_1431_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__0));
lean_inc_ref_n(v_outbox_1430_, 2);
v___f_1432_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1432_, 0, v_outbox_1430_);
lean_closure_set(v___f_1432_, 1, v___f_1431_);
v___x_1433_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___boxed), 3, 2);
lean_closure_set(v___x_1433_, 0, lean_box(0));
lean_closure_set(v___x_1433_, 1, v_outbox_1430_);
v___x_1434_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_1434_, 0, lean_box(0));
lean_closure_set(v___x_1434_, 1, lean_box(0));
lean_closure_set(v___x_1434_, 2, lean_box(0));
lean_closure_set(v___x_1434_, 3, v___x_1433_);
lean_closure_set(v___x_1434_, 4, v___f_1432_);
v___x_1435_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_1415_, v_env_1417_, v_live_1418_, v___x_1434_);
return v___x_1435_;
}
case 3:
{
lean_object* v_toApplicative_1436_; lean_object* v_toFunctor_1437_; lean_object* v_head_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1465_; 
v_toApplicative_1436_ = lean_ctor_get(v___x_1421_, 0);
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1414_);
v_toFunctor_1437_ = lean_ctor_get(v_toApplicative_1436_, 0);
v_head_1438_ = lean_ctor_get(v_x_1419_, 0);
v_isSharedCheck_1465_ = !lean_is_exclusive(v_x_1419_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1440_ = v_x_1419_;
v_isShared_1441_ = v_isSharedCheck_1465_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_head_1438_);
lean_dec(v_x_1419_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1465_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v_onRequest_1442_; lean_object* v_handler_1443_; lean_object* v_extensions_1444_; lean_object* v_connectionContext_1445_; lean_object* v_requestStream_1446_; lean_object* v_response_1447_; lean_object* v_responseBody_1448_; lean_object* v_continueAnswer_1449_; lean_object* v___f_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___f_1454_; uint8_t v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; uint8_t v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1461_; 
v_onRequest_1442_ = lean_ctor_get(v_inst_1415_, 1);
lean_inc_ref(v_onRequest_1442_);
lean_dec_ref(v_inst_1415_);
v_handler_1443_ = lean_ctor_get(v_env_1417_, 0);
lean_inc(v_handler_1443_);
v_extensions_1444_ = lean_ctor_get(v_env_1417_, 2);
lean_inc(v_extensions_1444_);
v_connectionContext_1445_ = lean_ctor_get(v_env_1417_, 6);
lean_inc_ref(v_connectionContext_1445_);
lean_dec_ref(v_env_1417_);
v_requestStream_1446_ = lean_ctor_get(v_live_1418_, 0);
lean_inc_ref_n(v_requestStream_1446_, 2);
v_response_1447_ = lean_ctor_get(v_live_1418_, 1);
lean_inc_ref(v_response_1447_);
v_responseBody_1448_ = lean_ctor_get(v_live_1418_, 2);
lean_inc(v_responseBody_1448_);
v_continueAnswer_1449_ = lean_ctor_get(v_live_1418_, 4);
lean_inc(v_continueAnswer_1449_);
lean_dec_ref(v_live_1418_);
v___f_1450_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__1));
v___x_1451_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1451_, 0, v_head_1438_);
lean_ctor_set(v___x_1451_, 1, v_requestStream_1446_);
lean_ctor_set(v___x_1451_, 2, v_extensions_1444_);
v___x_1452_ = lean_apply_3(v_onRequest_1442_, v_handler_1443_, v___x_1451_, v_connectionContext_1445_);
v___x_1453_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_toFunctor_1437_);
v___f_1454_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4___boxed), 8, 6);
lean_closure_set(v___f_1454_, 0, v_requestStream_1446_);
lean_closure_set(v___f_1454_, 1, v_response_1447_);
lean_closure_set(v___f_1454_, 2, v_responseBody_1448_);
lean_closure_set(v___f_1454_, 3, v_continueAnswer_1449_);
lean_closure_set(v___f_1454_, 4, v_toFunctor_1437_);
lean_closure_set(v___f_1454_, 5, v___x_1453_);
v___x_1455_ = 0;
v___x_1456_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1456_, 0, lean_box(0));
lean_closure_set(v___x_1456_, 1, v___x_1452_);
v___x_1457_ = lean_io_as_task(v___x_1456_, v___x_1453_);
v___x_1458_ = 1;
v___x_1459_ = lean_task_bind(v___x_1457_, v___f_1450_, v___x_1453_, v___x_1458_);
if (v_isShared_1441_ == 0)
{
lean_ctor_set_tag(v___x_1440_, 1);
lean_ctor_set(v___x_1440_, 0, v___x_1459_);
v___x_1461_ = v___x_1440_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v___x_1459_);
v___x_1461_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
lean_object* v___x_1462_; lean_object* v___x_1463_; 
v___x_1462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1461_);
v___x_1463_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1453_, v___x_1455_, v___x_1462_, v___f_1454_);
return v___x_1463_;
}
}
}
case 4:
{
lean_object* v_head_1466_; lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1481_; 
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1414_);
v_head_1466_ = lean_ctor_get(v_x_1419_, 0);
v_isSharedCheck_1481_ = !lean_is_exclusive(v_x_1419_);
if (v_isSharedCheck_1481_ == 0)
{
v___x_1468_ = v_x_1419_;
v_isShared_1469_ = v_isSharedCheck_1481_;
goto v_resetjp_1467_;
}
else
{
lean_inc(v_head_1466_);
lean_dec(v_x_1419_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1481_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v___f_1470_; lean_object* v___f_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; uint8_t v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1477_; 
v___f_1470_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__2));
v___f_1471_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9___boxed), 7, 5);
lean_closure_set(v___f_1471_, 0, v_inst_1415_);
lean_closure_set(v___f_1471_, 1, v_env_1417_);
lean_closure_set(v___f_1471_, 2, v_live_1418_);
lean_closure_set(v___f_1471_, 3, v_head_1466_);
lean_closure_set(v___f_1471_, 4, v___f_1470_);
v___x_1472_ = lean_box(0);
v___x_1473_ = lean_unsigned_to_nat(0u);
v___x_1474_ = 0;
v___x_1475_ = l_Std_CloseableChannel_new___redArg(v___x_1472_);
if (v_isShared_1469_ == 0)
{
lean_ctor_set_tag(v___x_1468_, 1);
lean_ctor_set(v___x_1468_, 0, v___x_1475_);
v___x_1477_ = v___x_1468_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v___x_1475_);
v___x_1477_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
v___x_1479_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1473_, v___x_1474_, v___x_1478_, v___f_1471_);
return v___x_1479_;
}
}
}
case 5:
{
lean_object* v_size_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1500_; 
lean_dec_ref(v_env_1417_);
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
v_size_1482_ = lean_ctor_get(v_x_1419_, 0);
v_isSharedCheck_1500_ = !lean_is_exclusive(v_x_1419_);
if (v_isSharedCheck_1500_ == 0)
{
v___x_1484_ = v_x_1419_;
v_isShared_1485_ = v_isSharedCheck_1500_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_size_1482_);
lean_dec(v_x_1419_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1500_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v_requestStream_1486_; lean_object* v___f_1487_; lean_object* v___x_1489_; 
v_requestStream_1486_ = lean_ctor_get(v_live_1418_, 0);
lean_inc_ref(v_requestStream_1486_);
v___f_1487_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1487_, 0, v_live_1418_);
if (v_isShared_1485_ == 0)
{
lean_ctor_set_tag(v___x_1484_, 1);
v___x_1489_ = v___x_1484_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_size_1482_);
v___x_1489_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
lean_object* v___f_1490_; lean_object* v___x_1491_; uint8_t v___x_1492_; lean_object* v___x_1493_; lean_object* v___f_1494_; lean_object* v___f_1495_; lean_object* v___x_3141__overap_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___f_1490_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11___boxed), 3, 1);
lean_closure_set(v___f_1490_, 0, v___x_1489_);
v___x_1491_ = lean_unsigned_to_nat(0u);
v___x_1492_ = 0;
v___x_1493_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3);
v___f_1494_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8);
v___f_1495_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__9));
v___x_3141__overap_1496_ = l_Std_Mutex_atomically___redArg(v___x_1493_, v___f_1494_, v___f_1495_, v_requestStream_1486_, v___f_1490_);
v___x_1497_ = lean_apply_1(v___x_3141__overap_1496_, lean_box(0));
v___x_1498_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1491_, v___x_1492_, v___x_1497_, v___f_1487_);
return v___x_1498_;
}
}
}
case 6:
{
lean_object* v_chunk_1501_; uint8_t v_incomplete_1502_; uint8_t v_final_1503_; lean_object* v_requestStream_1504_; lean_object* v___f_1505_; lean_object* v___f_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1414_);
v_chunk_1501_ = lean_ctor_get(v_x_1419_, 0);
lean_inc_ref(v_chunk_1501_);
v_incomplete_1502_ = lean_ctor_get_uint8(v_x_1419_, sizeof(void*)*1);
v_final_1503_ = lean_ctor_get_uint8(v_x_1419_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_x_1419_, 1);
v_requestStream_1504_ = lean_ctor_get(v_live_1418_, 0);
lean_inc_ref(v_requestStream_1504_);
v___f_1505_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1505_, 0, v_live_1418_);
v___f_1506_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13___boxed), 4, 2);
lean_closure_set(v___f_1506_, 0, v_env_1417_);
lean_closure_set(v___f_1506_, 1, v_inst_1415_);
v___x_1507_ = lean_unsigned_to_nat(0u);
v___x_1508_ = 0;
v___x_1509_ = l_Std_Http_Body_Stream_offer(v_requestStream_1504_, v_chunk_1501_, v_incomplete_1502_, v_final_1503_);
v___x_1510_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1507_, v___x_1508_, v___x_1509_, v___f_1506_);
v___x_1511_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1507_, v___x_1508_, v___x_1510_, v___f_1505_);
return v___x_1511_;
}
case 7:
{
lean_object* v_reason_1512_; lean_object* v_requestStream_1513_; lean_object* v___f_1514_; lean_object* v___x_1515_; uint8_t v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
lean_dec_ref(v_env_1417_);
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
v_reason_1512_ = lean_ctor_get(v_x_1419_, 0);
lean_inc_ref(v_reason_1512_);
lean_dec_ref_known(v_x_1419_, 1);
v_requestStream_1513_ = lean_ctor_get(v_live_1418_, 0);
lean_inc_ref(v_requestStream_1513_);
v___f_1514_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1514_, 0, v_live_1418_);
v___x_1515_ = lean_unsigned_to_nat(0u);
v___x_1516_ = 0;
v___x_1517_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(v_requestStream_1513_, v_reason_1512_);
v___x_1518_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1515_, v___x_1516_, v___x_1517_, v___f_1514_);
return v___x_1518_;
}
case 8:
{
lean_object* v___f_1519_; lean_object* v___x_1520_; uint8_t v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; 
lean_dec_ref(v_env_1417_);
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
v___f_1519_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12___boxed), 3, 1);
lean_closure_set(v___f_1519_, 0, v_live_1418_);
v___x_1520_ = lean_unsigned_to_nat(0u);
v___x_1521_ = 0;
v___x_1522_ = l_Std_Http_Body_mkStream();
v___x_1523_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1520_, v___x_1521_, v___x_1522_, v___f_1519_);
return v___x_1523_;
}
case 9:
{
lean_object* v_requestStream_1524_; lean_object* v_response_1525_; lean_object* v_responseBody_1526_; lean_object* v_handlerTask_1527_; lean_object* v_continueAnswer_1528_; lean_object* v___f_1529_; 
lean_dec_ref(v_env_1417_);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
v_requestStream_1524_ = lean_ctor_get(v_live_1418_, 0);
lean_inc_ref_n(v_requestStream_1524_, 2);
v_response_1525_ = lean_ctor_get(v_live_1418_, 1);
lean_inc_ref_n(v_response_1525_, 2);
v_responseBody_1526_ = lean_ctor_get(v_live_1418_, 2);
lean_inc(v_responseBody_1526_);
v_handlerTask_1527_ = lean_ctor_get(v_live_1418_, 3);
lean_inc_n(v_handlerTask_1527_, 2);
v_continueAnswer_1528_ = lean_ctor_get(v_live_1418_, 4);
lean_inc_n(v_continueAnswer_1528_, 2);
lean_dec_ref(v_live_1418_);
v___f_1529_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15___boxed), 6, 4);
lean_closure_set(v___f_1529_, 0, v_requestStream_1524_);
lean_closure_set(v___f_1529_, 1, v_response_1525_);
lean_closure_set(v___f_1529_, 2, v_handlerTask_1527_);
lean_closure_set(v___f_1529_, 3, v_continueAnswer_1528_);
if (lean_obj_tag(v_responseBody_1526_) == 1)
{
lean_object* v_val_1530_; lean_object* v_close_1531_; lean_object* v_isClosed_1532_; lean_object* v___f_1533_; lean_object* v___f_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; 
lean_dec(v_continueAnswer_1528_);
lean_dec(v_handlerTask_1527_);
lean_dec_ref(v_response_1525_);
lean_dec_ref(v_requestStream_1524_);
v_val_1530_ = lean_ctor_get(v_responseBody_1526_, 0);
lean_inc_n(v_val_1530_, 2);
lean_dec_ref_known(v_responseBody_1526_, 1);
v_close_1531_ = lean_ctor_get(v_inst_1416_, 1);
lean_inc_ref(v_close_1531_);
v_isClosed_1532_ = lean_ctor_get(v_inst_1416_, 2);
lean_inc_ref(v_isClosed_1532_);
lean_dec_ref(v_inst_1416_);
lean_inc_ref(v___f_1529_);
v___f_1533_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1533_, 0, v___f_1529_);
v___f_1534_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17___boxed), 6, 4);
lean_closure_set(v___f_1534_, 0, v_close_1531_);
lean_closure_set(v___f_1534_, 1, v_val_1530_);
lean_closure_set(v___f_1534_, 2, v___f_1533_);
lean_closure_set(v___f_1534_, 3, v___f_1529_);
v___x_1535_ = lean_unsigned_to_nat(0u);
v___x_1536_ = 0;
v___x_1537_ = lean_apply_2(v_isClosed_1532_, v_val_1530_, lean_box(0));
v___x_1538_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1535_, v___x_1536_, v___x_1537_, v___f_1534_);
return v___x_1538_;
}
else
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
lean_dec_ref(v___f_1529_);
lean_dec(v_responseBody_1526_);
lean_dec_ref(v_inst_1416_);
v___x_1539_ = lean_box(0);
v___x_1540_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(v_requestStream_1524_, v_response_1525_, v_handlerTask_1527_, v_continueAnswer_1528_, v___x_1539_);
return v___x_1540_;
}
}
case 10:
{
lean_object* v_handlerTask_1541_; lean_object* v___f_1542_; 
lean_dec_ref(v_env_1417_);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
v_handlerTask_1541_ = lean_ctor_get(v_live_1418_, 3);
lean_inc_ref(v_live_1418_);
v___f_1542_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_1542_, 0, v_live_1418_);
if (lean_obj_tag(v_handlerTask_1541_) == 1)
{
lean_object* v_val_1543_; lean_object* v___f_1544_; lean_object* v___f_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; uint8_t v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
lean_inc_ref(v_handlerTask_1541_);
lean_dec_ref(v_live_1418_);
v_val_1543_ = lean_ctor_get(v_handlerTask_1541_, 0);
lean_inc(v_val_1543_);
lean_dec_ref_known(v_handlerTask_1541_, 1);
v___f_1544_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18___boxed), 3, 1);
lean_closure_set(v___f_1544_, 0, v_inst_1416_);
v___f_1545_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1545_, 0, v___f_1542_);
v___x_1546_ = lean_alloc_closure((void*)(l_Std_Async_Async_ofTask___boxed), 3, 2);
lean_closure_set(v___x_1546_, 0, lean_box(0));
lean_closure_set(v___x_1546_, 1, v_val_1543_);
v___x_1547_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_1547_, 0, lean_box(0));
lean_closure_set(v___x_1547_, 1, lean_box(0));
lean_closure_set(v___x_1547_, 2, lean_box(0));
lean_closure_set(v___x_1547_, 3, v___x_1546_);
lean_closure_set(v___x_1547_, 4, v___f_1544_);
v___x_1548_ = lean_unsigned_to_nat(0u);
v___x_1549_ = 0;
v___x_1550_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1550_, 0, lean_box(0));
lean_closure_set(v___x_1550_, 1, v___x_1547_);
v___x_1551_ = lean_io_as_task(v___x_1550_, v___x_1548_);
lean_dec_ref(v___x_1551_);
v___x_1552_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
v___x_1553_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1548_, v___x_1549_, v___x_1552_, v___f_1545_);
return v___x_1553_;
}
else
{
lean_object* v___x_1554_; lean_object* v___x_1555_; 
lean_dec_ref(v___f_1542_);
lean_dec_ref(v_inst_1416_);
v___x_1554_ = lean_box(0);
v___x_1555_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(v_live_1418_, v___x_1554_);
return v___x_1555_;
}
}
case 11:
{
lean_object* v_err_1556_; lean_object* v_handler_1557_; lean_object* v___f_1558_; lean_object* v___x_1559_; uint8_t v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; 
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1414_);
v_err_1556_ = lean_ctor_get(v_x_1419_, 0);
lean_inc(v_err_1556_);
lean_dec_ref_known(v_x_1419_, 1);
v_handler_1557_ = lean_ctor_get(v_env_1417_, 0);
lean_inc(v_handler_1557_);
lean_dec_ref(v_env_1417_);
v___f_1558_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1558_, 0, v_live_1418_);
v___x_1559_ = lean_unsigned_to_nat(0u);
v___x_1560_ = 0;
v___x_1561_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_1415_, v_handler_1557_, v_err_1556_);
v___x_1562_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1559_, v___x_1560_, v___x_1561_, v___f_1558_);
return v___x_1562_;
}
case 12:
{
uint8_t v_linger_1563_; lean_object* v___f_1564_; 
lean_dec_ref(v_inst_1416_);
lean_dec_ref(v_inst_1415_);
v_linger_1563_ = lean_ctor_get_uint8(v_x_1419_, 0);
lean_dec_ref_known(v_x_1419_, 0);
lean_inc_ref(v_live_1418_);
v___f_1564_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_1564_, 0, v_live_1418_);
if (v_linger_1563_ == 0)
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
lean_dec_ref(v___f_1564_);
lean_dec_ref(v_env_1417_);
lean_dec_ref(v_inst_1414_);
v___x_1565_ = lean_box(0);
v___x_1566_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(v_live_1418_, v___x_1565_);
return v___x_1566_;
}
else
{
lean_object* v_config_1567_; lean_object* v_socket_1568_; lean_object* v_serverContext_1569_; lean_object* v_lingeringTimeout_1570_; lean_object* v_maximumRecvSize_1571_; lean_object* v___f_1572_; uint64_t v___x_1573_; lean_object* v___x_1574_; uint8_t v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; 
lean_dec_ref(v_live_1418_);
v_config_1567_ = lean_ctor_get(v_env_1417_, 1);
lean_inc_ref(v_config_1567_);
v_socket_1568_ = lean_ctor_get(v_env_1417_, 3);
lean_inc(v_socket_1568_);
v_serverContext_1569_ = lean_ctor_get(v_env_1417_, 5);
lean_inc_ref(v_serverContext_1569_);
lean_dec_ref(v_env_1417_);
v_lingeringTimeout_1570_ = lean_ctor_get(v_config_1567_, 4);
lean_inc(v_lingeringTimeout_1570_);
v_maximumRecvSize_1571_ = lean_ctor_get(v_config_1567_, 8);
lean_inc(v_maximumRecvSize_1571_);
lean_dec_ref(v_config_1567_);
v___f_1572_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1572_, 0, v___f_1564_);
v___x_1573_ = lean_uint64_of_nat(v_maximumRecvSize_1571_);
lean_dec(v_maximumRecvSize_1571_);
v___x_1574_ = lean_unsigned_to_nat(0u);
v___x_1575_ = 0;
v___x_1576_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(v_inst_1414_, v_socket_1568_, v_lingeringTimeout_1570_, v___x_1573_, v_serverContext_1569_);
v___x_1577_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1574_, v___x_1575_, v___x_1576_, v___f_1572_);
return v___x_1577_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___boxed(lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_inst_1580_, lean_object* v_env_1581_, lean_object* v_live_1582_, lean_object* v_x_1583_, lean_object* v_a_1584_){
_start:
{
lean_object* v_res_1585_; 
v_res_1585_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(v_inst_1578_, v_inst_1579_, v_inst_1580_, v_env_1581_, v_live_1582_, v_x_1583_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform(lean_object* v_00_u03b1_1586_, lean_object* v_00_u03c3_1587_, lean_object* v_inst_1588_, lean_object* v_inst_1589_, lean_object* v_inst_1590_, lean_object* v_env_1591_, lean_object* v_live_1592_, lean_object* v_x_1593_){
_start:
{
lean_object* v___x_1595_; 
v___x_1595_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(v_inst_1588_, v_inst_1589_, v_inst_1590_, v_env_1591_, v_live_1592_, v_x_1593_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___boxed(lean_object* v_00_u03b1_1596_, lean_object* v_00_u03c3_1597_, lean_object* v_inst_1598_, lean_object* v_inst_1599_, lean_object* v_inst_1600_, lean_object* v_env_1601_, lean_object* v_live_1602_, lean_object* v_x_1603_, lean_object* v_a_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform(v_00_u03b1_1596_, v_00_u03c3_1597_, v_inst_1598_, v_inst_1599_, v_inst_1600_, v_env_1601_, v_live_1602_, v_x_1603_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0(lean_object* v_snd_1606_, lean_object* v_x_1607_){
_start:
{
if (lean_ptr_tag(v_x_1607_) == 0)
{
lean_object* v_a_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1617_; 
lean_dec(v_snd_1606_);
v_a_1609_ = lean_ctor_get(v_x_1607_, 0);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_x_1607_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1611_ = v_x_1607_;
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_a_1609_);
lean_dec(v_x_1607_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1614_; 
if (v_isShared_1612_ == 0)
{
v___x_1614_ = v___x_1611_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v_a_1609_);
v___x_1614_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
lean_object* v___x_1615_; 
v___x_1615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1615_, 0, v___x_1614_);
return v___x_1615_;
}
}
}
else
{
lean_object* v_a_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1657_; 
v_a_1618_ = lean_ctor_get(v_x_1607_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v_x_1607_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1620_ = v_x_1607_;
v_isShared_1621_ = v_isSharedCheck_1657_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_a_1618_);
lean_dec(v_x_1607_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1657_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v_snd_1622_; 
v_snd_1622_ = lean_ctor_get(v_a_1618_, 1);
lean_inc(v_snd_1622_);
if (lean_obj_tag(v_snd_1622_) == 1)
{
lean_object* v_val_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1642_; 
lean_dec(v_snd_1606_);
v_val_1623_ = lean_ctor_get(v_snd_1622_, 0);
v_isSharedCheck_1642_ = !lean_is_exclusive(v_snd_1622_);
if (v_isSharedCheck_1642_ == 0)
{
v___x_1625_ = v_snd_1622_;
v_isShared_1626_ = v_isSharedCheck_1642_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_val_1623_);
lean_dec(v_snd_1622_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1642_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
uint8_t v___x_1627_; 
v___x_1627_ = lean_unbox(v_val_1623_);
lean_dec(v_val_1623_);
if (v___x_1627_ == 0)
{
lean_object* v___x_1629_; 
if (v_isShared_1626_ == 0)
{
lean_ctor_set_tag(v___x_1625_, 0);
lean_ctor_set(v___x_1625_, 0, v_a_1618_);
v___x_1629_ = v___x_1625_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v_a_1618_);
v___x_1629_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
lean_object* v___x_1631_; 
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 0, v___x_1629_);
v___x_1631_ = v___x_1620_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v___x_1629_);
v___x_1631_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
lean_object* v___x_1632_; 
v___x_1632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1632_, 0, v___x_1631_);
return v___x_1632_;
}
}
}
else
{
lean_object* v___x_1636_; 
if (v_isShared_1626_ == 0)
{
lean_ctor_set(v___x_1625_, 0, v_a_1618_);
v___x_1636_ = v___x_1625_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v_a_1618_);
v___x_1636_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
lean_object* v___x_1638_; 
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 0, v___x_1636_);
v___x_1638_ = v___x_1620_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1636_);
v___x_1638_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
lean_object* v___x_1639_; 
v___x_1639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1638_);
return v___x_1639_;
}
}
}
}
}
else
{
lean_object* v_fst_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1655_; 
lean_dec(v_snd_1622_);
v_fst_1643_ = lean_ctor_get(v_a_1618_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v_a_1618_);
if (v_isSharedCheck_1655_ == 0)
{
lean_object* v_unused_1656_; 
v_unused_1656_ = lean_ctor_get(v_a_1618_, 1);
lean_dec(v_unused_1656_);
v___x_1645_ = v_a_1618_;
v_isShared_1646_ = v_isSharedCheck_1655_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_fst_1643_);
lean_dec(v_a_1618_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1655_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
lean_object* v___x_1648_; 
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 1, v_snd_1606_);
v___x_1648_ = v___x_1645_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_fst_1643_);
lean_ctor_set(v_reuseFailAlloc_1654_, 1, v_snd_1606_);
v___x_1648_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
lean_object* v___x_1649_; lean_object* v___x_1651_; 
v___x_1649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 0, v___x_1649_);
v___x_1651_ = v___x_1620_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1649_);
v___x_1651_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
lean_object* v___x_1652_; 
v___x_1652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1651_);
return v___x_1652_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0___boxed(lean_object* v_snd_1658_, lean_object* v_x_1659_, lean_object* v___y_1660_){
_start:
{
lean_object* v_res_1661_; 
v_res_1661_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0(v_snd_1658_, v_x_1659_);
return v_res_1661_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1(lean_object* v_inst_1662_, lean_object* v_inst_1663_, lean_object* v_inst_1664_, lean_object* v_env_1665_, lean_object* v_cmd_1666_, lean_object* v_____s_1667_){
_start:
{
lean_object* v_fst_1669_; lean_object* v_snd_1670_; lean_object* v___f_1671_; lean_object* v___x_1672_; uint8_t v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
v_fst_1669_ = lean_ctor_get(v_____s_1667_, 0);
lean_inc(v_fst_1669_);
v_snd_1670_ = lean_ctor_get(v_____s_1667_, 1);
lean_inc(v_snd_1670_);
lean_dec_ref(v_____s_1667_);
v___f_1671_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1671_, 0, v_snd_1670_);
v___x_1672_ = lean_unsigned_to_nat(0u);
v___x_1673_ = 0;
v___x_1674_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(v_inst_1662_, v_inst_1663_, v_inst_1664_, v_env_1665_, v_fst_1669_, v_cmd_1666_);
v___x_1675_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1672_, v___x_1673_, v___x_1674_, v___f_1671_);
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1___boxed(lean_object* v_inst_1676_, lean_object* v_inst_1677_, lean_object* v_inst_1678_, lean_object* v_env_1679_, lean_object* v_cmd_1680_, lean_object* v_____s_1681_, lean_object* v___y_1682_){
_start:
{
lean_object* v_res_1683_; 
v_res_1683_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1(v_inst_1676_, v_inst_1677_, v_inst_1678_, v_env_1679_, v_cmd_1680_, v_____s_1681_);
return v_res_1683_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2(lean_object* v_x_1684_){
_start:
{
if (lean_ptr_tag(v_x_1684_) == 0)
{
lean_object* v___x_1686_; 
v___x_1686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1686_, 0, v_x_1684_);
return v___x_1686_;
}
else
{
lean_object* v_a_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1704_; 
v_a_1687_ = lean_ctor_get(v_x_1684_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v_x_1684_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1689_ = v_x_1684_;
v_isShared_1690_ = v_isSharedCheck_1704_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_a_1687_);
lean_dec(v_x_1684_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1704_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v_fst_1691_; lean_object* v_snd_1692_; lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1703_; 
v_fst_1691_ = lean_ctor_get(v_a_1687_, 0);
v_snd_1692_ = lean_ctor_get(v_a_1687_, 1);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_a_1687_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1694_ = v_a_1687_;
v_isShared_1695_ = v_isSharedCheck_1703_;
goto v_resetjp_1693_;
}
else
{
lean_inc(v_snd_1692_);
lean_inc(v_fst_1691_);
lean_dec(v_a_1687_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1703_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
lean_object* v___x_1697_; 
if (v_isShared_1695_ == 0)
{
v___x_1697_ = v___x_1694_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_fst_1691_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_snd_1692_);
v___x_1697_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
lean_object* v___x_1699_; 
if (v_isShared_1690_ == 0)
{
lean_ctor_set(v___x_1689_, 0, v___x_1697_);
v___x_1699_ = v___x_1689_;
goto v_reusejp_1698_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___x_1697_);
v___x_1699_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1698_;
}
v_reusejp_1698_:
{
lean_object* v___x_1700_; 
v___x_1700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1700_, 0, v___x_1699_);
return v___x_1700_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2___boxed(lean_object* v_x_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v_res_1707_; 
v_res_1707_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2(v_x_1705_);
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3(lean_object* v_cmds_1708_, lean_object* v_i_1709_){
_start:
{
lean_object* v___x_1710_; uint8_t v___x_1711_; 
v___x_1710_ = lean_array_get_size(v_cmds_1708_);
v___x_1711_ = lean_nat_dec_lt(v_i_1709_, v___x_1710_);
if (v___x_1711_ == 0)
{
lean_object* v___x_1712_; 
v___x_1712_ = lean_box(0);
return v___x_1712_;
}
else
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; 
v___x_1713_ = lean_array_fget_borrowed(v_cmds_1708_, v_i_1709_);
v___x_1714_ = lean_unsigned_to_nat(1u);
v___x_1715_ = lean_nat_add(v_i_1709_, v___x_1714_);
lean_inc(v___x_1713_);
v___x_1716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1716_, 0, v___x_1713_);
lean_ctor_set(v___x_1716_, 1, v___x_1715_);
v___x_1717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1717_, 0, v___x_1716_);
return v___x_1717_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3___boxed(lean_object* v_cmds_1718_, lean_object* v_i_1719_){
_start:
{
lean_object* v_res_1720_; 
v_res_1720_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3(v_cmds_1718_, v_i_1719_);
lean_dec(v_i_1719_);
lean_dec_ref(v_cmds_1718_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(lean_object* v_inst_1722_, lean_object* v_inst_1723_, lean_object* v_inst_1724_, lean_object* v_env_1725_, lean_object* v_live_1726_, lean_object* v_cmds_1727_){
_start:
{
lean_object* v___f_1729_; lean_object* v___f_1730_; lean_object* v___f_1731_; lean_object* v_written_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; uint8_t v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___f_1729_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1___boxed), 7, 4);
lean_closure_set(v___f_1729_, 0, v_inst_1722_);
lean_closure_set(v___f_1729_, 1, v_inst_1723_);
lean_closure_set(v___f_1729_, 2, v_inst_1724_);
lean_closure_set(v___f_1729_, 3, v_env_1725_);
v___f_1730_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___closed__0));
v___f_1731_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3___boxed), 2, 1);
lean_closure_set(v___f_1731_, 0, v_cmds_1727_);
v_written_1732_ = lean_box(0);
v___x_1733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1733_, 0, v_live_1726_);
lean_ctor_set(v___x_1733_, 1, v_written_1732_);
v___x_1734_ = lean_unsigned_to_nat(0u);
v___x_1735_ = 0;
v___x_1736_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_1731_, v___f_1729_, v___x_1734_, v___x_1734_, v___x_1733_);
v___x_1737_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1734_, v___x_1735_, v___x_1736_, v___f_1730_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___boxed(lean_object* v_inst_1738_, lean_object* v_inst_1739_, lean_object* v_inst_1740_, lean_object* v_env_1741_, lean_object* v_live_1742_, lean_object* v_cmds_1743_, lean_object* v_a_1744_){
_start:
{
lean_object* v_res_1745_; 
v_res_1745_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(v_inst_1738_, v_inst_1739_, v_inst_1740_, v_env_1741_, v_live_1742_, v_cmds_1743_);
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll(lean_object* v_00_u03b1_1746_, lean_object* v_00_u03c3_1747_, lean_object* v_inst_1748_, lean_object* v_inst_1749_, lean_object* v_inst_1750_, lean_object* v_env_1751_, lean_object* v_live_1752_, lean_object* v_cmds_1753_){
_start:
{
lean_object* v___x_1755_; 
v___x_1755_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(v_inst_1748_, v_inst_1749_, v_inst_1750_, v_env_1751_, v_live_1752_, v_cmds_1753_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___boxed(lean_object* v_00_u03b1_1756_, lean_object* v_00_u03c3_1757_, lean_object* v_inst_1758_, lean_object* v_inst_1759_, lean_object* v_inst_1760_, lean_object* v_env_1761_, lean_object* v_live_1762_, lean_object* v_cmds_1763_, lean_object* v_a_1764_){
_start:
{
lean_object* v_res_1765_; 
v_res_1765_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll(v_00_u03b1_1756_, v_00_u03c3_1757_, v_inst_1758_, v_inst_1759_, v_inst_1760_, v_env_1761_, v_live_1762_, v_cmds_1763_);
return v_res_1765_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(lean_object* v_wd_1766_, lean_object* v_outbox_1767_, lean_object* v_x_1768_){
_start:
{
switch(lean_ptr_tag(v_x_1768_))
{
case 0:
{
lean_object* v_deadline_1770_; lean_object* v___x_1771_; uint8_t v___x_1772_; 
v_deadline_1770_ = lean_ctor_get(v_x_1768_, 0);
lean_inc(v_deadline_1770_);
lean_dec_ref_known(v_x_1768_, 1);
v___x_1771_ = l_Std_Async_Watchdog_armUntil(v_wd_1766_, v_deadline_1770_);
lean_dec_ref(v_wd_1766_);
v___x_1772_ = 0;
return v___x_1772_;
}
case 1:
{
lean_object* v_timeout_1773_; lean_object* v___x_1774_; uint8_t v___x_1775_; 
v_timeout_1773_ = lean_ctor_get(v_x_1768_, 0);
lean_inc(v_timeout_1773_);
lean_dec_ref_known(v_x_1768_, 1);
v___x_1774_ = l_Std_Async_Watchdog_arm(v_wd_1766_, v_timeout_1773_);
lean_dec(v_timeout_1773_);
lean_dec_ref(v_wd_1766_);
v___x_1775_ = 0;
return v___x_1775_;
}
case 2:
{
lean_object* v_timeout_1776_; lean_object* v___x_1777_; 
v_timeout_1776_ = lean_ctor_get(v_x_1768_, 0);
lean_inc(v_timeout_1776_);
lean_dec_ref_known(v_x_1768_, 1);
v___x_1777_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_1767_);
if (lean_obj_tag(v___x_1777_) == 1)
{
lean_object* v_val_1778_; lean_object* v___x_1779_; uint8_t v___x_1780_; 
v_val_1778_ = lean_ctor_get(v___x_1777_, 0);
lean_inc(v_val_1778_);
lean_dec_ref_known(v___x_1777_, 1);
v___x_1779_ = l_Std_Async_Watchdog_armAfter___redArg(v_wd_1766_, v_val_1778_, v_timeout_1776_);
v___x_1780_ = 1;
return v___x_1780_;
}
else
{
lean_object* v___x_1781_; uint8_t v___x_1782_; 
lean_dec(v___x_1777_);
v___x_1781_ = l_Std_Async_Watchdog_arm(v_wd_1766_, v_timeout_1776_);
lean_dec(v_timeout_1776_);
lean_dec_ref(v_wd_1766_);
v___x_1782_ = 0;
return v___x_1782_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg___boxed(lean_object* v_wd_1783_, lean_object* v_outbox_1784_, lean_object* v_x_1785_, lean_object* v_a_1786_){
_start:
{
uint8_t v_res_1787_; lean_object* v_r_1788_; 
v_res_1787_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(v_wd_1783_, v_outbox_1784_, v_x_1785_);
lean_dec_ref(v_outbox_1784_);
v_r_1788_ = lean_box(v_res_1787_);
return v_r_1788_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm(lean_object* v_00_u03b1_1789_, lean_object* v_wd_1790_, lean_object* v_outbox_1791_, lean_object* v_x_1792_){
_start:
{
uint8_t v___x_1794_; 
v___x_1794_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(v_wd_1790_, v_outbox_1791_, v_x_1792_);
return v___x_1794_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___boxed(lean_object* v_00_u03b1_1795_, lean_object* v_wd_1796_, lean_object* v_outbox_1797_, lean_object* v_x_1798_, lean_object* v_a_1799_){
_start:
{
uint8_t v_res_1800_; lean_object* v_r_1801_; 
v_res_1800_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm(v_00_u03b1_1795_, v_wd_1796_, v_outbox_1797_, v_x_1798_);
lean_dec_ref(v_outbox_1797_);
v_r_1801_ = lean_box(v_res_1800_);
return v_r_1801_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0(lean_object* v_x_1806_){
_start:
{
lean_object* v___x_1808_; 
v___x_1808_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__1));
return v___x_1808_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___boxed(lean_object* v_x_1809_, lean_object* v___y_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0(v_x_1809_);
return v_res_1811_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1(lean_object* v_x_1816_){
_start:
{
lean_object* v___x_1818_; 
v___x_1818_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__1));
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___boxed(lean_object* v_x_1819_, lean_object* v___y_1820_){
_start:
{
lean_object* v_res_1821_; 
v_res_1821_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1(v_x_1819_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__2(lean_object* v_chunk_1822_){
_start:
{
lean_object* v___x_1823_; 
v___x_1823_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1823_, 0, v_chunk_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__3(lean_object* v_input_1824_){
_start:
{
lean_object* v___x_1825_; 
v___x_1825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1825_, 0, v_input_1824_);
return v___x_1825_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4(lean_object* v___y_1826_){
_start:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1828_, 0, v___y_1826_);
v___x_1829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1828_);
return v___x_1829_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4___boxed(lean_object* v___y_1830_, lean_object* v___y_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4(v___y_1830_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5(uint8_t v_wanted_1833_){
_start:
{
lean_object* v___x_1834_; 
v___x_1834_ = lean_alloc_ctor(7, 0, 1);
lean_ctor_set_uint8(v___x_1834_, 0, v_wanted_1833_);
return v___x_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5___boxed(lean_object* v_wanted_1835_){
_start:
{
uint8_t v_wanted_boxed_1836_; lean_object* v_res_1837_; 
v_wanted_boxed_1836_ = lean_unbox(v_wanted_1835_);
v_res_1837_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5(v_wanted_boxed_1836_);
return v_res_1837_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__8(lean_object* v_result_1838_){
_start:
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1839_, 0, v_result_1838_);
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7(lean_object* v_x_1840_){
_start:
{
if (lean_ptr_tag(v_x_1840_) == 0)
{
lean_object* v_a_1842_; lean_object* v___x_1844_; uint8_t v_isShared_1845_; uint8_t v_isSharedCheck_1850_; 
v_a_1842_ = lean_ctor_get(v_x_1840_, 0);
v_isSharedCheck_1850_ = !lean_is_exclusive(v_x_1840_);
if (v_isSharedCheck_1850_ == 0)
{
v___x_1844_ = v_x_1840_;
v_isShared_1845_ = v_isSharedCheck_1850_;
goto v_resetjp_1843_;
}
else
{
lean_inc(v_a_1842_);
lean_dec(v_x_1840_);
v___x_1844_ = lean_box(0);
v_isShared_1845_ = v_isSharedCheck_1850_;
goto v_resetjp_1843_;
}
v_resetjp_1843_:
{
lean_object* v___x_1847_; 
if (v_isShared_1845_ == 0)
{
v___x_1847_ = v___x_1844_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v_a_1842_);
v___x_1847_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
lean_object* v___x_1848_; 
v___x_1848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1848_, 0, v___x_1847_);
return v___x_1848_;
}
}
}
else
{
lean_object* v_a_1851_; lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1860_; 
v_a_1851_ = lean_ctor_get(v_x_1840_, 0);
v_isSharedCheck_1860_ = !lean_is_exclusive(v_x_1840_);
if (v_isSharedCheck_1860_ == 0)
{
v___x_1853_ = v_x_1840_;
v_isShared_1854_ = v_isSharedCheck_1860_;
goto v_resetjp_1852_;
}
else
{
lean_inc(v_a_1851_);
lean_dec(v_x_1840_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1860_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v___x_1856_; 
if (v_isShared_1854_ == 0)
{
v___x_1856_ = v___x_1853_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v_a_1851_);
v___x_1856_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
lean_object* v___x_1857_; lean_object* v___x_1858_; 
v___x_1857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1856_);
v___x_1858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1858_, 0, v___x_1857_);
return v___x_1858_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7___boxed(lean_object* v_x_1861_, lean_object* v___y_1862_){
_start:
{
lean_object* v_res_1863_; 
v_res_1863_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7(v_x_1861_);
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(uint8_t v___x_1870_, lean_object* v___f_1871_, lean_object* v_x_1872_){
_start:
{
if (lean_ptr_tag(v_x_1872_) == 0)
{
lean_object* v_a_1874_; lean_object* v___x_1876_; uint8_t v_isShared_1877_; uint8_t v_isSharedCheck_1882_; 
lean_dec_ref(v___f_1871_);
v_a_1874_ = lean_ctor_get(v_x_1872_, 0);
v_isSharedCheck_1882_ = !lean_is_exclusive(v_x_1872_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1876_ = v_x_1872_;
v_isShared_1877_ = v_isSharedCheck_1882_;
goto v_resetjp_1875_;
}
else
{
lean_inc(v_a_1874_);
lean_dec(v_x_1872_);
v___x_1876_ = lean_box(0);
v_isShared_1877_ = v_isSharedCheck_1882_;
goto v_resetjp_1875_;
}
v_resetjp_1875_:
{
lean_object* v___x_1879_; 
if (v_isShared_1877_ == 0)
{
v___x_1879_ = v___x_1876_;
goto v_reusejp_1878_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v_a_1874_);
v___x_1879_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1878_;
}
v_reusejp_1878_:
{
lean_object* v___x_1880_; 
v___x_1880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1879_);
return v___x_1880_;
}
}
}
else
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; 
lean_dec_ref_known(v_x_1872_, 1);
v___x_1883_ = lean_unsigned_to_nat(0u);
v___x_1884_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___closed__2));
v___x_1885_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1883_, v___x_1870_, v___x_1884_, v___f_1871_);
return v___x_1885_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___boxed(lean_object* v___x_1886_, lean_object* v___f_1887_, lean_object* v_x_1888_, lean_object* v___y_1889_){
_start:
{
uint8_t v___x_1956__boxed_1890_; lean_object* v_res_1891_; 
v___x_1956__boxed_1890_ = lean_unbox(v___x_1886_);
v_res_1891_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(v___x_1956__boxed_1890_, v___f_1887_, v_x_1888_);
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(lean_object* v_inst_1892_, lean_object* v_handler_1893_, lean_object* v_a_1894_, uint8_t v___x_1895_, lean_object* v___f_1896_, lean_object* v_____r_1897_){
_start:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
v___x_1899_ = lean_unsigned_to_nat(0u);
v___x_1900_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_1892_, v_handler_1893_, v_a_1894_);
v___x_1901_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1899_, v___x_1895_, v___x_1900_, v___f_1896_);
return v___x_1901_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6___boxed(lean_object* v_inst_1902_, lean_object* v_handler_1903_, lean_object* v_a_1904_, lean_object* v___x_1905_, lean_object* v___f_1906_, lean_object* v_____r_1907_, lean_object* v___y_1908_){
_start:
{
uint8_t v___x_2001__boxed_1909_; lean_object* v_res_1910_; 
v___x_2001__boxed_1909_ = lean_unbox(v___x_1905_);
v_res_1910_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(v_inst_1902_, v_handler_1903_, v_a_1904_, v___x_2001__boxed_1909_, v___f_1906_, v_____r_1907_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10(lean_object* v___f_1911_, lean_object* v_a_1912_, lean_object* v_x_1913_){
_start:
{
if (lean_ptr_tag(v_x_1913_) == 0)
{
lean_object* v_a_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1923_; 
lean_dec(v_a_1912_);
lean_dec_ref(v___f_1911_);
v_a_1915_ = lean_ctor_get(v_x_1913_, 0);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_x_1913_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1917_ = v_x_1913_;
v_isShared_1918_ = v_isSharedCheck_1923_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_a_1915_);
lean_dec(v_x_1913_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1923_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v___x_1920_; 
if (v_isShared_1918_ == 0)
{
v___x_1920_ = v___x_1917_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_a_1915_);
v___x_1920_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
lean_object* v___x_1921_; 
v___x_1921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1920_);
return v___x_1921_;
}
}
}
else
{
lean_object* v_a_1924_; lean_object* v___x_1926_; uint8_t v_isShared_1927_; uint8_t v_isSharedCheck_1938_; 
v_a_1924_ = lean_ctor_get(v_x_1913_, 0);
v_isSharedCheck_1938_ = !lean_is_exclusive(v_x_1913_);
if (v_isSharedCheck_1938_ == 0)
{
v___x_1926_ = v_x_1913_;
v_isShared_1927_ = v_isSharedCheck_1938_;
goto v_resetjp_1925_;
}
else
{
lean_inc(v_a_1924_);
lean_dec(v_x_1913_);
v___x_1926_ = lean_box(0);
v_isShared_1927_ = v_isSharedCheck_1938_;
goto v_resetjp_1925_;
}
v_resetjp_1925_:
{
uint8_t v___x_1928_; 
v___x_1928_ = lean_unbox(v_a_1924_);
lean_dec(v_a_1924_);
if (v___x_1928_ == 0)
{
lean_object* v___x_1929_; lean_object* v___x_1930_; 
lean_del_object(v___x_1926_);
lean_dec(v_a_1912_);
v___x_1929_ = lean_box(0);
v___x_1930_ = lean_apply_2(v___f_1911_, v___x_1929_, lean_box(0));
return v___x_1930_;
}
else
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1934_; 
lean_dec_ref(v___f_1911_);
v___x_1931_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1931_, 0, v_a_1912_);
v___x_1932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
if (v_isShared_1927_ == 0)
{
lean_ctor_set_tag(v___x_1926_, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1932_);
v___x_1934_ = v___x_1926_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v___x_1932_);
v___x_1934_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
lean_object* v___x_1935_; lean_object* v___x_1936_; 
v___x_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
v___x_1936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1935_);
return v___x_1936_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___boxed(lean_object* v___f_1939_, lean_object* v_a_1940_, lean_object* v_x_1941_, lean_object* v___y_1942_){
_start:
{
lean_object* v_res_1943_; 
v_res_1943_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10(v___f_1939_, v_a_1940_, v_x_1941_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11(uint8_t v___x_1944_, lean_object* v_x_1945_){
_start:
{
if (lean_ptr_tag(v_x_1945_) == 0)
{
lean_object* v_a_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1955_; 
v_a_1947_ = lean_ctor_get(v_x_1945_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v_x_1945_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1949_ = v_x_1945_;
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_a_1947_);
lean_dec(v_x_1945_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1952_; 
if (v_isShared_1950_ == 0)
{
v___x_1952_ = v___x_1949_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_a_1947_);
v___x_1952_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
lean_object* v___x_1953_; 
v___x_1953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1952_);
return v___x_1953_;
}
}
}
else
{
lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1964_; 
v_isSharedCheck_1964_ = !lean_is_exclusive(v_x_1945_);
if (v_isSharedCheck_1964_ == 0)
{
lean_object* v_unused_1965_; 
v_unused_1965_ = lean_ctor_get(v_x_1945_, 0);
lean_dec(v_unused_1965_);
v___x_1957_ = v_x_1945_;
v_isShared_1958_ = v_isSharedCheck_1964_;
goto v_resetjp_1956_;
}
else
{
lean_dec(v_x_1945_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1964_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v___x_1959_; lean_object* v___x_1961_; 
v___x_1959_ = lean_box(v___x_1944_);
if (v_isShared_1958_ == 0)
{
lean_ctor_set(v___x_1957_, 0, v___x_1959_);
v___x_1961_ = v___x_1957_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v___x_1959_);
v___x_1961_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
lean_object* v___x_1962_; 
v___x_1962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1961_);
return v___x_1962_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11___boxed(lean_object* v___x_1966_, lean_object* v_x_1967_, lean_object* v___y_1968_){
_start:
{
uint8_t v___x_2083__boxed_1969_; lean_object* v_res_1970_; 
v___x_2083__boxed_1969_ = lean_unbox(v___x_1966_);
v_res_1970_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11(v___x_2083__boxed_1969_, v_x_1967_);
return v_res_1970_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12(uint8_t v_responseBody_1971_, lean_object* v_x_1972_){
_start:
{
if (lean_ptr_tag(v_x_1972_) == 0)
{
lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1982_; 
v_isSharedCheck_1982_ = !lean_is_exclusive(v_x_1972_);
if (v_isSharedCheck_1982_ == 0)
{
lean_object* v_unused_1983_; 
v_unused_1983_ = lean_ctor_get(v_x_1972_, 0);
lean_dec(v_unused_1983_);
v___x_1975_ = v_x_1972_;
v_isShared_1976_ = v_isSharedCheck_1982_;
goto v_resetjp_1974_;
}
else
{
lean_dec(v_x_1972_);
v___x_1975_ = lean_box(0);
v_isShared_1976_ = v_isSharedCheck_1982_;
goto v_resetjp_1974_;
}
v_resetjp_1974_:
{
lean_object* v___x_1977_; lean_object* v___x_1979_; 
v___x_1977_ = lean_box(v_responseBody_1971_);
if (v_isShared_1976_ == 0)
{
lean_ctor_set_tag(v___x_1975_, 1);
lean_ctor_set(v___x_1975_, 0, v___x_1977_);
v___x_1979_ = v___x_1975_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1981_; 
v_reuseFailAlloc_1981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1981_, 0, v___x_1977_);
v___x_1979_ = v_reuseFailAlloc_1981_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
lean_object* v___x_1980_; 
v___x_1980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1980_, 0, v___x_1979_);
return v___x_1980_;
}
}
}
else
{
lean_object* v___x_1984_; 
v___x_1984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1984_, 0, v_x_1972_);
return v___x_1984_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12___boxed(lean_object* v_responseBody_1985_, lean_object* v_x_1986_, lean_object* v___y_1987_){
_start:
{
uint8_t v_responseBody_boxed_1988_; lean_object* v_res_1989_; 
v_responseBody_boxed_1988_ = lean_unbox(v_responseBody_1985_);
v_res_1989_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12(v_responseBody_boxed_1988_, v_x_1986_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13(lean_object* v___f_2000_, lean_object* v_inst_2001_, lean_object* v_handler_2002_, uint8_t v_responseBody_2003_, lean_object* v_live_2004_, lean_object* v_inst_2005_, lean_object* v_x_2006_){
_start:
{
if (lean_ptr_tag(v_x_2006_) == 0)
{
lean_object* v_a_2008_; uint8_t v___x_2009_; 
v_a_2008_ = lean_ctor_get(v_x_2006_, 0);
lean_inc(v_a_2008_);
lean_dec_ref_known(v_x_2006_, 1);
v___x_2009_ = l_IO_Error_isCanceled(v_a_2008_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; lean_object* v___f_2011_; lean_object* v___x_2012_; lean_object* v___f_2013_; 
v___x_2010_ = lean_box(v___x_2009_);
v___f_2011_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___boxed), 4, 2);
lean_closure_set(v___f_2011_, 0, v___x_2010_);
lean_closure_set(v___f_2011_, 1, v___f_2000_);
v___x_2012_ = lean_box(v___x_2009_);
lean_inc_ref(v___f_2011_);
lean_inc(v_a_2008_);
lean_inc(v_handler_2002_);
lean_inc_ref(v_inst_2001_);
v___f_2013_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6___boxed), 7, 5);
lean_closure_set(v___f_2013_, 0, v_inst_2001_);
lean_closure_set(v___f_2013_, 1, v_handler_2002_);
lean_closure_set(v___f_2013_, 2, v_a_2008_);
lean_closure_set(v___f_2013_, 3, v___x_2012_);
lean_closure_set(v___f_2013_, 4, v___f_2011_);
if (v_responseBody_2003_ == 0)
{
lean_object* v___x_2014_; lean_object* v___x_2015_; 
lean_dec_ref(v___f_2013_);
lean_dec_ref(v_inst_2005_);
lean_dec_ref(v_live_2004_);
v___x_2014_ = lean_box(0);
v___x_2015_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(v_inst_2001_, v_handler_2002_, v_a_2008_, v___x_2009_, v___f_2011_, v___x_2014_);
return v___x_2015_;
}
else
{
lean_object* v_responseBody_2016_; 
v_responseBody_2016_ = lean_ctor_get(v_live_2004_, 2);
lean_inc(v_responseBody_2016_);
lean_dec_ref(v_live_2004_);
if (lean_obj_tag(v_responseBody_2016_) == 1)
{
lean_object* v_val_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2059_; 
lean_dec_ref(v___f_2011_);
lean_dec(v_handler_2002_);
lean_dec_ref(v_inst_2001_);
v_val_2017_ = lean_ctor_get(v_responseBody_2016_, 0);
v_isSharedCheck_2059_ = !lean_is_exclusive(v_responseBody_2016_);
if (v_isSharedCheck_2059_ == 0)
{
v___x_2019_ = v_responseBody_2016_;
v_isShared_2020_ = v_isSharedCheck_2059_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_val_2017_);
lean_dec(v_responseBody_2016_);
v___x_2019_ = lean_box(0);
v_isShared_2020_ = v_isSharedCheck_2059_;
goto v_resetjp_2018_;
}
v_resetjp_2018_:
{
lean_object* v_tryRecv_2021_; lean_object* v___f_2022_; lean_object* v___x_2023_; lean_object* v___f_2024_; lean_object* v___x_2025_; lean_object* v___f_2026_; lean_object* v___x_2027_; lean_object* v_val_2029_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___y_2036_; 
v_tryRecv_2021_ = lean_ctor_get(v_inst_2005_, 4);
lean_inc_ref(v_tryRecv_2021_);
lean_dec_ref(v_inst_2005_);
v___f_2022_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___boxed), 4, 2);
lean_closure_set(v___f_2022_, 0, v___f_2013_);
lean_closure_set(v___f_2022_, 1, v_a_2008_);
v___x_2023_ = lean_box(v___x_2009_);
v___f_2024_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11___boxed), 3, 1);
lean_closure_set(v___f_2024_, 0, v___x_2023_);
v___x_2025_ = lean_box(v_responseBody_2003_);
v___f_2026_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12___boxed), 3, 1);
lean_closure_set(v___f_2026_, 0, v___x_2025_);
v___x_2027_ = lean_unsigned_to_nat(0u);
v___x_2033_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1));
v___x_2034_ = lean_apply_2(v_tryRecv_2021_, v_val_2017_, lean_box(0));
if (lean_ptr_tag(v___x_2034_) == 0)
{
lean_object* v_a_2040_; 
v_a_2040_ = lean_ctor_get(v___x_2034_, 0);
lean_inc(v_a_2040_);
lean_dec_ref_known(v___x_2034_, 1);
if (lean_obj_tag(v_a_2040_) == 0)
{
lean_object* v_a_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2048_; 
v_a_2041_ = lean_ctor_get(v_a_2040_, 0);
v_isSharedCheck_2048_ = !lean_is_exclusive(v_a_2040_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2043_ = v_a_2040_;
v_isShared_2044_ = v_isSharedCheck_2048_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_a_2041_);
lean_dec(v_a_2040_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2048_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v___x_2046_; 
if (v_isShared_2044_ == 0)
{
v___x_2046_ = v___x_2043_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v_a_2041_);
v___x_2046_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
v___y_2036_ = v___x_2046_;
goto v___jp_2035_;
}
}
}
else
{
lean_object* v___x_2049_; 
lean_dec_ref_known(v_a_2040_, 1);
v___x_2049_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__0));
v___y_2036_ = v___x_2049_;
goto v___jp_2035_;
}
}
else
{
lean_object* v_a_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2058_; 
lean_del_object(v___x_2019_);
v_a_2050_ = lean_ctor_get(v___x_2034_, 0);
v_isSharedCheck_2058_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2058_ == 0)
{
v___x_2052_ = v___x_2034_;
v_isShared_2053_ = v_isSharedCheck_2058_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_a_2050_);
lean_dec(v___x_2034_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2058_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2054_; lean_object* v___x_2056_; 
v___x_2054_ = lean_task_map(v___x_2033_, v_a_2050_, v___x_2027_, v___x_2009_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 0, v___x_2054_);
v___x_2056_ = v___x_2052_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2057_; 
v_reuseFailAlloc_2057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2057_, 0, v___x_2054_);
v___x_2056_ = v_reuseFailAlloc_2057_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
v_val_2029_ = v___x_2056_;
goto v___jp_2028_;
}
}
}
v___jp_2028_:
{
lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2030_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2027_, v___x_2009_, v_val_2029_, v___f_2024_);
v___x_2031_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2027_, v___x_2009_, v___x_2030_, v___f_2026_);
v___x_2032_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2027_, v___x_2009_, v___x_2031_, v___f_2022_);
return v___x_2032_;
}
v___jp_2035_:
{
lean_object* v___x_2038_; 
if (v_isShared_2020_ == 0)
{
lean_ctor_set_tag(v___x_2019_, 0);
lean_ctor_set(v___x_2019_, 0, v___y_2036_);
v___x_2038_ = v___x_2019_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v___y_2036_);
v___x_2038_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
v_val_2029_ = v___x_2038_;
goto v___jp_2028_;
}
}
}
}
else
{
lean_object* v___x_2060_; lean_object* v___x_2061_; 
lean_dec(v_responseBody_2016_);
lean_dec_ref(v___f_2013_);
lean_dec_ref(v_inst_2005_);
v___x_2060_ = lean_box(0);
v___x_2061_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(v_inst_2001_, v_handler_2002_, v_a_2008_, v___x_2009_, v___f_2011_, v___x_2060_);
return v___x_2061_;
}
}
}
else
{
lean_object* v___x_2062_; 
lean_dec(v_a_2008_);
lean_dec_ref(v_inst_2005_);
lean_dec_ref(v_live_2004_);
lean_dec(v_handler_2002_);
lean_dec_ref(v_inst_2001_);
lean_dec_ref(v___f_2000_);
v___x_2062_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__4));
return v___x_2062_;
}
}
else
{
lean_object* v___x_2063_; 
lean_dec_ref(v_inst_2005_);
lean_dec_ref(v_live_2004_);
lean_dec(v_handler_2002_);
lean_dec_ref(v_inst_2001_);
lean_dec_ref(v___f_2000_);
v___x_2063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2063_, 0, v_x_2006_);
return v___x_2063_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___boxed(lean_object* v___f_2064_, lean_object* v_inst_2065_, lean_object* v_handler_2066_, lean_object* v_responseBody_2067_, lean_object* v_live_2068_, lean_object* v_inst_2069_, lean_object* v_x_2070_, lean_object* v___y_2071_){
_start:
{
uint8_t v_responseBody_boxed_2072_; lean_object* v_res_2073_; 
v_responseBody_boxed_2072_ = lean_unbox(v_responseBody_2067_);
v_res_2073_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13(v___f_2064_, v_inst_2065_, v_handler_2066_, v_responseBody_boxed_2072_, v_live_2068_, v_inst_2069_, v_x_2070_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14(lean_object* v_x_2074_){
_start:
{
lean_object* v_r_2077_; 
if (lean_ptr_tag(v_x_2074_) == 0)
{
lean_object* v_a_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2088_; 
v_a_2080_ = lean_ctor_get(v_x_2074_, 0);
v_isSharedCheck_2088_ = !lean_is_exclusive(v_x_2074_);
if (v_isSharedCheck_2088_ == 0)
{
v___x_2082_ = v_x_2074_;
v_isShared_2083_ = v_isSharedCheck_2088_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_a_2080_);
lean_dec(v_x_2074_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2088_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2085_; 
if (v_isShared_2083_ == 0)
{
v___x_2085_ = v___x_2082_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v_a_2080_);
v___x_2085_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
lean_object* v___x_2086_; 
v___x_2086_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2086_, 0, v___x_2085_);
return v___x_2086_;
}
}
}
else
{
lean_object* v_a_2089_; lean_object* v_a_2090_; 
v_a_2089_ = lean_ctor_get(v_x_2074_, 0);
lean_inc(v_a_2089_);
lean_dec_ref_known(v_x_2074_, 1);
v_a_2090_ = lean_ctor_get(v_a_2089_, 0);
lean_inc(v_a_2090_);
lean_dec(v_a_2089_);
v_r_2077_ = v_a_2090_;
goto v___jp_2076_;
}
v___jp_2076_:
{
lean_object* v___x_2078_; lean_object* v___x_2079_; 
v___x_2078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2078_, 0, v_r_2077_);
v___x_2079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2079_, 0, v___x_2078_);
return v___x_2079_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14___boxed(lean_object* v_x_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v_res_2093_; 
v_res_2093_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14(v_x_2091_);
return v_res_2093_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(lean_object* v___f_2094_, lean_object* v___f_2095_, lean_object* v___f_2096_, uint8_t v_response_2097_, lean_object* v_live_2098_, lean_object* v___x_2099_, lean_object* v___f_2100_, lean_object* v___f_2101_, uint8_t v_requestBody_2102_, lean_object* v___f_2103_, lean_object* v___f_2104_, lean_object* v___f_2105_, uint8_t v_responseBody_2106_, lean_object* v_inst_2107_, lean_object* v___f_2108_, lean_object* v___f_2109_, lean_object* v___f_2110_, lean_object* v_____r_2111_, lean_object* v_selectables_2112_){
_start:
{
lean_object* v_selectables_2115_; lean_object* v_selectables_2123_; lean_object* v_selectables_2130_; 
if (v_responseBody_2106_ == 0)
{
lean_dec_ref(v___f_2110_);
lean_dec_ref(v___f_2109_);
lean_dec_ref(v___f_2108_);
lean_dec_ref(v_inst_2107_);
v_selectables_2130_ = v_selectables_2112_;
goto v___jp_2129_;
}
else
{
lean_object* v_responseBody_2137_; 
v_responseBody_2137_ = lean_ctor_get(v_live_2098_, 2);
if (lean_obj_tag(v_responseBody_2137_) == 1)
{
lean_object* v_val_2138_; lean_object* v_recvSelector_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v_selectables_2144_; 
v_val_2138_ = lean_ctor_get(v_responseBody_2137_, 0);
v_recvSelector_2139_ = lean_ctor_get(v_inst_2107_, 3);
lean_inc_ref(v_recvSelector_2139_);
lean_dec_ref(v_inst_2107_);
lean_inc(v_val_2138_);
v___x_2140_ = lean_apply_1(v_recvSelector_2139_, v_val_2138_);
v___x_2141_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2141_, 0, lean_box(0));
lean_closure_set(v___x_2141_, 1, lean_box(0));
lean_closure_set(v___x_2141_, 2, lean_box(0));
lean_closure_set(v___x_2141_, 3, v___f_2108_);
lean_closure_set(v___x_2141_, 4, v___f_2109_);
v___x_2142_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2142_, 0, lean_box(0));
lean_closure_set(v___x_2142_, 1, lean_box(0));
lean_closure_set(v___x_2142_, 2, lean_box(0));
lean_closure_set(v___x_2142_, 3, v___f_2110_);
lean_closure_set(v___x_2142_, 4, v___x_2141_);
v___x_2143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2143_, 0, v___x_2140_);
lean_ctor_set(v___x_2143_, 1, v___x_2142_);
v_selectables_2144_ = lean_array_push(v_selectables_2112_, v___x_2143_);
v_selectables_2130_ = v_selectables_2144_;
goto v___jp_2129_;
}
else
{
lean_dec_ref(v___f_2110_);
lean_dec_ref(v___f_2109_);
lean_dec_ref(v___f_2108_);
lean_dec_ref(v_inst_2107_);
v_selectables_2130_ = v_selectables_2112_;
goto v___jp_2129_;
}
}
v___jp_2114_:
{
lean_object* v___x_2116_; uint8_t v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2116_ = lean_unsigned_to_nat(0u);
v___x_2117_ = 0;
v___x_2118_ = l_Std_Async_Selectable_one___redArg(v_selectables_2115_);
v___x_2119_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2116_, v___x_2117_, v___x_2118_, v___f_2094_);
v___x_2120_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2116_, v___x_2117_, v___x_2119_, v___f_2095_);
v___x_2121_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2116_, v___x_2117_, v___x_2120_, v___f_2096_);
return v___x_2121_;
}
v___jp_2122_:
{
if (v_response_2097_ == 0)
{
lean_dec_ref(v___f_2101_);
lean_dec_ref(v___f_2100_);
lean_dec_ref(v___x_2099_);
lean_dec_ref(v_live_2098_);
v_selectables_2115_ = v_selectables_2123_;
goto v___jp_2114_;
}
else
{
lean_object* v_response_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v_selectables_2128_; 
v_response_2124_ = lean_ctor_get(v_live_2098_, 1);
lean_inc_ref(v_response_2124_);
lean_dec_ref(v_live_2098_);
v___x_2125_ = l_Std_Channel_recvSelector___redArg(v___x_2099_, v_response_2124_);
v___x_2126_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2126_, 0, lean_box(0));
lean_closure_set(v___x_2126_, 1, lean_box(0));
lean_closure_set(v___x_2126_, 2, lean_box(0));
lean_closure_set(v___x_2126_, 3, v___f_2100_);
lean_closure_set(v___x_2126_, 4, v___f_2101_);
v___x_2127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2125_);
lean_ctor_set(v___x_2127_, 1, v___x_2126_);
v_selectables_2128_ = lean_array_push(v_selectables_2123_, v___x_2127_);
v_selectables_2115_ = v_selectables_2128_;
goto v___jp_2114_;
}
}
v___jp_2129_:
{
if (v_requestBody_2102_ == 0)
{
lean_dec_ref(v___f_2105_);
lean_dec_ref(v___f_2104_);
lean_dec_ref(v___f_2103_);
v_selectables_2123_ = v_selectables_2130_;
goto v___jp_2122_;
}
else
{
lean_object* v_requestStream_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v_selectables_2136_; 
v_requestStream_2131_ = lean_ctor_get(v_live_2098_, 0);
lean_inc_ref(v_requestStream_2131_);
v___x_2132_ = l_Std_Http_Body_Stream_interestSelector(v_requestStream_2131_);
v___x_2133_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2133_, 0, lean_box(0));
lean_closure_set(v___x_2133_, 1, lean_box(0));
lean_closure_set(v___x_2133_, 2, lean_box(0));
lean_closure_set(v___x_2133_, 3, v___f_2103_);
lean_closure_set(v___x_2133_, 4, v___f_2104_);
v___x_2134_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2134_, 0, lean_box(0));
lean_closure_set(v___x_2134_, 1, lean_box(0));
lean_closure_set(v___x_2134_, 2, lean_box(0));
lean_closure_set(v___x_2134_, 3, v___f_2105_);
lean_closure_set(v___x_2134_, 4, v___x_2133_);
v___x_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2132_);
lean_ctor_set(v___x_2135_, 1, v___x_2134_);
v_selectables_2136_ = lean_array_push(v_selectables_2130_, v___x_2135_);
v_selectables_2123_ = v_selectables_2136_;
goto v___jp_2122_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15___boxed(lean_object** _args){
lean_object* v___f_2145_ = _args[0];
lean_object* v___f_2146_ = _args[1];
lean_object* v___f_2147_ = _args[2];
lean_object* v_response_2148_ = _args[3];
lean_object* v_live_2149_ = _args[4];
lean_object* v___x_2150_ = _args[5];
lean_object* v___f_2151_ = _args[6];
lean_object* v___f_2152_ = _args[7];
lean_object* v_requestBody_2153_ = _args[8];
lean_object* v___f_2154_ = _args[9];
lean_object* v___f_2155_ = _args[10];
lean_object* v___f_2156_ = _args[11];
lean_object* v_responseBody_2157_ = _args[12];
lean_object* v_inst_2158_ = _args[13];
lean_object* v___f_2159_ = _args[14];
lean_object* v___f_2160_ = _args[15];
lean_object* v___f_2161_ = _args[16];
lean_object* v_____r_2162_ = _args[17];
lean_object* v_selectables_2163_ = _args[18];
lean_object* v___y_2164_ = _args[19];
_start:
{
uint8_t v_response_boxed_2165_; uint8_t v_requestBody_boxed_2166_; uint8_t v_responseBody_boxed_2167_; lean_object* v_res_2168_; 
v_response_boxed_2165_ = lean_unbox(v_response_2148_);
v_requestBody_boxed_2166_ = lean_unbox(v_requestBody_2153_);
v_responseBody_boxed_2167_ = lean_unbox(v_responseBody_2157_);
v_res_2168_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(v___f_2145_, v___f_2146_, v___f_2147_, v_response_boxed_2165_, v_live_2149_, v___x_2150_, v___f_2151_, v___f_2152_, v_requestBody_boxed_2166_, v___f_2154_, v___f_2155_, v___f_2156_, v_responseBody_boxed_2167_, v_inst_2158_, v___f_2159_, v___f_2160_, v___f_2161_, v_____r_2162_, v_selectables_2163_);
return v_res_2168_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16(lean_object* v___f_2169_, lean_object* v_selectables_2170_, lean_object* v___f_2171_, lean_object* v_x_2172_){
_start:
{
if (lean_ptr_tag(v_x_2172_) == 0)
{
lean_object* v_a_2174_; lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2182_; 
lean_dec_ref(v___f_2171_);
lean_dec_ref(v_selectables_2170_);
lean_dec_ref(v___f_2169_);
v_a_2174_ = lean_ctor_get(v_x_2172_, 0);
v_isSharedCheck_2182_ = !lean_is_exclusive(v_x_2172_);
if (v_isSharedCheck_2182_ == 0)
{
v___x_2176_ = v_x_2172_;
v_isShared_2177_ = v_isSharedCheck_2182_;
goto v_resetjp_2175_;
}
else
{
lean_inc(v_a_2174_);
lean_dec(v_x_2172_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2182_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2179_; 
if (v_isShared_2177_ == 0)
{
v___x_2179_ = v___x_2176_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2181_; 
v_reuseFailAlloc_2181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2181_, 0, v_a_2174_);
v___x_2179_ = v_reuseFailAlloc_2181_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
lean_object* v___x_2180_; 
v___x_2180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2180_, 0, v___x_2179_);
return v___x_2180_;
}
}
}
else
{
lean_object* v_a_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; 
v_a_2183_ = lean_ctor_get(v_x_2172_, 0);
lean_inc(v_a_2183_);
lean_dec_ref_known(v_x_2172_, 1);
v___x_2184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2184_, 0, v_a_2183_);
lean_ctor_set(v___x_2184_, 1, v___f_2169_);
v___x_2185_ = lean_array_push(v_selectables_2170_, v___x_2184_);
v___x_2186_ = lean_box(0);
v___x_2187_ = lean_apply_3(v___f_2171_, v___x_2186_, v___x_2185_, lean_box(0));
return v___x_2187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16___boxed(lean_object* v___f_2188_, lean_object* v_selectables_2189_, lean_object* v___f_2190_, lean_object* v_x_2191_, lean_object* v___y_2192_){
_start:
{
lean_object* v_res_2193_; 
v_res_2193_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16(v___f_2188_, v_selectables_2189_, v___f_2190_, v_x_2191_);
return v_res_2193_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__19(lean_object* v_data_2194_){
_start:
{
lean_object* v___x_2195_; 
v___x_2195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2195_, 0, v_data_2194_);
return v___x_2195_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9(void){
_start:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; 
v___x_2205_ = l_instInhabitedError;
v___x_2206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2206_, 0, v___x_2205_);
return v___x_2206_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(lean_object* v_inst_2214_, lean_object* v_inst_2215_, lean_object* v_inst_2216_, lean_object* v_env_2217_, lean_object* v_live_2218_, lean_object* v_sources_2219_, uint8_t v_watchWrites_2220_){
_start:
{
lean_object* v_connectionContext_2222_; lean_object* v_handler_2223_; lean_object* v_socket_2224_; lean_object* v_outbox_2225_; lean_object* v_token_2226_; lean_object* v_recv_2227_; uint8_t v_response_2228_; uint8_t v_responseBody_2229_; uint8_t v_requestBody_2230_; lean_object* v___f_2231_; lean_object* v___f_2232_; lean_object* v___f_2233_; lean_object* v___f_2234_; lean_object* v___f_2235_; lean_object* v___f_2236_; lean_object* v___f_2237_; lean_object* v___f_2238_; lean_object* v___x_2239_; lean_object* v___f_2240_; lean_object* v___f_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___f_2247_; lean_object* v_selectables_2249_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v_selectables_2262_; 
v_connectionContext_2222_ = lean_ctor_get(v_env_2217_, 6);
lean_inc_ref(v_connectionContext_2222_);
v_handler_2223_ = lean_ctor_get(v_env_2217_, 0);
lean_inc(v_handler_2223_);
v_socket_2224_ = lean_ctor_get(v_env_2217_, 3);
lean_inc(v_socket_2224_);
v_outbox_2225_ = lean_ctor_get(v_env_2217_, 4);
lean_inc_ref(v_outbox_2225_);
lean_dec_ref(v_env_2217_);
v_token_2226_ = lean_ctor_get(v_connectionContext_2222_, 1);
lean_inc_ref(v_token_2226_);
lean_dec_ref(v_connectionContext_2222_);
v_recv_2227_ = lean_ctor_get(v_sources_2219_, 0);
v_response_2228_ = lean_ctor_get_uint8(v_sources_2219_, sizeof(void*)*2);
v_responseBody_2229_ = lean_ctor_get_uint8(v_sources_2219_, sizeof(void*)*2 + 1);
v_requestBody_2230_ = lean_ctor_get_uint8(v_sources_2219_, sizeof(void*)*2 + 2);
v___f_2231_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__0));
v___f_2232_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__1));
v___f_2233_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__2));
v___f_2234_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__3));
v___f_2235_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__4));
v___f_2236_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__5));
v___f_2237_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__6));
v___f_2238_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__7));
v___x_2239_ = lean_box(v_responseBody_2229_);
lean_inc_ref_n(v_inst_2216_, 2);
lean_inc_ref_n(v_live_2218_, 2);
v___f_2240_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___boxed), 8, 6);
lean_closure_set(v___f_2240_, 0, v___f_2238_);
lean_closure_set(v___f_2240_, 1, v_inst_2215_);
lean_closure_set(v___f_2240_, 2, v_handler_2223_);
lean_closure_set(v___f_2240_, 3, v___x_2239_);
lean_closure_set(v___f_2240_, 4, v_live_2218_);
lean_closure_set(v___f_2240_, 5, v_inst_2216_);
v___f_2241_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__8));
v___x_2242_ = l_Std_CancellationToken_selector(v_token_2226_);
v___x_2243_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9);
v___x_2244_ = lean_box(v_response_2228_);
v___x_2245_ = lean_box(v_requestBody_2230_);
v___x_2246_ = lean_box(v_responseBody_2229_);
lean_inc_ref(v___f_2240_);
v___f_2247_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15___boxed), 20, 17);
lean_closure_set(v___f_2247_, 0, v___f_2238_);
lean_closure_set(v___f_2247_, 1, v___f_2240_);
lean_closure_set(v___f_2247_, 2, v___f_2241_);
lean_closure_set(v___f_2247_, 3, v___x_2244_);
lean_closure_set(v___f_2247_, 4, v_live_2218_);
lean_closure_set(v___f_2247_, 5, v___x_2243_);
lean_closure_set(v___f_2247_, 6, v___f_2235_);
lean_closure_set(v___f_2247_, 7, v___f_2237_);
lean_closure_set(v___f_2247_, 8, v___x_2245_);
lean_closure_set(v___f_2247_, 9, v___f_2234_);
lean_closure_set(v___f_2247_, 10, v___f_2236_);
lean_closure_set(v___f_2247_, 11, v___f_2235_);
lean_closure_set(v___f_2247_, 12, v___x_2246_);
lean_closure_set(v___f_2247_, 13, v_inst_2216_);
lean_closure_set(v___f_2247_, 14, v___f_2234_);
lean_closure_set(v___f_2247_, 15, v___f_2233_);
lean_closure_set(v___f_2247_, 16, v___f_2235_);
v___x_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2242_);
lean_ctor_set(v___x_2259_, 1, v___f_2231_);
v___x_2260_ = lean_unsigned_to_nat(1u);
v___x_2261_ = lean_mk_empty_array_with_capacity(v___x_2260_);
v_selectables_2262_ = lean_array_push(v___x_2261_, v___x_2259_);
if (lean_obj_tag(v_recv_2227_) == 1)
{
lean_object* v_val_2263_; lean_object* v_recvSelector_2264_; uint64_t v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v_selectables_2270_; 
v_val_2263_ = lean_ctor_get(v_recv_2227_, 0);
v_recvSelector_2264_ = lean_ctor_get(v_inst_2214_, 2);
lean_inc_ref(v_recvSelector_2264_);
lean_dec_ref(v_inst_2214_);
v___x_2265_ = lean_uint64_of_nat(v_val_2263_);
v___x_2266_ = lean_box_uint64(v___x_2265_);
v___x_2267_ = lean_apply_2(v_recvSelector_2264_, v_socket_2224_, v___x_2266_);
v___x_2268_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__12));
v___x_2269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2267_);
lean_ctor_set(v___x_2269_, 1, v___x_2268_);
v_selectables_2270_ = lean_array_push(v_selectables_2262_, v___x_2269_);
v_selectables_2249_ = v_selectables_2270_;
goto v___jp_2248_;
}
else
{
lean_dec(v_socket_2224_);
lean_dec_ref(v_inst_2214_);
v_selectables_2249_ = v_selectables_2262_;
goto v___jp_2248_;
}
v___jp_2248_:
{
if (v_watchWrites_2220_ == 0)
{
lean_object* v___x_2250_; lean_object* v___x_2251_; 
lean_dec_ref(v___f_2247_);
lean_dec_ref(v_outbox_2225_);
v___x_2250_ = lean_box(0);
v___x_2251_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(v___f_2238_, v___f_2240_, v___f_2241_, v_response_2228_, v_live_2218_, v___x_2243_, v___f_2235_, v___f_2237_, v_requestBody_2230_, v___f_2234_, v___f_2236_, v___f_2235_, v_responseBody_2229_, v_inst_2216_, v___f_2234_, v___f_2233_, v___f_2235_, v___x_2250_, v_selectables_2249_);
return v___x_2251_;
}
else
{
lean_object* v___f_2252_; lean_object* v___x_2253_; uint8_t v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
lean_dec_ref(v___f_2240_);
lean_dec_ref(v_live_2218_);
lean_dec_ref(v_inst_2216_);
v___f_2252_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16___boxed), 5, 3);
lean_closure_set(v___f_2252_, 0, v___f_2232_);
lean_closure_set(v___f_2252_, 1, v_selectables_2249_);
lean_closure_set(v___f_2252_, 2, v___f_2247_);
v___x_2253_ = lean_unsigned_to_nat(0u);
v___x_2254_ = 0;
v___x_2255_ = l_Std_Http_Internal_Outbox_lateSelector___redArg(v_outbox_2225_);
lean_dec_ref(v_outbox_2225_);
v___x_2256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2256_, 0, v___x_2255_);
v___x_2257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2257_, 0, v___x_2256_);
v___x_2258_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2253_, v___x_2254_, v___x_2257_, v___f_2252_);
return v___x_2258_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___boxed(lean_object* v_inst_2271_, lean_object* v_inst_2272_, lean_object* v_inst_2273_, lean_object* v_env_2274_, lean_object* v_live_2275_, lean_object* v_sources_2276_, lean_object* v_watchWrites_2277_, lean_object* v_a_2278_){
_start:
{
uint8_t v_watchWrites_boxed_2279_; lean_object* v_res_2280_; 
v_watchWrites_boxed_2279_ = lean_unbox(v_watchWrites_2277_);
v_res_2280_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(v_inst_2271_, v_inst_2272_, v_inst_2273_, v_env_2274_, v_live_2275_, v_sources_2276_, v_watchWrites_boxed_2279_);
lean_dec_ref(v_sources_2276_);
return v_res_2280_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll(lean_object* v_00_u03b1_2281_, lean_object* v_00_u03c3_2282_, lean_object* v_00_u03b2_2283_, lean_object* v_inst_2284_, lean_object* v_inst_2285_, lean_object* v_inst_2286_, lean_object* v_env_2287_, lean_object* v_live_2288_, lean_object* v_sources_2289_, uint8_t v_watchWrites_2290_){
_start:
{
lean_object* v___x_2292_; 
v___x_2292_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(v_inst_2284_, v_inst_2285_, v_inst_2286_, v_env_2287_, v_live_2288_, v_sources_2289_, v_watchWrites_2290_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___boxed(lean_object* v_00_u03b1_2293_, lean_object* v_00_u03c3_2294_, lean_object* v_00_u03b2_2295_, lean_object* v_inst_2296_, lean_object* v_inst_2297_, lean_object* v_inst_2298_, lean_object* v_env_2299_, lean_object* v_live_2300_, lean_object* v_sources_2301_, lean_object* v_watchWrites_2302_, lean_object* v_a_2303_){
_start:
{
uint8_t v_watchWrites_boxed_2304_; lean_object* v_res_2305_; 
v_watchWrites_boxed_2304_ = lean_unbox(v_watchWrites_2302_);
v_res_2305_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll(v_00_u03b1_2293_, v_00_u03c3_2294_, v_00_u03b2_2295_, v_inst_2296_, v_inst_2297_, v_inst_2298_, v_env_2299_, v_live_2300_, v_sources_2301_, v_watchWrites_boxed_2304_);
lean_dec_ref(v_sources_2301_);
return v_res_2305_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0(lean_object* v_x_2306_){
_start:
{
lean_object* v_r_2309_; 
if (lean_ptr_tag(v_x_2306_) == 0)
{
lean_object* v_a_2312_; lean_object* v___x_2314_; uint8_t v_isShared_2315_; uint8_t v_isSharedCheck_2320_; 
v_a_2312_ = lean_ctor_get(v_x_2306_, 0);
v_isSharedCheck_2320_ = !lean_is_exclusive(v_x_2306_);
if (v_isSharedCheck_2320_ == 0)
{
v___x_2314_ = v_x_2306_;
v_isShared_2315_ = v_isSharedCheck_2320_;
goto v_resetjp_2313_;
}
else
{
lean_inc(v_a_2312_);
lean_dec(v_x_2306_);
v___x_2314_ = lean_box(0);
v_isShared_2315_ = v_isSharedCheck_2320_;
goto v_resetjp_2313_;
}
v_resetjp_2313_:
{
lean_object* v___x_2317_; 
if (v_isShared_2315_ == 0)
{
v___x_2317_ = v___x_2314_;
goto v_reusejp_2316_;
}
else
{
lean_object* v_reuseFailAlloc_2319_; 
v_reuseFailAlloc_2319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2319_, 0, v_a_2312_);
v___x_2317_ = v_reuseFailAlloc_2319_;
goto v_reusejp_2316_;
}
v_reusejp_2316_:
{
lean_object* v___x_2318_; 
v___x_2318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2317_);
return v___x_2318_;
}
}
}
else
{
lean_object* v_a_2321_; lean_object* v_a_2322_; 
v_a_2321_ = lean_ctor_get(v_x_2306_, 0);
lean_inc(v_a_2321_);
lean_dec_ref_known(v_x_2306_, 1);
v_a_2322_ = lean_ctor_get(v_a_2321_, 0);
lean_inc(v_a_2322_);
lean_dec(v_a_2321_);
v_r_2309_ = v_a_2322_;
goto v___jp_2308_;
}
v___jp_2308_:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2310_, 0, v_r_2309_);
v___x_2311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2311_, 0, v___x_2310_);
return v___x_2311_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0___boxed(lean_object* v_x_2323_, lean_object* v___y_2324_){
_start:
{
lean_object* v_res_2325_; 
v_res_2325_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0(v_x_2323_);
return v_res_2325_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1(lean_object* v_line_2326_, lean_object* v_a_2327_, lean_object* v_live_2328_, lean_object* v_x_2329_){
_start:
{
if (lean_ptr_tag(v_x_2329_) == 0)
{
lean_object* v_a_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2343_; 
v_a_2331_ = lean_ctor_get(v_x_2329_, 0);
v_isSharedCheck_2343_ = !lean_is_exclusive(v_x_2329_);
if (v_isSharedCheck_2343_ == 0)
{
v___x_2333_ = v_x_2329_;
v_isShared_2334_ = v_isSharedCheck_2343_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_a_2331_);
lean_dec(v_x_2329_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2343_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
lean_object* v___x_2336_; 
if (v_isShared_2334_ == 0)
{
v___x_2336_ = v___x_2333_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2342_; 
v_reuseFailAlloc_2342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2342_, 0, v_a_2331_);
v___x_2336_ = v_reuseFailAlloc_2342_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; 
v___x_2337_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2337_, 0, v_line_2326_);
lean_ctor_set(v___x_2337_, 1, v_a_2327_);
lean_ctor_set(v___x_2337_, 2, v___x_2336_);
v___x_2338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2338_, 0, v___x_2337_);
lean_ctor_set(v___x_2338_, 1, v_live_2328_);
v___x_2339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2339_, 0, v___x_2338_);
v___x_2340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2339_);
v___x_2341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2341_, 0, v___x_2340_);
return v___x_2341_;
}
}
}
else
{
lean_object* v___x_2344_; 
lean_dec_ref(v_live_2328_);
lean_dec(v_a_2327_);
lean_dec_ref(v_line_2326_);
v___x_2344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2344_, 0, v_x_2329_);
return v___x_2344_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1___boxed(lean_object* v_line_2345_, lean_object* v_a_2346_, lean_object* v_live_2347_, lean_object* v_x_2348_, lean_object* v___y_2349_){
_start:
{
lean_object* v_res_2350_; 
v_res_2350_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1(v_line_2345_, v_a_2346_, v_live_2347_, v_x_2348_);
return v_res_2350_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2(lean_object* v_line_2351_, lean_object* v_a_2352_, lean_object* v_x_2353_, lean_object* v_requestStream_2354_, lean_object* v_response_2355_, lean_object* v___x_2356_, lean_object* v_continueAnswer_2357_, lean_object* v_____r_2358_){
_start:
{
lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2360_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2360_, 0, v_line_2351_);
lean_ctor_set(v___x_2360_, 1, v_a_2352_);
lean_ctor_set(v___x_2360_, 2, v_x_2353_);
v___x_2361_ = lean_box(0);
v___x_2362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2362_, 0, v_requestStream_2354_);
lean_ctor_set(v___x_2362_, 1, v_response_2355_);
lean_ctor_set(v___x_2362_, 2, v___x_2361_);
lean_ctor_set(v___x_2362_, 3, v___x_2356_);
lean_ctor_set(v___x_2362_, 4, v_continueAnswer_2357_);
v___x_2363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2363_, 0, v___x_2360_);
lean_ctor_set(v___x_2363_, 1, v___x_2362_);
v___x_2364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2364_, 0, v___x_2363_);
v___x_2365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2365_, 0, v___x_2364_);
v___x_2366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2366_, 0, v___x_2365_);
return v___x_2366_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2___boxed(lean_object* v_line_2367_, lean_object* v_a_2368_, lean_object* v_x_2369_, lean_object* v_requestStream_2370_, lean_object* v_response_2371_, lean_object* v___x_2372_, lean_object* v_continueAnswer_2373_, lean_object* v_____r_2374_, lean_object* v___y_2375_){
_start:
{
lean_object* v_res_2376_; 
v_res_2376_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2(v_line_2367_, v_a_2368_, v_x_2369_, v_requestStream_2370_, v_response_2371_, v___x_2372_, v_continueAnswer_2373_, v_____r_2374_);
return v_res_2376_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3(lean_object* v___f_2377_, lean_object* v_x_2378_){
_start:
{
if (lean_ptr_tag(v_x_2378_) == 0)
{
lean_object* v_a_2380_; lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2388_; 
lean_dec_ref(v___f_2377_);
v_a_2380_ = lean_ctor_get(v_x_2378_, 0);
v_isSharedCheck_2388_ = !lean_is_exclusive(v_x_2378_);
if (v_isSharedCheck_2388_ == 0)
{
v___x_2382_ = v_x_2378_;
v_isShared_2383_ = v_isSharedCheck_2388_;
goto v_resetjp_2381_;
}
else
{
lean_inc(v_a_2380_);
lean_dec(v_x_2378_);
v___x_2382_ = lean_box(0);
v_isShared_2383_ = v_isSharedCheck_2388_;
goto v_resetjp_2381_;
}
v_resetjp_2381_:
{
lean_object* v___x_2385_; 
if (v_isShared_2383_ == 0)
{
v___x_2385_ = v___x_2382_;
goto v_reusejp_2384_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v_a_2380_);
v___x_2385_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2384_;
}
v_reusejp_2384_:
{
lean_object* v___x_2386_; 
v___x_2386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2386_, 0, v___x_2385_);
return v___x_2386_;
}
}
}
else
{
lean_object* v_a_2389_; lean_object* v___x_2390_; 
v_a_2389_ = lean_ctor_get(v_x_2378_, 0);
lean_inc(v_a_2389_);
lean_dec_ref_known(v_x_2378_, 1);
v___x_2390_ = lean_apply_2(v___f_2377_, v_a_2389_, lean_box(0));
return v___x_2390_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3___boxed(lean_object* v___f_2391_, lean_object* v_x_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3(v___f_2391_, v_x_2392_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4(lean_object* v_close_2395_, lean_object* v_body_2396_, uint8_t v___x_2397_, lean_object* v___f_2398_, lean_object* v___f_2399_, lean_object* v_x_2400_){
_start:
{
if (lean_ptr_tag(v_x_2400_) == 0)
{
lean_object* v_a_2402_; lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2410_; 
lean_dec_ref(v___f_2399_);
lean_dec_ref(v___f_2398_);
lean_dec(v_body_2396_);
lean_dec_ref(v_close_2395_);
v_a_2402_ = lean_ctor_get(v_x_2400_, 0);
v_isSharedCheck_2410_ = !lean_is_exclusive(v_x_2400_);
if (v_isSharedCheck_2410_ == 0)
{
v___x_2404_ = v_x_2400_;
v_isShared_2405_ = v_isSharedCheck_2410_;
goto v_resetjp_2403_;
}
else
{
lean_inc(v_a_2402_);
lean_dec(v_x_2400_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2410_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
lean_object* v___x_2407_; 
if (v_isShared_2405_ == 0)
{
v___x_2407_ = v___x_2404_;
goto v_reusejp_2406_;
}
else
{
lean_object* v_reuseFailAlloc_2409_; 
v_reuseFailAlloc_2409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2409_, 0, v_a_2402_);
v___x_2407_ = v_reuseFailAlloc_2409_;
goto v_reusejp_2406_;
}
v_reusejp_2406_:
{
lean_object* v___x_2408_; 
v___x_2408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2407_);
return v___x_2408_;
}
}
}
else
{
lean_object* v_a_2411_; uint8_t v___x_2412_; 
v_a_2411_ = lean_ctor_get(v_x_2400_, 0);
lean_inc(v_a_2411_);
lean_dec_ref_known(v_x_2400_, 1);
v___x_2412_ = lean_unbox(v_a_2411_);
lean_dec(v_a_2411_);
if (v___x_2412_ == 0)
{
lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; 
lean_dec_ref(v___f_2399_);
v___x_2413_ = lean_unsigned_to_nat(0u);
v___x_2414_ = lean_apply_2(v_close_2395_, v_body_2396_, lean_box(0));
v___x_2415_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2413_, v___x_2397_, v___x_2414_, v___f_2398_);
return v___x_2415_;
}
else
{
lean_object* v___x_2416_; lean_object* v___x_2417_; 
lean_dec_ref(v___f_2398_);
lean_dec(v_body_2396_);
lean_dec_ref(v_close_2395_);
v___x_2416_ = lean_box(0);
v___x_2417_ = lean_apply_2(v___f_2399_, v___x_2416_, lean_box(0));
return v___x_2417_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4___boxed(lean_object* v_close_2418_, lean_object* v_body_2419_, lean_object* v___x_2420_, lean_object* v___f_2421_, lean_object* v___f_2422_, lean_object* v_x_2423_, lean_object* v___y_2424_){
_start:
{
uint8_t v___x_1391__boxed_2425_; lean_object* v_res_2426_; 
v___x_1391__boxed_2425_ = lean_unbox(v___x_2420_);
v_res_2426_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4(v_close_2418_, v_body_2419_, v___x_1391__boxed_2425_, v___f_2421_, v___f_2422_, v_x_2423_);
return v_res_2426_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5(lean_object* v_line_2427_, lean_object* v_a_2428_, lean_object* v_live_2429_, lean_object* v_requestStream_2430_, lean_object* v_response_2431_, lean_object* v___x_2432_, lean_object* v_continueAnswer_2433_, lean_object* v_close_2434_, lean_object* v_body_2435_, uint8_t v___x_2436_, lean_object* v_isClosed_2437_, lean_object* v_x_2438_){
_start:
{
if (lean_ptr_tag(v_x_2438_) == 0)
{
lean_object* v_a_2446_; lean_object* v___x_2448_; uint8_t v_isShared_2449_; uint8_t v_isSharedCheck_2454_; 
lean_dec_ref(v_isClosed_2437_);
lean_dec(v_body_2435_);
lean_dec_ref(v_close_2434_);
lean_dec(v_continueAnswer_2433_);
lean_dec(v___x_2432_);
lean_dec_ref(v_response_2431_);
lean_dec_ref(v_requestStream_2430_);
lean_dec_ref(v_live_2429_);
lean_dec(v_a_2428_);
lean_dec_ref(v_line_2427_);
v_a_2446_ = lean_ctor_get(v_x_2438_, 0);
v_isSharedCheck_2454_ = !lean_is_exclusive(v_x_2438_);
if (v_isSharedCheck_2454_ == 0)
{
v___x_2448_ = v_x_2438_;
v_isShared_2449_ = v_isSharedCheck_2454_;
goto v_resetjp_2447_;
}
else
{
lean_inc(v_a_2446_);
lean_dec(v_x_2438_);
v___x_2448_ = lean_box(0);
v_isShared_2449_ = v_isSharedCheck_2454_;
goto v_resetjp_2447_;
}
v_resetjp_2447_:
{
lean_object* v___x_2451_; 
if (v_isShared_2449_ == 0)
{
v___x_2451_ = v___x_2448_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v_a_2446_);
v___x_2451_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
lean_object* v___x_2452_; 
v___x_2452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2452_, 0, v___x_2451_);
return v___x_2452_;
}
}
}
else
{
lean_object* v_a_2455_; 
v_a_2455_ = lean_ctor_get(v_x_2438_, 0);
if (lean_obj_tag(v_a_2455_) == 1)
{
lean_object* v_val_2456_; 
v_val_2456_ = lean_ctor_get(v_a_2455_, 0);
if (lean_obj_tag(v_val_2456_) == 0)
{
lean_object* v___f_2457_; lean_object* v___f_2458_; lean_object* v___x_2459_; lean_object* v___f_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; 
lean_dec_ref(v_live_2429_);
v___f_2457_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2___boxed), 9, 7);
lean_closure_set(v___f_2457_, 0, v_line_2427_);
lean_closure_set(v___f_2457_, 1, v_a_2428_);
lean_closure_set(v___f_2457_, 2, v_x_2438_);
lean_closure_set(v___f_2457_, 3, v_requestStream_2430_);
lean_closure_set(v___f_2457_, 4, v_response_2431_);
lean_closure_set(v___f_2457_, 5, v___x_2432_);
lean_closure_set(v___f_2457_, 6, v_continueAnswer_2433_);
lean_inc_ref(v___f_2457_);
v___f_2458_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2458_, 0, v___f_2457_);
v___x_2459_ = lean_box(v___x_2436_);
lean_inc(v_body_2435_);
v___f_2460_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_2460_, 0, v_close_2434_);
lean_closure_set(v___f_2460_, 1, v_body_2435_);
lean_closure_set(v___f_2460_, 2, v___x_2459_);
lean_closure_set(v___f_2460_, 3, v___f_2458_);
lean_closure_set(v___f_2460_, 4, v___f_2457_);
v___x_2461_ = lean_unsigned_to_nat(0u);
v___x_2462_ = lean_apply_2(v_isClosed_2437_, v_body_2435_, lean_box(0));
v___x_2463_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2461_, v___x_2436_, v___x_2462_, v___f_2460_);
return v___x_2463_;
}
else
{
lean_dec_ref(v_isClosed_2437_);
lean_dec(v_body_2435_);
lean_dec_ref(v_close_2434_);
lean_dec(v_continueAnswer_2433_);
lean_dec(v___x_2432_);
lean_dec_ref(v_response_2431_);
lean_dec_ref(v_requestStream_2430_);
goto v___jp_2440_;
}
}
else
{
lean_dec_ref(v_isClosed_2437_);
lean_dec(v_body_2435_);
lean_dec_ref(v_close_2434_);
lean_dec(v_continueAnswer_2433_);
lean_dec(v___x_2432_);
lean_dec_ref(v_response_2431_);
lean_dec_ref(v_requestStream_2430_);
goto v___jp_2440_;
}
}
v___jp_2440_:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2441_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2441_, 0, v_line_2427_);
lean_ctor_set(v___x_2441_, 1, v_a_2428_);
lean_ctor_set(v___x_2441_, 2, v_x_2438_);
v___x_2442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2442_, 0, v___x_2441_);
lean_ctor_set(v___x_2442_, 1, v_live_2429_);
v___x_2443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2442_);
v___x_2444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2444_, 0, v___x_2443_);
v___x_2445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2445_, 0, v___x_2444_);
return v___x_2445_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5___boxed(lean_object* v_line_2464_, lean_object* v_a_2465_, lean_object* v_live_2466_, lean_object* v_requestStream_2467_, lean_object* v_response_2468_, lean_object* v___x_2469_, lean_object* v_continueAnswer_2470_, lean_object* v_close_2471_, lean_object* v_body_2472_, lean_object* v___x_2473_, lean_object* v_isClosed_2474_, lean_object* v_x_2475_, lean_object* v___y_2476_){
_start:
{
uint8_t v___x_1440__boxed_2477_; lean_object* v_res_2478_; 
v___x_1440__boxed_2477_ = lean_unbox(v___x_2473_);
v_res_2478_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5(v_line_2464_, v_a_2465_, v_live_2466_, v_requestStream_2467_, v_response_2468_, v___x_2469_, v_continueAnswer_2470_, v_close_2471_, v_body_2472_, v___x_1440__boxed_2477_, v_isClosed_2474_, v_x_2475_);
return v_res_2478_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6(lean_object* v_s_2481_, lean_object* v_line_2482_, lean_object* v_live_2483_, lean_object* v_requestStream_2484_, lean_object* v_response_2485_, lean_object* v___x_2486_, lean_object* v_continueAnswer_2487_, lean_object* v_close_2488_, lean_object* v_body_2489_, lean_object* v_isClosed_2490_, lean_object* v_tryRecv_2491_, lean_object* v___f_2492_, lean_object* v_x_2493_){
_start:
{
if (lean_ptr_tag(v_x_2493_) == 0)
{
lean_object* v_a_2495_; lean_object* v___x_2497_; uint8_t v_isShared_2498_; uint8_t v_isSharedCheck_2503_; 
lean_dec_ref(v___f_2492_);
lean_dec_ref(v_tryRecv_2491_);
lean_dec_ref(v_isClosed_2490_);
lean_dec(v_body_2489_);
lean_dec_ref(v_close_2488_);
lean_dec(v_continueAnswer_2487_);
lean_dec(v___x_2486_);
lean_dec_ref(v_response_2485_);
lean_dec_ref(v_requestStream_2484_);
lean_dec_ref(v_live_2483_);
lean_dec_ref(v_line_2482_);
lean_dec_ref(v_s_2481_);
v_a_2495_ = lean_ctor_get(v_x_2493_, 0);
v_isSharedCheck_2503_ = !lean_is_exclusive(v_x_2493_);
if (v_isSharedCheck_2503_ == 0)
{
v___x_2497_ = v_x_2493_;
v_isShared_2498_ = v_isSharedCheck_2503_;
goto v_resetjp_2496_;
}
else
{
lean_inc(v_a_2495_);
lean_dec(v_x_2493_);
v___x_2497_ = lean_box(0);
v_isShared_2498_ = v_isSharedCheck_2503_;
goto v_resetjp_2496_;
}
v_resetjp_2496_:
{
lean_object* v___x_2500_; 
if (v_isShared_2498_ == 0)
{
v___x_2500_ = v___x_2497_;
goto v_reusejp_2499_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v_a_2495_);
v___x_2500_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2499_;
}
v_reusejp_2499_:
{
lean_object* v___x_2501_; 
v___x_2501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2500_);
return v___x_2501_;
}
}
}
else
{
lean_object* v_a_2504_; lean_object* v___x_2506_; uint8_t v_isShared_2507_; uint8_t v_isSharedCheck_2525_; 
v_a_2504_ = lean_ctor_get(v_x_2493_, 0);
v_isSharedCheck_2525_ = !lean_is_exclusive(v_x_2493_);
if (v_isSharedCheck_2525_ == 0)
{
v___x_2506_ = v_x_2493_;
v_isShared_2507_ = v_isSharedCheck_2525_;
goto v_resetjp_2505_;
}
else
{
lean_inc(v_a_2504_);
lean_dec(v_x_2493_);
v___x_2506_ = lean_box(0);
v_isShared_2507_ = v_isSharedCheck_2525_;
goto v_resetjp_2505_;
}
v_resetjp_2505_:
{
uint8_t v___x_2508_; 
lean_inc(v_a_2504_);
lean_inc_ref(v_line_2482_);
v___x_2508_ = l_Std_Http_Server_Driver_writesBody(v_s_2481_, v_line_2482_, v_a_2504_);
if (v___x_2508_ == 0)
{
lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2513_; 
lean_dec_ref(v___f_2492_);
lean_dec_ref(v_tryRecv_2491_);
lean_dec_ref(v_isClosed_2490_);
lean_dec(v_body_2489_);
lean_dec_ref(v_close_2488_);
lean_dec(v_continueAnswer_2487_);
lean_dec(v___x_2486_);
lean_dec_ref(v_response_2485_);
lean_dec_ref(v_requestStream_2484_);
v___x_2509_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___closed__0));
v___x_2510_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2510_, 0, v_line_2482_);
lean_ctor_set(v___x_2510_, 1, v_a_2504_);
lean_ctor_set(v___x_2510_, 2, v___x_2509_);
v___x_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2510_);
lean_ctor_set(v___x_2511_, 1, v_live_2483_);
if (v_isShared_2507_ == 0)
{
lean_ctor_set(v___x_2506_, 0, v___x_2511_);
v___x_2513_ = v___x_2506_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2515_; 
v_reuseFailAlloc_2515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2515_, 0, v___x_2511_);
v___x_2513_ = v_reuseFailAlloc_2515_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
lean_object* v___x_2514_; 
v___x_2514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2514_, 0, v___x_2513_);
return v___x_2514_;
}
}
else
{
lean_object* v___f_2516_; uint8_t v___x_2517_; lean_object* v___x_2518_; lean_object* v___f_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; 
lean_del_object(v___x_2506_);
lean_inc_ref(v_live_2483_);
lean_inc(v_a_2504_);
lean_inc_ref(v_line_2482_);
v___f_2516_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_2516_, 0, v_line_2482_);
lean_closure_set(v___f_2516_, 1, v_a_2504_);
lean_closure_set(v___f_2516_, 2, v_live_2483_);
v___x_2517_ = 0;
v___x_2518_ = lean_box(v___x_2517_);
lean_inc(v_body_2489_);
v___f_2519_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5___boxed), 13, 11);
lean_closure_set(v___f_2519_, 0, v_line_2482_);
lean_closure_set(v___f_2519_, 1, v_a_2504_);
lean_closure_set(v___f_2519_, 2, v_live_2483_);
lean_closure_set(v___f_2519_, 3, v_requestStream_2484_);
lean_closure_set(v___f_2519_, 4, v_response_2485_);
lean_closure_set(v___f_2519_, 5, v___x_2486_);
lean_closure_set(v___f_2519_, 6, v_continueAnswer_2487_);
lean_closure_set(v___f_2519_, 7, v_close_2488_);
lean_closure_set(v___f_2519_, 8, v_body_2489_);
lean_closure_set(v___f_2519_, 9, v___x_2518_);
lean_closure_set(v___f_2519_, 10, v_isClosed_2490_);
v___x_2520_ = lean_unsigned_to_nat(0u);
v___x_2521_ = lean_apply_2(v_tryRecv_2491_, v_body_2489_, lean_box(0));
v___x_2522_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2520_, v___x_2517_, v___x_2521_, v___f_2519_);
v___x_2523_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2520_, v___x_2517_, v___x_2522_, v___f_2516_);
v___x_2524_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2520_, v___x_2517_, v___x_2523_, v___f_2492_);
return v___x_2524_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___boxed(lean_object* v_s_2526_, lean_object* v_line_2527_, lean_object* v_live_2528_, lean_object* v_requestStream_2529_, lean_object* v_response_2530_, lean_object* v___x_2531_, lean_object* v_continueAnswer_2532_, lean_object* v_close_2533_, lean_object* v_body_2534_, lean_object* v_isClosed_2535_, lean_object* v_tryRecv_2536_, lean_object* v___f_2537_, lean_object* v_x_2538_, lean_object* v___y_2539_){
_start:
{
lean_object* v_res_2540_; 
v_res_2540_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6(v_s_2526_, v_line_2527_, v_live_2528_, v_requestStream_2529_, v_response_2530_, v___x_2531_, v_continueAnswer_2532_, v_close_2533_, v_body_2534_, v_isClosed_2535_, v_tryRecv_2536_, v___f_2537_, v_x_2538_);
return v_res_2540_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(lean_object* v_inst_2542_, lean_object* v_s_2543_, lean_object* v_live_2544_, lean_object* v_res_2545_){
_start:
{
lean_object* v_requestStream_2547_; lean_object* v_response_2548_; lean_object* v_continueAnswer_2549_; lean_object* v___x_2551_; uint8_t v_isShared_2552_; uint8_t v_isSharedCheck_2570_; 
v_requestStream_2547_ = lean_ctor_get(v_live_2544_, 0);
v_response_2548_ = lean_ctor_get(v_live_2544_, 1);
v_continueAnswer_2549_ = lean_ctor_get(v_live_2544_, 4);
v_isSharedCheck_2570_ = !lean_is_exclusive(v_live_2544_);
if (v_isSharedCheck_2570_ == 0)
{
lean_object* v_unused_2571_; lean_object* v_unused_2572_; 
v_unused_2571_ = lean_ctor_get(v_live_2544_, 3);
lean_dec(v_unused_2571_);
v_unused_2572_ = lean_ctor_get(v_live_2544_, 2);
lean_dec(v_unused_2572_);
v___x_2551_ = v_live_2544_;
v_isShared_2552_ = v_isSharedCheck_2570_;
goto v_resetjp_2550_;
}
else
{
lean_inc(v_continueAnswer_2549_);
lean_inc(v_response_2548_);
lean_inc(v_requestStream_2547_);
lean_dec(v_live_2544_);
v___x_2551_ = lean_box(0);
v_isShared_2552_ = v_isSharedCheck_2570_;
goto v_resetjp_2550_;
}
v_resetjp_2550_:
{
lean_object* v_line_2553_; lean_object* v_body_2554_; lean_object* v_close_2555_; lean_object* v_isClosed_2556_; lean_object* v_tryRecv_2557_; lean_object* v_getKnownSize_2558_; lean_object* v___f_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v_live_2563_; 
v_line_2553_ = lean_ctor_get(v_res_2545_, 0);
lean_inc_ref(v_line_2553_);
v_body_2554_ = lean_ctor_get(v_res_2545_, 1);
lean_inc_n(v_body_2554_, 2);
lean_dec_ref(v_res_2545_);
v_close_2555_ = lean_ctor_get(v_inst_2542_, 1);
lean_inc_ref(v_close_2555_);
v_isClosed_2556_ = lean_ctor_get(v_inst_2542_, 2);
lean_inc_ref(v_isClosed_2556_);
v_tryRecv_2557_ = lean_ctor_get(v_inst_2542_, 4);
lean_inc_ref(v_tryRecv_2557_);
v_getKnownSize_2558_ = lean_ctor_get(v_inst_2542_, 5);
lean_inc_ref(v_getKnownSize_2558_);
lean_dec_ref(v_inst_2542_);
v___f_2559_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___closed__0));
v___x_2560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2560_, 0, v_body_2554_);
v___x_2561_ = lean_box(0);
lean_inc(v_continueAnswer_2549_);
lean_inc_ref(v_response_2548_);
lean_inc_ref(v_requestStream_2547_);
if (v_isShared_2552_ == 0)
{
lean_ctor_set(v___x_2551_, 3, v___x_2561_);
lean_ctor_set(v___x_2551_, 2, v___x_2560_);
v_live_2563_ = v___x_2551_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2569_; 
v_reuseFailAlloc_2569_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2569_, 0, v_requestStream_2547_);
lean_ctor_set(v_reuseFailAlloc_2569_, 1, v_response_2548_);
lean_ctor_set(v_reuseFailAlloc_2569_, 2, v___x_2560_);
lean_ctor_set(v_reuseFailAlloc_2569_, 3, v___x_2561_);
lean_ctor_set(v_reuseFailAlloc_2569_, 4, v_continueAnswer_2549_);
v_live_2563_ = v_reuseFailAlloc_2569_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
lean_object* v___f_2564_; lean_object* v___x_2565_; uint8_t v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; 
lean_inc(v_body_2554_);
v___f_2564_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___boxed), 14, 12);
lean_closure_set(v___f_2564_, 0, v_s_2543_);
lean_closure_set(v___f_2564_, 1, v_line_2553_);
lean_closure_set(v___f_2564_, 2, v_live_2563_);
lean_closure_set(v___f_2564_, 3, v_requestStream_2547_);
lean_closure_set(v___f_2564_, 4, v_response_2548_);
lean_closure_set(v___f_2564_, 5, v___x_2561_);
lean_closure_set(v___f_2564_, 6, v_continueAnswer_2549_);
lean_closure_set(v___f_2564_, 7, v_close_2555_);
lean_closure_set(v___f_2564_, 8, v_body_2554_);
lean_closure_set(v___f_2564_, 9, v_isClosed_2556_);
lean_closure_set(v___f_2564_, 10, v_tryRecv_2557_);
lean_closure_set(v___f_2564_, 11, v___f_2559_);
v___x_2565_ = lean_unsigned_to_nat(0u);
v___x_2566_ = 0;
v___x_2567_ = lean_apply_2(v_getKnownSize_2558_, v_body_2554_, lean_box(0));
v___x_2568_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2565_, v___x_2566_, v___x_2567_, v___f_2564_);
return v___x_2568_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___boxed(lean_object* v_inst_2573_, lean_object* v_s_2574_, lean_object* v_live_2575_, lean_object* v_res_2576_, lean_object* v_a_2577_){
_start:
{
lean_object* v_res_2578_; 
v_res_2578_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(v_inst_2573_, v_s_2574_, v_live_2575_, v_res_2576_);
return v_res_2578_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded(lean_object* v_00_u03b2_2579_, lean_object* v_inst_2580_, lean_object* v_s_2581_, lean_object* v_live_2582_, lean_object* v_res_2583_){
_start:
{
lean_object* v___x_2585_; 
v___x_2585_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(v_inst_2580_, v_s_2581_, v_live_2582_, v_res_2583_);
return v___x_2585_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___boxed(lean_object* v_00_u03b2_2586_, lean_object* v_inst_2587_, lean_object* v_s_2588_, lean_object* v_live_2589_, lean_object* v_res_2590_, lean_object* v_a_2591_){
_start:
{
lean_object* v_res_2592_; 
v_res_2592_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded(v_00_u03b2_2586_, v_inst_2587_, v_s_2588_, v_live_2589_, v_res_2590_);
return v_res_2592_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0(lean_object* v_live_2593_, lean_object* v_x_2594_){
_start:
{
if (lean_ptr_tag(v_x_2594_) == 0)
{
lean_object* v_a_2596_; lean_object* v___x_2598_; uint8_t v_isShared_2599_; uint8_t v_isSharedCheck_2604_; 
lean_dec_ref(v_live_2593_);
v_a_2596_ = lean_ctor_get(v_x_2594_, 0);
v_isSharedCheck_2604_ = !lean_is_exclusive(v_x_2594_);
if (v_isSharedCheck_2604_ == 0)
{
v___x_2598_ = v_x_2594_;
v_isShared_2599_ = v_isSharedCheck_2604_;
goto v_resetjp_2597_;
}
else
{
lean_inc(v_a_2596_);
lean_dec(v_x_2594_);
v___x_2598_ = lean_box(0);
v_isShared_2599_ = v_isSharedCheck_2604_;
goto v_resetjp_2597_;
}
v_resetjp_2597_:
{
lean_object* v___x_2601_; 
if (v_isShared_2599_ == 0)
{
v___x_2601_ = v___x_2598_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v_a_2596_);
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
else
{
lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2614_; 
v_isSharedCheck_2614_ = !lean_is_exclusive(v_x_2594_);
if (v_isSharedCheck_2614_ == 0)
{
lean_object* v_unused_2615_; 
v_unused_2615_ = lean_ctor_get(v_x_2594_, 0);
lean_dec(v_unused_2615_);
v___x_2606_ = v_x_2594_;
v_isShared_2607_ = v_isSharedCheck_2614_;
goto v_resetjp_2605_;
}
else
{
lean_dec(v_x_2594_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2614_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2611_; 
v___x_2608_ = lean_box(0);
v___x_2609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2609_, 0, v___x_2608_);
lean_ctor_set(v___x_2609_, 1, v_live_2593_);
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 0, v___x_2609_);
v___x_2611_ = v___x_2606_;
goto v_reusejp_2610_;
}
else
{
lean_object* v_reuseFailAlloc_2613_; 
v_reuseFailAlloc_2613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2613_, 0, v___x_2609_);
v___x_2611_ = v_reuseFailAlloc_2613_;
goto v_reusejp_2610_;
}
v_reusejp_2610_:
{
lean_object* v___x_2612_; 
v___x_2612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2612_, 0, v___x_2611_);
return v___x_2612_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0___boxed(lean_object* v_live_2616_, lean_object* v_x_2617_, lean_object* v___y_2618_){
_start:
{
lean_object* v_res_2619_; 
v_res_2619_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0(v_live_2616_, v_x_2617_);
return v_res_2619_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1(uint8_t v___y_2620_, lean_object* v_live_2621_, lean_object* v_x_2622_){
_start:
{
if (lean_ptr_tag(v_x_2622_) == 0)
{
lean_object* v_a_2624_; lean_object* v___x_2626_; uint8_t v_isShared_2627_; uint8_t v_isSharedCheck_2632_; 
lean_dec_ref(v_live_2621_);
v_a_2624_ = lean_ctor_get(v_x_2622_, 0);
v_isSharedCheck_2632_ = !lean_is_exclusive(v_x_2622_);
if (v_isSharedCheck_2632_ == 0)
{
v___x_2626_ = v_x_2622_;
v_isShared_2627_ = v_isSharedCheck_2632_;
goto v_resetjp_2625_;
}
else
{
lean_inc(v_a_2624_);
lean_dec(v_x_2622_);
v___x_2626_ = lean_box(0);
v_isShared_2627_ = v_isSharedCheck_2632_;
goto v_resetjp_2625_;
}
v_resetjp_2625_:
{
lean_object* v___x_2629_; 
if (v_isShared_2627_ == 0)
{
v___x_2629_ = v___x_2626_;
goto v_reusejp_2628_;
}
else
{
lean_object* v_reuseFailAlloc_2631_; 
v_reuseFailAlloc_2631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2631_, 0, v_a_2624_);
v___x_2629_ = v_reuseFailAlloc_2631_;
goto v_reusejp_2628_;
}
v_reusejp_2628_:
{
lean_object* v___x_2630_; 
v___x_2630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2629_);
return v___x_2630_;
}
}
}
else
{
lean_object* v_a_2633_; lean_object* v___x_2635_; uint8_t v_isShared_2636_; uint8_t v_isSharedCheck_2644_; 
v_a_2633_ = lean_ctor_get(v_x_2622_, 0);
v_isSharedCheck_2644_ = !lean_is_exclusive(v_x_2622_);
if (v_isSharedCheck_2644_ == 0)
{
v___x_2635_ = v_x_2622_;
v_isShared_2636_ = v_isSharedCheck_2644_;
goto v_resetjp_2634_;
}
else
{
lean_inc(v_a_2633_);
lean_dec(v_x_2622_);
v___x_2635_ = lean_box(0);
v_isShared_2636_ = v_isSharedCheck_2644_;
goto v_resetjp_2634_;
}
v_resetjp_2634_:
{
lean_object* v___x_2637_; uint8_t v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2641_; 
v___x_2637_ = lean_alloc_ctor(9, 0, 2);
v___x_2638_ = lean_unbox(v_a_2633_);
lean_dec(v_a_2633_);
lean_ctor_set_uint8(v___x_2637_, 0, v___x_2638_);
lean_ctor_set_uint8(v___x_2637_, 1, v___y_2620_);
v___x_2639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2637_);
lean_ctor_set(v___x_2639_, 1, v_live_2621_);
if (v_isShared_2636_ == 0)
{
lean_ctor_set(v___x_2635_, 0, v___x_2639_);
v___x_2641_ = v___x_2635_;
goto v_reusejp_2640_;
}
else
{
lean_object* v_reuseFailAlloc_2643_; 
v_reuseFailAlloc_2643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2643_, 0, v___x_2639_);
v___x_2641_ = v_reuseFailAlloc_2643_;
goto v_reusejp_2640_;
}
v_reusejp_2640_:
{
lean_object* v___x_2642_; 
v___x_2642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2641_);
return v___x_2642_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1___boxed(lean_object* v___y_2645_, lean_object* v_live_2646_, lean_object* v_x_2647_, lean_object* v___y_2648_){
_start:
{
uint8_t v___y_708__boxed_2649_; lean_object* v_res_2650_; 
v___y_708__boxed_2649_ = lean_unbox(v___y_2645_);
v_res_2650_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1(v___y_708__boxed_2649_, v_live_2646_, v_x_2647_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2(lean_object* v_live_2651_, lean_object* v_wd_2652_, lean_object* v_x_2653_){
_start:
{
uint8_t v___y_2656_; 
if (lean_ptr_tag(v_x_2653_) == 0)
{
lean_object* v_a_2668_; lean_object* v___x_2670_; uint8_t v_isShared_2671_; uint8_t v_isSharedCheck_2676_; 
lean_dec_ref(v_wd_2652_);
lean_dec_ref(v_live_2651_);
v_a_2668_ = lean_ctor_get(v_x_2653_, 0);
v_isSharedCheck_2676_ = !lean_is_exclusive(v_x_2653_);
if (v_isSharedCheck_2676_ == 0)
{
v___x_2670_ = v_x_2653_;
v_isShared_2671_ = v_isSharedCheck_2676_;
goto v_resetjp_2669_;
}
else
{
lean_inc(v_a_2668_);
lean_dec(v_x_2653_);
v___x_2670_ = lean_box(0);
v_isShared_2671_ = v_isSharedCheck_2676_;
goto v_resetjp_2669_;
}
v_resetjp_2669_:
{
lean_object* v___x_2673_; 
if (v_isShared_2671_ == 0)
{
v___x_2673_ = v___x_2670_;
goto v_reusejp_2672_;
}
else
{
lean_object* v_reuseFailAlloc_2675_; 
v_reuseFailAlloc_2675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2675_, 0, v_a_2668_);
v___x_2673_ = v_reuseFailAlloc_2675_;
goto v_reusejp_2672_;
}
v_reusejp_2672_:
{
lean_object* v___x_2674_; 
v___x_2674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2674_, 0, v___x_2673_);
return v___x_2674_;
}
}
}
else
{
lean_object* v_a_2677_; 
v_a_2677_ = lean_ctor_get(v_x_2653_, 0);
lean_inc(v_a_2677_);
lean_dec_ref_known(v_x_2653_, 1);
if (lean_obj_tag(v_a_2677_) == 1)
{
lean_object* v_val_2678_; 
v_val_2678_ = lean_ctor_get(v_a_2677_, 0);
lean_inc(v_val_2678_);
lean_dec_ref_known(v_a_2677_, 1);
if (lean_obj_tag(v_val_2678_) == 0)
{
uint8_t v___x_2679_; 
v___x_2679_ = 1;
v___y_2656_ = v___x_2679_;
goto v___jp_2655_;
}
else
{
lean_dec(v_val_2678_);
goto v___jp_2666_;
}
}
else
{
lean_dec(v_a_2677_);
goto v___jp_2666_;
}
}
v___jp_2655_:
{
lean_object* v___x_2657_; lean_object* v___f_2658_; lean_object* v___x_2659_; uint8_t v___x_2660_; uint8_t v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; 
v___x_2657_ = lean_box(v___y_2656_);
v___f_2658_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2658_, 0, v___x_2657_);
lean_closure_set(v___f_2658_, 1, v_live_2651_);
v___x_2659_ = lean_unsigned_to_nat(0u);
v___x_2660_ = 0;
v___x_2661_ = l_Std_Async_Watchdog_hasFired(v_wd_2652_);
v___x_2662_ = lean_box(v___x_2661_);
v___x_2663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2663_, 0, v___x_2662_);
v___x_2664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2663_);
v___x_2665_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2659_, v___x_2660_, v___x_2664_, v___f_2658_);
return v___x_2665_;
}
v___jp_2666_:
{
uint8_t v___x_2667_; 
v___x_2667_ = 0;
v___y_2656_ = v___x_2667_;
goto v___jp_2655_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2___boxed(lean_object* v_live_2680_, lean_object* v_wd_2681_, lean_object* v_x_2682_, lean_object* v___y_2683_){
_start:
{
lean_object* v_res_2684_; 
v_res_2684_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2(v_live_2680_, v_wd_2681_, v_x_2682_);
return v_res_2684_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(lean_object* v_inst_2685_, lean_object* v_env_2686_, lean_object* v_s_2687_, lean_object* v_live_2688_, lean_object* v_x_2689_){
_start:
{
switch(lean_obj_tag(v_x_2689_))
{
case 0:
{
lean_object* v_input_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2700_; 
lean_dec_ref(v_s_2687_);
lean_dec_ref(v_env_2686_);
lean_dec_ref(v_inst_2685_);
v_input_2691_ = lean_ctor_get(v_x_2689_, 0);
v_isSharedCheck_2700_ = !lean_is_exclusive(v_x_2689_);
if (v_isSharedCheck_2700_ == 0)
{
v___x_2693_ = v_x_2689_;
v_isShared_2694_ = v_isSharedCheck_2700_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_input_2691_);
lean_dec(v_x_2689_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2700_;
goto v_resetjp_2692_;
}
v_resetjp_2692_:
{
lean_object* v___x_2695_; lean_object* v___x_2697_; 
v___x_2695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2695_, 0, v_input_2691_);
lean_ctor_set(v___x_2695_, 1, v_live_2688_);
if (v_isShared_2694_ == 0)
{
lean_ctor_set_tag(v___x_2693_, 1);
lean_ctor_set(v___x_2693_, 0, v___x_2695_);
v___x_2697_ = v___x_2693_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2699_; 
v_reuseFailAlloc_2699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2699_, 0, v___x_2695_);
v___x_2697_ = v_reuseFailAlloc_2699_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
lean_object* v___x_2698_; 
v___x_2698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2698_, 0, v___x_2697_);
return v___x_2698_;
}
}
}
case 1:
{
lean_object* v_result_2701_; lean_object* v___x_2703_; uint8_t v_isShared_2704_; uint8_t v_isSharedCheck_2733_; 
lean_dec_ref(v_env_2686_);
v_result_2701_ = lean_ctor_get(v_x_2689_, 0);
v_isSharedCheck_2733_ = !lean_is_exclusive(v_x_2689_);
if (v_isSharedCheck_2733_ == 0)
{
v___x_2703_ = v_x_2689_;
v_isShared_2704_ = v_isSharedCheck_2733_;
goto v_resetjp_2702_;
}
else
{
lean_inc(v_result_2701_);
lean_dec(v_x_2689_);
v___x_2703_ = lean_box(0);
v_isShared_2704_ = v_isSharedCheck_2733_;
goto v_resetjp_2702_;
}
v_resetjp_2702_:
{
if (lean_ptr_tag(v_result_2701_) == 0)
{
lean_object* v_a_2705_; lean_object* v___x_2707_; uint8_t v_isShared_2708_; uint8_t v_isSharedCheck_2730_; 
lean_dec_ref(v_s_2687_);
lean_dec_ref(v_inst_2685_);
v_a_2705_ = lean_ctor_get(v_result_2701_, 0);
v_isSharedCheck_2730_ = !lean_is_exclusive(v_result_2701_);
if (v_isSharedCheck_2730_ == 0)
{
v___x_2707_ = v_result_2701_;
v_isShared_2708_ = v_isSharedCheck_2730_;
goto v_resetjp_2706_;
}
else
{
lean_inc(v_a_2705_);
lean_dec(v_result_2701_);
v___x_2707_ = lean_box(0);
v_isShared_2708_ = v_isSharedCheck_2730_;
goto v_resetjp_2706_;
}
v_resetjp_2706_:
{
lean_object* v_requestStream_2709_; lean_object* v_response_2710_; lean_object* v_responseBody_2711_; lean_object* v_continueAnswer_2712_; lean_object* v___x_2714_; uint8_t v_isShared_2715_; uint8_t v_isSharedCheck_2728_; 
v_requestStream_2709_ = lean_ctor_get(v_live_2688_, 0);
v_response_2710_ = lean_ctor_get(v_live_2688_, 1);
v_responseBody_2711_ = lean_ctor_get(v_live_2688_, 2);
v_continueAnswer_2712_ = lean_ctor_get(v_live_2688_, 4);
v_isSharedCheck_2728_ = !lean_is_exclusive(v_live_2688_);
if (v_isSharedCheck_2728_ == 0)
{
lean_object* v_unused_2729_; 
v_unused_2729_ = lean_ctor_get(v_live_2688_, 3);
lean_dec(v_unused_2729_);
v___x_2714_ = v_live_2688_;
v_isShared_2715_ = v_isSharedCheck_2728_;
goto v_resetjp_2713_;
}
else
{
lean_inc(v_continueAnswer_2712_);
lean_inc(v_responseBody_2711_);
lean_inc(v_response_2710_);
lean_inc(v_requestStream_2709_);
lean_dec(v_live_2688_);
v___x_2714_ = lean_box(0);
v_isShared_2715_ = v_isSharedCheck_2728_;
goto v_resetjp_2713_;
}
v_resetjp_2713_:
{
lean_object* v___x_2717_; 
if (v_isShared_2704_ == 0)
{
lean_ctor_set_tag(v___x_2703_, 4);
lean_ctor_set(v___x_2703_, 0, v_a_2705_);
v___x_2717_ = v___x_2703_;
goto v_reusejp_2716_;
}
else
{
lean_object* v_reuseFailAlloc_2727_; 
v_reuseFailAlloc_2727_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2727_, 0, v_a_2705_);
v___x_2717_ = v_reuseFailAlloc_2727_;
goto v_reusejp_2716_;
}
v_reusejp_2716_:
{
lean_object* v___x_2718_; lean_object* v___x_2720_; 
v___x_2718_ = lean_box(0);
if (v_isShared_2715_ == 0)
{
lean_ctor_set(v___x_2714_, 3, v___x_2718_);
v___x_2720_ = v___x_2714_;
goto v_reusejp_2719_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v_requestStream_2709_);
lean_ctor_set(v_reuseFailAlloc_2726_, 1, v_response_2710_);
lean_ctor_set(v_reuseFailAlloc_2726_, 2, v_responseBody_2711_);
lean_ctor_set(v_reuseFailAlloc_2726_, 3, v___x_2718_);
lean_ctor_set(v_reuseFailAlloc_2726_, 4, v_continueAnswer_2712_);
v___x_2720_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2719_;
}
v_reusejp_2719_:
{
lean_object* v___x_2721_; lean_object* v___x_2723_; 
v___x_2721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2721_, 0, v___x_2717_);
lean_ctor_set(v___x_2721_, 1, v___x_2720_);
if (v_isShared_2708_ == 0)
{
lean_ctor_set_tag(v___x_2707_, 1);
lean_ctor_set(v___x_2707_, 0, v___x_2721_);
v___x_2723_ = v___x_2707_;
goto v_reusejp_2722_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v___x_2721_);
v___x_2723_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2722_;
}
v_reusejp_2722_:
{
lean_object* v___x_2724_; 
v___x_2724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2724_, 0, v___x_2723_);
return v___x_2724_;
}
}
}
}
}
}
else
{
lean_object* v_a_2731_; lean_object* v___x_2732_; 
lean_del_object(v___x_2703_);
v_a_2731_ = lean_ctor_get(v_result_2701_, 0);
lean_inc(v_a_2731_);
lean_dec_ref_known(v_result_2701_, 1);
v___x_2732_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(v_inst_2685_, v_s_2687_, v_live_2688_, v_a_2731_);
return v___x_2732_;
}
}
}
case 2:
{
lean_object* v_outbox_2734_; lean_object* v___f_2735_; lean_object* v___x_2736_; uint8_t v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
lean_dec_ref(v_s_2687_);
lean_dec_ref(v_inst_2685_);
v_outbox_2734_ = lean_ctor_get(v_env_2686_, 4);
lean_inc_ref(v_outbox_2734_);
lean_dec_ref(v_env_2686_);
v___f_2735_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2735_, 0, v_live_2688_);
v___x_2736_ = lean_unsigned_to_nat(0u);
v___x_2737_ = 0;
v___x_2738_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_2734_);
v___x_2739_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2736_, v___x_2737_, v___x_2738_, v___f_2735_);
return v___x_2739_;
}
case 3:
{
lean_object* v_connectionContext_2740_; lean_object* v_wd_2741_; lean_object* v_token_2742_; lean_object* v___f_2743_; lean_object* v___x_2744_; uint8_t v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; 
lean_dec_ref(v_s_2687_);
lean_dec_ref(v_inst_2685_);
v_connectionContext_2740_ = lean_ctor_get(v_env_2686_, 6);
lean_inc_ref(v_connectionContext_2740_);
v_wd_2741_ = lean_ctor_get(v_env_2686_, 7);
lean_inc_ref(v_wd_2741_);
lean_dec_ref(v_env_2686_);
v_token_2742_ = lean_ctor_get(v_connectionContext_2740_, 1);
lean_inc_ref(v_token_2742_);
lean_dec_ref(v_connectionContext_2740_);
v___f_2743_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2743_, 0, v_live_2688_);
lean_closure_set(v___f_2743_, 1, v_wd_2741_);
v___x_2744_ = lean_unsigned_to_nat(0u);
v___x_2745_ = 0;
v___x_2746_ = l_Std_CancellationToken_getCancellationReason(v_token_2742_);
v___x_2747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2747_, 0, v___x_2746_);
v___x_2748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2748_, 0, v___x_2747_);
v___x_2749_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2744_, v___x_2745_, v___x_2748_, v___f_2743_);
return v___x_2749_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___boxed(lean_object* v_inst_2750_, lean_object* v_env_2751_, lean_object* v_s_2752_, lean_object* v_live_2753_, lean_object* v_x_2754_, lean_object* v_a_2755_){
_start:
{
lean_object* v_res_2756_; 
v_res_2756_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(v_inst_2750_, v_env_2751_, v_s_2752_, v_live_2753_, v_x_2754_);
return v_res_2756_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput(lean_object* v_00_u03b1_2757_, lean_object* v_00_u03c3_2758_, lean_object* v_inst_2759_, lean_object* v_inst_2760_, lean_object* v_env_2761_, lean_object* v_s_2762_, lean_object* v_live_2763_, lean_object* v_x_2764_){
_start:
{
lean_object* v___x_2766_; 
v___x_2766_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(v_inst_2760_, v_env_2761_, v_s_2762_, v_live_2763_, v_x_2764_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___boxed(lean_object* v_00_u03b1_2767_, lean_object* v_00_u03c3_2768_, lean_object* v_inst_2769_, lean_object* v_inst_2770_, lean_object* v_env_2771_, lean_object* v_s_2772_, lean_object* v_live_2773_, lean_object* v_x_2774_, lean_object* v_a_2775_){
_start:
{
lean_object* v_res_2776_; 
v_res_2776_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput(v_00_u03b1_2767_, v_00_u03c3_2768_, v_inst_2769_, v_inst_2770_, v_env_2771_, v_s_2772_, v_live_2773_, v_x_2774_);
lean_dec_ref(v_inst_2769_);
return v_res_2776_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0(uint8_t v___y_2777_){
_start:
{
lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; 
v___x_2779_ = lean_box(v___y_2777_);
v___x_2780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2779_);
v___x_2781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2781_, 0, v___x_2780_);
return v___x_2781_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0___boxed(lean_object* v___y_2782_, lean_object* v___y_2783_){
_start:
{
uint8_t v___y_372__boxed_2784_; lean_object* v_res_2785_; 
v___y_372__boxed_2784_ = lean_unbox(v___y_2782_);
v_res_2785_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0(v___y_372__boxed_2784_);
return v_res_2785_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1(lean_object* v_x_2786_){
_start:
{
lean_object* v___x_2788_; 
v___x_2788_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1));
return v___x_2788_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1___boxed(lean_object* v_x_2789_, lean_object* v___y_2790_){
_start:
{
lean_object* v_res_2791_; 
v_res_2791_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1(v_x_2789_);
return v_res_2791_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2(lean_object* v_requestStream_2792_, lean_object* v_response_2793_, lean_object* v_responseBody_2794_, lean_object* v_handlerTask_2795_, lean_object* v_x_2796_){
_start:
{
if (lean_ptr_tag(v_x_2796_) == 0)
{
lean_object* v_a_2798_; lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2806_; 
lean_dec(v_handlerTask_2795_);
lean_dec(v_responseBody_2794_);
lean_dec_ref(v_response_2793_);
lean_dec_ref(v_requestStream_2792_);
v_a_2798_ = lean_ctor_get(v_x_2796_, 0);
v_isSharedCheck_2806_ = !lean_is_exclusive(v_x_2796_);
if (v_isSharedCheck_2806_ == 0)
{
v___x_2800_ = v_x_2796_;
v_isShared_2801_ = v_isSharedCheck_2806_;
goto v_resetjp_2799_;
}
else
{
lean_inc(v_a_2798_);
lean_dec(v_x_2796_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2806_;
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
lean_object* v_reuseFailAlloc_2805_; 
v_reuseFailAlloc_2805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2805_, 0, v_a_2798_);
v___x_2803_ = v_reuseFailAlloc_2805_;
goto v_reusejp_2802_;
}
v_reusejp_2802_:
{
lean_object* v___x_2804_; 
v___x_2804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2804_, 0, v___x_2803_);
return v___x_2804_;
}
}
}
else
{
lean_object* v_a_2807_; lean_object* v___x_2809_; uint8_t v_isShared_2810_; uint8_t v_isSharedCheck_2820_; 
v_a_2807_ = lean_ctor_get(v_x_2796_, 0);
v_isSharedCheck_2820_ = !lean_is_exclusive(v_x_2796_);
if (v_isSharedCheck_2820_ == 0)
{
v___x_2809_ = v_x_2796_;
v_isShared_2810_ = v_isSharedCheck_2820_;
goto v_resetjp_2808_;
}
else
{
lean_inc(v_a_2807_);
lean_dec(v_x_2796_);
v___x_2809_ = lean_box(0);
v_isShared_2810_ = v_isSharedCheck_2820_;
goto v_resetjp_2808_;
}
v_resetjp_2808_:
{
lean_object* v___x_2811_; uint8_t v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2817_; 
v___x_2811_ = lean_alloc_ctor(8, 0, 1);
v___x_2812_ = lean_unbox(v_a_2807_);
lean_dec(v_a_2807_);
lean_ctor_set_uint8(v___x_2811_, 0, v___x_2812_);
v___x_2813_ = lean_box(0);
v___x_2814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2814_, 0, v_requestStream_2792_);
lean_ctor_set(v___x_2814_, 1, v_response_2793_);
lean_ctor_set(v___x_2814_, 2, v_responseBody_2794_);
lean_ctor_set(v___x_2814_, 3, v_handlerTask_2795_);
lean_ctor_set(v___x_2814_, 4, v___x_2813_);
v___x_2815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2815_, 0, v___x_2811_);
lean_ctor_set(v___x_2815_, 1, v___x_2814_);
if (v_isShared_2810_ == 0)
{
lean_ctor_set(v___x_2809_, 0, v___x_2815_);
v___x_2817_ = v___x_2809_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v___x_2815_);
v___x_2817_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
lean_object* v___x_2818_; 
v___x_2818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2818_, 0, v___x_2817_);
return v___x_2818_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2___boxed(lean_object* v_requestStream_2821_, lean_object* v_response_2822_, lean_object* v_responseBody_2823_, lean_object* v_handlerTask_2824_, lean_object* v_x_2825_, lean_object* v___y_2826_){
_start:
{
lean_object* v_res_2827_; 
v_res_2827_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2(v_requestStream_2821_, v_response_2822_, v_responseBody_2823_, v_handlerTask_2824_, v_x_2825_);
return v_res_2827_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3(lean_object* v_connectionContext_2828_, uint8_t v___x_2829_, lean_object* v_val_2830_, lean_object* v___f_2831_, lean_object* v___f_2832_, lean_object* v___f_2833_, lean_object* v_x_2834_){
_start:
{
if (lean_ptr_tag(v_x_2834_) == 0)
{
lean_object* v_a_2836_; lean_object* v___x_2838_; uint8_t v_isShared_2839_; uint8_t v_isSharedCheck_2844_; 
lean_dec_ref(v___f_2833_);
lean_dec_ref(v___f_2832_);
lean_dec_ref(v___f_2831_);
lean_dec_ref(v_val_2830_);
lean_dec_ref(v_connectionContext_2828_);
v_a_2836_ = lean_ctor_get(v_x_2834_, 0);
v_isSharedCheck_2844_ = !lean_is_exclusive(v_x_2834_);
if (v_isSharedCheck_2844_ == 0)
{
v___x_2838_ = v_x_2834_;
v_isShared_2839_ = v_isSharedCheck_2844_;
goto v_resetjp_2837_;
}
else
{
lean_inc(v_a_2836_);
lean_dec(v_x_2834_);
v___x_2838_ = lean_box(0);
v_isShared_2839_ = v_isSharedCheck_2844_;
goto v_resetjp_2837_;
}
v_resetjp_2837_:
{
lean_object* v___x_2841_; 
if (v_isShared_2839_ == 0)
{
v___x_2841_ = v___x_2838_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v_a_2836_);
v___x_2841_ = v_reuseFailAlloc_2843_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
lean_object* v___x_2842_; 
v___x_2842_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2842_, 0, v___x_2841_);
return v___x_2842_;
}
}
}
else
{
lean_object* v_a_2845_; lean_object* v_token_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; uint8_t v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; 
v_a_2845_ = lean_ctor_get(v_x_2834_, 0);
lean_inc(v_a_2845_);
lean_dec_ref_known(v_x_2834_, 1);
v_token_2846_ = lean_ctor_get(v_connectionContext_2828_, 1);
lean_inc_ref(v_token_2846_);
lean_dec_ref(v_connectionContext_2828_);
v___x_2847_ = lean_box(v___x_2829_);
v___x_2848_ = l_Std_Channel_recvSelector___redArg(v___x_2847_, v_val_2830_);
v___x_2849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2849_, 0, v___x_2848_);
lean_ctor_set(v___x_2849_, 1, v___f_2831_);
v___x_2850_ = l_Std_CancellationToken_selector(v_token_2846_);
lean_inc_ref(v___f_2832_);
v___x_2851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2851_, 0, v___x_2850_);
lean_ctor_set(v___x_2851_, 1, v___f_2832_);
v___x_2852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2852_, 0, v_a_2845_);
lean_ctor_set(v___x_2852_, 1, v___f_2832_);
v___x_2853_ = lean_unsigned_to_nat(3u);
v___x_2854_ = lean_mk_empty_array_with_capacity(v___x_2853_);
v___x_2855_ = lean_array_push(v___x_2854_, v___x_2849_);
v___x_2856_ = lean_array_push(v___x_2855_, v___x_2851_);
v___x_2857_ = lean_array_push(v___x_2856_, v___x_2852_);
v___x_2858_ = lean_unsigned_to_nat(0u);
v___x_2859_ = 0;
v___x_2860_ = l_Std_Async_Selectable_one___redArg(v___x_2857_);
v___x_2861_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2858_, v___x_2859_, v___x_2860_, v___f_2833_);
return v___x_2861_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3___boxed(lean_object* v_connectionContext_2862_, lean_object* v___x_2863_, lean_object* v_val_2864_, lean_object* v___f_2865_, lean_object* v___f_2866_, lean_object* v___f_2867_, lean_object* v_x_2868_, lean_object* v___y_2869_){
_start:
{
uint8_t v___x_450__boxed_2870_; lean_object* v_res_2871_; 
v___x_450__boxed_2870_ = lean_unbox(v___x_2863_);
v_res_2871_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3(v_connectionContext_2862_, v___x_450__boxed_2870_, v_val_2864_, v___f_2865_, v___f_2866_, v___f_2867_, v_x_2868_);
return v_res_2871_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(lean_object* v_env_2876_, lean_object* v_live_2877_){
_start:
{
lean_object* v_continueAnswer_2879_; 
v_continueAnswer_2879_ = lean_ctor_get(v_live_2877_, 4);
if (lean_obj_tag(v_continueAnswer_2879_) == 1)
{
lean_object* v_config_2880_; lean_object* v_requestStream_2881_; lean_object* v_response_2882_; lean_object* v_responseBody_2883_; lean_object* v_handlerTask_2884_; lean_object* v_val_2885_; lean_object* v_connectionContext_2886_; lean_object* v_lingeringTimeout_2887_; lean_object* v___f_2888_; lean_object* v___f_2889_; lean_object* v___f_2890_; uint8_t v___x_2891_; lean_object* v___x_2892_; lean_object* v___f_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; 
lean_inc_ref(v_continueAnswer_2879_);
v_config_2880_ = lean_ctor_get(v_env_2876_, 1);
lean_inc_ref(v_config_2880_);
v_requestStream_2881_ = lean_ctor_get(v_live_2877_, 0);
lean_inc_ref(v_requestStream_2881_);
v_response_2882_ = lean_ctor_get(v_live_2877_, 1);
lean_inc_ref(v_response_2882_);
v_responseBody_2883_ = lean_ctor_get(v_live_2877_, 2);
lean_inc(v_responseBody_2883_);
v_handlerTask_2884_ = lean_ctor_get(v_live_2877_, 3);
lean_inc(v_handlerTask_2884_);
lean_dec_ref(v_live_2877_);
v_val_2885_ = lean_ctor_get(v_continueAnswer_2879_, 0);
lean_inc(v_val_2885_);
lean_dec_ref_known(v_continueAnswer_2879_, 1);
v_connectionContext_2886_ = lean_ctor_get(v_env_2876_, 6);
lean_inc_ref(v_connectionContext_2886_);
lean_dec_ref(v_env_2876_);
v_lingeringTimeout_2887_ = lean_ctor_get(v_config_2880_, 4);
lean_inc(v_lingeringTimeout_2887_);
lean_dec_ref(v_config_2880_);
v___f_2888_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__0));
v___f_2889_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__1));
v___f_2890_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2___boxed), 6, 4);
lean_closure_set(v___f_2890_, 0, v_requestStream_2881_);
lean_closure_set(v___f_2890_, 1, v_response_2882_);
lean_closure_set(v___f_2890_, 2, v_responseBody_2883_);
lean_closure_set(v___f_2890_, 3, v_handlerTask_2884_);
v___x_2891_ = 0;
v___x_2892_ = lean_box(v___x_2891_);
v___f_2893_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3___boxed), 8, 6);
lean_closure_set(v___f_2893_, 0, v_connectionContext_2886_);
lean_closure_set(v___f_2893_, 1, v___x_2892_);
lean_closure_set(v___f_2893_, 2, v_val_2885_);
lean_closure_set(v___f_2893_, 3, v___f_2888_);
lean_closure_set(v___f_2893_, 4, v___f_2889_);
lean_closure_set(v___f_2893_, 5, v___f_2890_);
v___x_2894_ = lean_unsigned_to_nat(0u);
v___x_2895_ = l_Std_Async_Selector_sleep(v_lingeringTimeout_2887_);
lean_dec(v_lingeringTimeout_2887_);
v___x_2896_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2894_, v___x_2891_, v___x_2895_, v___f_2893_);
return v___x_2896_;
}
else
{
lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; 
lean_dec_ref(v_env_2876_);
v___x_2897_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__2));
v___x_2898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2898_, 0, v___x_2897_);
lean_ctor_set(v___x_2898_, 1, v_live_2877_);
v___x_2899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2899_, 0, v___x_2898_);
v___x_2900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2900_, 0, v___x_2899_);
return v___x_2900_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___boxed(lean_object* v_env_2901_, lean_object* v_live_2902_, lean_object* v_a_2903_){
_start:
{
lean_object* v_res_2904_; 
v_res_2904_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(v_env_2901_, v_live_2902_);
return v_res_2904_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue(lean_object* v_00_u03c3_2905_, lean_object* v_00_u03b1_2906_, lean_object* v_00_u03b2_2907_, lean_object* v_env_2908_, lean_object* v_live_2909_){
_start:
{
lean_object* v___x_2911_; 
v___x_2911_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(v_env_2908_, v_live_2909_);
return v___x_2911_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___boxed(lean_object* v_00_u03c3_2912_, lean_object* v_00_u03b1_2913_, lean_object* v_00_u03b2_2914_, lean_object* v_env_2915_, lean_object* v_live_2916_, lean_object* v_a_2917_){
_start:
{
lean_object* v_res_2918_; 
v_res_2918_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue(v_00_u03c3_2912_, v_00_u03b1_2913_, v_00_u03b2_2914_, v_env_2915_, v_live_2916_);
return v_res_2918_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0(uint8_t v___x_2919_, uint8_t v___x_2920_, lean_object* v_live_2921_, lean_object* v_____r_2922_){
_start:
{
lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; 
v___x_2924_ = lean_alloc_ctor(9, 0, 2);
lean_ctor_set_uint8(v___x_2924_, 0, v___x_2919_);
lean_ctor_set_uint8(v___x_2924_, 1, v___x_2920_);
v___x_2925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2925_, 0, v___x_2924_);
lean_ctor_set(v___x_2925_, 1, v_live_2921_);
v___x_2926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2926_, 0, v___x_2925_);
v___x_2927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2926_);
return v___x_2927_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0___boxed(lean_object* v___x_2928_, lean_object* v___x_2929_, lean_object* v_live_2930_, lean_object* v_____r_2931_, lean_object* v___y_2932_){
_start:
{
uint8_t v___x_1590__boxed_2933_; uint8_t v___x_1591__boxed_2934_; lean_object* v_res_2935_; 
v___x_1590__boxed_2933_ = lean_unbox(v___x_2928_);
v___x_1591__boxed_2934_ = lean_unbox(v___x_2929_);
v_res_2935_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0(v___x_1590__boxed_2933_, v___x_1591__boxed_2934_, v_live_2930_, v_____r_2931_);
return v_res_2935_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1(lean_object* v___f_2936_, lean_object* v_x_2937_){
_start:
{
if (lean_ptr_tag(v_x_2937_) == 0)
{
lean_object* v_a_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2947_; 
lean_dec_ref(v___f_2936_);
v_a_2939_ = lean_ctor_get(v_x_2937_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v_x_2937_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2941_ = v_x_2937_;
v_isShared_2942_ = v_isSharedCheck_2947_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_a_2939_);
lean_dec(v_x_2937_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2947_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v___x_2944_; 
if (v_isShared_2942_ == 0)
{
v___x_2944_ = v___x_2941_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_a_2939_);
v___x_2944_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
lean_object* v___x_2945_; 
v___x_2945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2944_);
return v___x_2945_;
}
}
}
else
{
lean_object* v_a_2948_; lean_object* v___x_2949_; 
v_a_2948_ = lean_ctor_get(v_x_2937_, 0);
lean_inc(v_a_2948_);
lean_dec_ref_known(v_x_2937_, 1);
v___x_2949_ = lean_apply_2(v___f_2936_, v_a_2948_, lean_box(0));
return v___x_2949_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1___boxed(lean_object* v___f_2950_, lean_object* v_x_2951_, lean_object* v___y_2952_){
_start:
{
lean_object* v_res_2953_; 
v_res_2953_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1(v___f_2950_, v_x_2951_);
return v_res_2953_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2(lean_object* v_close_2954_, lean_object* v_body_2955_, uint8_t v___x_2956_, lean_object* v___f_2957_, lean_object* v___f_2958_, lean_object* v_x_2959_){
_start:
{
if (lean_ptr_tag(v_x_2959_) == 0)
{
lean_object* v_a_2961_; lean_object* v___x_2963_; uint8_t v_isShared_2964_; uint8_t v_isSharedCheck_2969_; 
lean_dec_ref(v___f_2958_);
lean_dec_ref(v___f_2957_);
lean_dec(v_body_2955_);
lean_dec_ref(v_close_2954_);
v_a_2961_ = lean_ctor_get(v_x_2959_, 0);
v_isSharedCheck_2969_ = !lean_is_exclusive(v_x_2959_);
if (v_isSharedCheck_2969_ == 0)
{
v___x_2963_ = v_x_2959_;
v_isShared_2964_ = v_isSharedCheck_2969_;
goto v_resetjp_2962_;
}
else
{
lean_inc(v_a_2961_);
lean_dec(v_x_2959_);
v___x_2963_ = lean_box(0);
v_isShared_2964_ = v_isSharedCheck_2969_;
goto v_resetjp_2962_;
}
v_resetjp_2962_:
{
lean_object* v___x_2966_; 
if (v_isShared_2964_ == 0)
{
v___x_2966_ = v___x_2963_;
goto v_reusejp_2965_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v_a_2961_);
v___x_2966_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2965_;
}
v_reusejp_2965_:
{
lean_object* v___x_2967_; 
v___x_2967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2967_, 0, v___x_2966_);
return v___x_2967_;
}
}
}
else
{
lean_object* v_a_2970_; uint8_t v___x_2971_; 
v_a_2970_ = lean_ctor_get(v_x_2959_, 0);
lean_inc(v_a_2970_);
lean_dec_ref_known(v_x_2959_, 1);
v___x_2971_ = lean_unbox(v_a_2970_);
lean_dec(v_a_2970_);
if (v___x_2971_ == 0)
{
lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; 
lean_dec_ref(v___f_2958_);
v___x_2972_ = lean_unsigned_to_nat(0u);
v___x_2973_ = lean_apply_2(v_close_2954_, v_body_2955_, lean_box(0));
v___x_2974_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2972_, v___x_2956_, v___x_2973_, v___f_2957_);
return v___x_2974_;
}
else
{
lean_object* v___x_2975_; lean_object* v___x_2976_; 
lean_dec_ref(v___f_2957_);
lean_dec(v_body_2955_);
lean_dec_ref(v_close_2954_);
v___x_2975_ = lean_box(0);
v___x_2976_ = lean_apply_2(v___f_2958_, v___x_2975_, lean_box(0));
return v___x_2976_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2___boxed(lean_object* v_close_2977_, lean_object* v_body_2978_, lean_object* v___x_2979_, lean_object* v___f_2980_, lean_object* v___f_2981_, lean_object* v_x_2982_, lean_object* v___y_2983_){
_start:
{
uint8_t v___x_1641__boxed_2984_; lean_object* v_res_2985_; 
v___x_1641__boxed_2984_ = lean_unbox(v___x_2979_);
v_res_2985_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2(v_close_2977_, v_body_2978_, v___x_1641__boxed_2984_, v___f_2980_, v___f_2981_, v_x_2982_);
return v_res_2985_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3(lean_object* v_inst_2986_, lean_object* v_env_2987_, lean_object* v_s_2988_, lean_object* v_live_2989_, lean_object* v_a_2990_, lean_object* v___f_2991_, uint8_t v___x_2992_, lean_object* v___f_2993_, lean_object* v_x_2994_){
_start:
{
if (lean_ptr_tag(v_x_2994_) == 0)
{
lean_object* v_a_2999_; lean_object* v___x_3001_; uint8_t v_isShared_3002_; uint8_t v_isSharedCheck_3007_; 
lean_dec_ref(v___f_2993_);
lean_dec_ref(v___f_2991_);
lean_dec(v_a_2990_);
lean_dec_ref(v_live_2989_);
lean_dec_ref(v_s_2988_);
lean_dec_ref(v_env_2987_);
lean_dec_ref(v_inst_2986_);
v_a_2999_ = lean_ctor_get(v_x_2994_, 0);
v_isSharedCheck_3007_ = !lean_is_exclusive(v_x_2994_);
if (v_isSharedCheck_3007_ == 0)
{
v___x_3001_ = v_x_2994_;
v_isShared_3002_ = v_isSharedCheck_3007_;
goto v_resetjp_3000_;
}
else
{
lean_inc(v_a_2999_);
lean_dec(v_x_2994_);
v___x_3001_ = lean_box(0);
v_isShared_3002_ = v_isSharedCheck_3007_;
goto v_resetjp_3000_;
}
v_resetjp_3000_:
{
lean_object* v___x_3004_; 
if (v_isShared_3002_ == 0)
{
v___x_3004_ = v___x_3001_;
goto v_reusejp_3003_;
}
else
{
lean_object* v_reuseFailAlloc_3006_; 
v_reuseFailAlloc_3006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3006_, 0, v_a_2999_);
v___x_3004_ = v_reuseFailAlloc_3006_;
goto v_reusejp_3003_;
}
v_reusejp_3003_:
{
lean_object* v___x_3005_; 
v___x_3005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3005_, 0, v___x_3004_);
return v___x_3005_;
}
}
}
else
{
lean_object* v_a_3008_; uint8_t v___x_3009_; 
v_a_3008_ = lean_ctor_get(v_x_2994_, 0);
lean_inc(v_a_3008_);
lean_dec_ref_known(v_x_2994_, 1);
v___x_3009_ = lean_unbox(v_a_3008_);
lean_dec(v_a_3008_);
if (v___x_3009_ == 0)
{
lean_object* v___x_3010_; 
lean_dec_ref(v___f_2993_);
lean_dec_ref(v___f_2991_);
v___x_3010_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(v_inst_2986_, v_env_2987_, v_s_2988_, v_live_2989_, v_a_2990_);
return v___x_3010_;
}
else
{
lean_dec_ref(v_live_2989_);
lean_dec_ref(v_s_2988_);
lean_dec_ref(v_env_2987_);
if (lean_obj_tag(v_a_2990_) == 1)
{
lean_object* v_result_3011_; 
v_result_3011_ = lean_ctor_get(v_a_2990_, 0);
lean_inc_ref(v_result_3011_);
lean_dec_ref_known(v_a_2990_, 1);
if (lean_ptr_tag(v_result_3011_) == 1)
{
lean_object* v_a_3012_; lean_object* v_close_3013_; lean_object* v_isClosed_3014_; lean_object* v_body_3015_; lean_object* v___x_3016_; lean_object* v___f_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; 
v_a_3012_ = lean_ctor_get(v_result_3011_, 0);
lean_inc(v_a_3012_);
lean_dec_ref_known(v_result_3011_, 1);
v_close_3013_ = lean_ctor_get(v_inst_2986_, 1);
lean_inc_ref(v_close_3013_);
v_isClosed_3014_ = lean_ctor_get(v_inst_2986_, 2);
lean_inc_ref(v_isClosed_3014_);
lean_dec_ref(v_inst_2986_);
v_body_3015_ = lean_ctor_get(v_a_3012_, 1);
lean_inc_n(v_body_3015_, 2);
lean_dec(v_a_3012_);
v___x_3016_ = lean_box(v___x_2992_);
v___f_3017_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_3017_, 0, v_close_3013_);
lean_closure_set(v___f_3017_, 1, v_body_3015_);
lean_closure_set(v___f_3017_, 2, v___x_3016_);
lean_closure_set(v___f_3017_, 3, v___f_2993_);
lean_closure_set(v___f_3017_, 4, v___f_2991_);
v___x_3018_ = lean_unsigned_to_nat(0u);
v___x_3019_ = lean_apply_2(v_isClosed_3014_, v_body_3015_, lean_box(0));
v___x_3020_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3018_, v___x_2992_, v___x_3019_, v___f_3017_);
return v___x_3020_;
}
else
{
lean_dec_ref(v_result_3011_);
lean_dec_ref(v___f_2993_);
lean_dec_ref(v_inst_2986_);
goto v___jp_2996_;
}
}
else
{
lean_dec_ref(v___f_2993_);
lean_dec(v_a_2990_);
lean_dec_ref(v_inst_2986_);
goto v___jp_2996_;
}
}
}
v___jp_2996_:
{
lean_object* v___x_2997_; lean_object* v___x_2998_; 
v___x_2997_ = lean_box(0);
v___x_2998_ = lean_apply_2(v___f_2991_, v___x_2997_, lean_box(0));
return v___x_2998_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3___boxed(lean_object* v_inst_3021_, lean_object* v_env_3022_, lean_object* v_s_3023_, lean_object* v_live_3024_, lean_object* v_a_3025_, lean_object* v___f_3026_, lean_object* v___x_3027_, lean_object* v___f_3028_, lean_object* v_x_3029_, lean_object* v___y_3030_){
_start:
{
uint8_t v___x_1691__boxed_3031_; lean_object* v_res_3032_; 
v___x_1691__boxed_3031_ = lean_unbox(v___x_3027_);
v_res_3032_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3(v_inst_3021_, v_env_3022_, v_s_3023_, v_live_3024_, v_a_3025_, v___f_3026_, v___x_1691__boxed_3031_, v___f_3028_, v_x_3029_);
return v_res_3032_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4(lean_object* v_env_3033_, lean_object* v_inst_3034_, lean_object* v_s_3035_, lean_object* v_live_3036_, lean_object* v___f_3037_, uint8_t v___x_3038_, lean_object* v___f_3039_, lean_object* v_x_3040_){
_start:
{
if (lean_ptr_tag(v_x_3040_) == 0)
{
lean_object* v_a_3042_; lean_object* v___x_3044_; uint8_t v_isShared_3045_; uint8_t v_isSharedCheck_3050_; 
lean_dec_ref(v___f_3039_);
lean_dec_ref(v___f_3037_);
lean_dec_ref(v_live_3036_);
lean_dec_ref(v_s_3035_);
lean_dec_ref(v_inst_3034_);
lean_dec_ref(v_env_3033_);
v_a_3042_ = lean_ctor_get(v_x_3040_, 0);
v_isSharedCheck_3050_ = !lean_is_exclusive(v_x_3040_);
if (v_isSharedCheck_3050_ == 0)
{
v___x_3044_ = v_x_3040_;
v_isShared_3045_ = v_isSharedCheck_3050_;
goto v_resetjp_3043_;
}
else
{
lean_inc(v_a_3042_);
lean_dec(v_x_3040_);
v___x_3044_ = lean_box(0);
v_isShared_3045_ = v_isSharedCheck_3050_;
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
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v_a_3042_);
v___x_3047_ = v_reuseFailAlloc_3049_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
lean_object* v___x_3048_; 
v___x_3048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3048_, 0, v___x_3047_);
return v___x_3048_;
}
}
}
else
{
lean_object* v_a_3051_; lean_object* v___x_3053_; uint8_t v_isShared_3054_; uint8_t v_isSharedCheck_3066_; 
v_a_3051_ = lean_ctor_get(v_x_3040_, 0);
v_isSharedCheck_3066_ = !lean_is_exclusive(v_x_3040_);
if (v_isSharedCheck_3066_ == 0)
{
v___x_3053_ = v_x_3040_;
v_isShared_3054_ = v_isSharedCheck_3066_;
goto v_resetjp_3052_;
}
else
{
lean_inc(v_a_3051_);
lean_dec(v_x_3040_);
v___x_3053_ = lean_box(0);
v_isShared_3054_ = v_isSharedCheck_3066_;
goto v_resetjp_3052_;
}
v_resetjp_3052_:
{
lean_object* v_wd_3055_; lean_object* v___x_3056_; lean_object* v___f_3057_; lean_object* v___x_3058_; uint8_t v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3062_; 
v_wd_3055_ = lean_ctor_get(v_env_3033_, 7);
lean_inc_ref(v_wd_3055_);
v___x_3056_ = lean_box(v___x_3038_);
v___f_3057_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3___boxed), 10, 8);
lean_closure_set(v___f_3057_, 0, v_inst_3034_);
lean_closure_set(v___f_3057_, 1, v_env_3033_);
lean_closure_set(v___f_3057_, 2, v_s_3035_);
lean_closure_set(v___f_3057_, 3, v_live_3036_);
lean_closure_set(v___f_3057_, 4, v_a_3051_);
lean_closure_set(v___f_3057_, 5, v___f_3037_);
lean_closure_set(v___f_3057_, 6, v___x_3056_);
lean_closure_set(v___f_3057_, 7, v___f_3039_);
v___x_3058_ = lean_unsigned_to_nat(0u);
v___x_3059_ = l_Std_Async_Watchdog_disarm(v_wd_3055_);
v___x_3060_ = lean_box(v___x_3059_);
if (v_isShared_3054_ == 0)
{
lean_ctor_set(v___x_3053_, 0, v___x_3060_);
v___x_3062_ = v___x_3053_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v___x_3060_);
v___x_3062_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
lean_object* v___x_3063_; lean_object* v___x_3064_; 
v___x_3063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3063_, 0, v___x_3062_);
v___x_3064_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3058_, v___x_3038_, v___x_3063_, v___f_3057_);
return v___x_3064_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4___boxed(lean_object* v_env_3067_, lean_object* v_inst_3068_, lean_object* v_s_3069_, lean_object* v_live_3070_, lean_object* v___f_3071_, lean_object* v___x_3072_, lean_object* v___f_3073_, lean_object* v_x_3074_, lean_object* v___y_3075_){
_start:
{
uint8_t v___x_1755__boxed_3076_; lean_object* v_res_3077_; 
v___x_1755__boxed_3076_ = lean_unbox(v___x_3072_);
v_res_3077_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4(v_env_3067_, v_inst_3068_, v_s_3069_, v_live_3070_, v___f_3071_, v___x_1755__boxed_3076_, v___f_3073_, v_x_3074_);
return v_res_3077_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5(lean_object* v_inst_3078_, lean_object* v_inst_3079_, lean_object* v_inst_3080_, lean_object* v_env_3081_, lean_object* v_live_3082_, lean_object* v_sources_3083_, uint8_t v___x_3084_, lean_object* v___f_3085_, uint8_t v_watchWrites_3086_){
_start:
{
lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; 
v___x_3088_ = lean_unsigned_to_nat(0u);
v___x_3089_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(v_inst_3078_, v_inst_3079_, v_inst_3080_, v_env_3081_, v_live_3082_, v_sources_3083_, v_watchWrites_3086_);
v___x_3090_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3088_, v___x_3084_, v___x_3089_, v___f_3085_);
return v___x_3090_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5___boxed(lean_object* v_inst_3091_, lean_object* v_inst_3092_, lean_object* v_inst_3093_, lean_object* v_env_3094_, lean_object* v_live_3095_, lean_object* v_sources_3096_, lean_object* v___x_3097_, lean_object* v___f_3098_, lean_object* v_watchWrites_3099_, lean_object* v___y_3100_){
_start:
{
uint8_t v___x_1822__boxed_3101_; uint8_t v_watchWrites_boxed_3102_; lean_object* v_res_3103_; 
v___x_1822__boxed_3101_ = lean_unbox(v___x_3097_);
v_watchWrites_boxed_3102_ = lean_unbox(v_watchWrites_3099_);
v_res_3103_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5(v_inst_3091_, v_inst_3092_, v_inst_3093_, v_env_3094_, v_live_3095_, v_sources_3096_, v___x_1822__boxed_3101_, v___f_3098_, v_watchWrites_boxed_3102_);
lean_dec_ref(v_sources_3096_);
return v_res_3103_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6(lean_object* v___f_3104_, lean_object* v_x_3105_){
_start:
{
if (lean_ptr_tag(v_x_3105_) == 0)
{
lean_object* v_a_3107_; lean_object* v___x_3109_; uint8_t v_isShared_3110_; uint8_t v_isSharedCheck_3115_; 
lean_dec_ref(v___f_3104_);
v_a_3107_ = lean_ctor_get(v_x_3105_, 0);
v_isSharedCheck_3115_ = !lean_is_exclusive(v_x_3105_);
if (v_isSharedCheck_3115_ == 0)
{
v___x_3109_ = v_x_3105_;
v_isShared_3110_ = v_isSharedCheck_3115_;
goto v_resetjp_3108_;
}
else
{
lean_inc(v_a_3107_);
lean_dec(v_x_3105_);
v___x_3109_ = lean_box(0);
v_isShared_3110_ = v_isSharedCheck_3115_;
goto v_resetjp_3108_;
}
v_resetjp_3108_:
{
lean_object* v___x_3112_; 
if (v_isShared_3110_ == 0)
{
v___x_3112_ = v___x_3109_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3114_; 
v_reuseFailAlloc_3114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3114_, 0, v_a_3107_);
v___x_3112_ = v_reuseFailAlloc_3114_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
lean_object* v___x_3113_; 
v___x_3113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3113_, 0, v___x_3112_);
return v___x_3113_;
}
}
}
else
{
lean_object* v_a_3116_; lean_object* v___x_3117_; 
v_a_3116_ = lean_ctor_get(v_x_3105_, 0);
lean_inc(v_a_3116_);
lean_dec_ref_known(v_x_3105_, 1);
v___x_3117_ = lean_apply_2(v___f_3104_, v_a_3116_, lean_box(0));
return v___x_3117_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed(lean_object* v___f_3118_, lean_object* v_x_3119_, lean_object* v___y_3120_){
_start:
{
lean_object* v_res_3121_; 
v_res_3121_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6(v___f_3118_, v_x_3119_);
return v_res_3121_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8(lean_object* v_env_3122_, lean_object* v_s_3123_, lean_object* v_inst_3124_, lean_object* v_inst_3125_, lean_object* v_inst_3126_, lean_object* v_live_3127_, uint8_t v___x_3128_, lean_object* v___f_3129_, lean_object* v_____x_3130_){
_start:
{
lean_object* v_fst_3132_; lean_object* v_snd_3133_; lean_object* v_config_3134_; lean_object* v_outbox_3135_; lean_object* v_wd_3136_; uint8_t v___x_3137_; uint8_t v___x_3138_; lean_object* v_sources_3139_; lean_object* v_timer_3140_; lean_object* v___x_3141_; lean_object* v___f_3142_; 
v_fst_3132_ = lean_ctor_get(v_____x_3130_, 0);
v_snd_3133_ = lean_ctor_get(v_____x_3130_, 1);
v_config_3134_ = lean_ctor_get(v_env_3122_, 1);
v_outbox_3135_ = lean_ctor_get(v_env_3122_, 4);
lean_inc_ref(v_outbox_3135_);
v_wd_3136_ = lean_ctor_get(v_env_3122_, 7);
lean_inc_ref(v_wd_3136_);
v___x_3137_ = lean_unbox(v_fst_3132_);
v___x_3138_ = lean_unbox(v_snd_3133_);
lean_inc_ref(v_config_3134_);
v_sources_3139_ = l_Std_Http_Server_Driver_sources(v_config_3134_, v_s_3123_, v___x_3137_, v___x_3138_);
v_timer_3140_ = lean_ctor_get(v_sources_3139_, 1);
lean_inc(v_timer_3140_);
v___x_3141_ = lean_box(v___x_3128_);
v___f_3142_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5___boxed), 10, 8);
lean_closure_set(v___f_3142_, 0, v_inst_3124_);
lean_closure_set(v___f_3142_, 1, v_inst_3125_);
lean_closure_set(v___f_3142_, 2, v_inst_3126_);
lean_closure_set(v___f_3142_, 3, v_env_3122_);
lean_closure_set(v___f_3142_, 4, v_live_3127_);
lean_closure_set(v___f_3142_, 5, v_sources_3139_);
lean_closure_set(v___f_3142_, 6, v___x_3141_);
lean_closure_set(v___f_3142_, 7, v___f_3129_);
if (!lean_is_scalar(v_timer_3140_))
{
lean_object* v_val_3149_; lean_object* v___x_3151_; uint8_t v_isShared_3152_; uint8_t v_isSharedCheck_3162_; 
v_val_3149_ = lean_ctor_get(v_timer_3140_, 0);
v_isSharedCheck_3162_ = !lean_is_exclusive(v_timer_3140_);
if (v_isSharedCheck_3162_ == 0)
{
v___x_3151_ = v_timer_3140_;
v_isShared_3152_ = v_isSharedCheck_3162_;
goto v_resetjp_3150_;
}
else
{
lean_inc(v_val_3149_);
lean_dec(v_timer_3140_);
v___x_3151_ = lean_box(0);
v_isShared_3152_ = v_isSharedCheck_3162_;
goto v_resetjp_3150_;
}
v_resetjp_3150_:
{
lean_object* v___f_3153_; lean_object* v___x_3154_; uint8_t v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3158_; 
v___f_3153_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3153_, 0, v___f_3142_);
v___x_3154_ = lean_unsigned_to_nat(0u);
v___x_3155_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(v_wd_3136_, v_outbox_3135_, v_val_3149_);
lean_dec_ref(v_outbox_3135_);
v___x_3156_ = lean_box(v___x_3155_);
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 0, v___x_3156_);
v___x_3158_ = v___x_3151_;
goto v_reusejp_3157_;
}
else
{
lean_object* v_reuseFailAlloc_3161_; 
v_reuseFailAlloc_3161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3161_, 0, v___x_3156_);
v___x_3158_ = v_reuseFailAlloc_3161_;
goto v_reusejp_3157_;
}
v_reusejp_3157_:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; 
v___x_3159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3159_, 0, v___x_3158_);
v___x_3160_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3154_, v___x_3128_, v___x_3159_, v___f_3153_);
return v___x_3160_;
}
}
}
else
{
lean_object* v___f_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; 
lean_dec_ref(v_wd_3136_);
lean_dec_ref(v_outbox_3135_);
v___f_3143_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3143_, 0, v___f_3142_);
v___x_3144_ = lean_unsigned_to_nat(0u);
v___x_3145_ = lean_box(v___x_3128_);
v___x_3146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3146_, 0, v___x_3145_);
v___x_3147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3147_, 0, v___x_3146_);
v___x_3148_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3144_, v___x_3128_, v___x_3147_, v___f_3143_);
return v___x_3148_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8___boxed(lean_object* v_env_3163_, lean_object* v_s_3164_, lean_object* v_inst_3165_, lean_object* v_inst_3166_, lean_object* v_inst_3167_, lean_object* v_live_3168_, lean_object* v___x_3169_, lean_object* v___f_3170_, lean_object* v_____x_3171_, lean_object* v___y_3172_){
_start:
{
uint8_t v___x_1877__boxed_3173_; lean_object* v_res_3174_; 
v___x_1877__boxed_3173_ = lean_unbox(v___x_3169_);
v_res_3174_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8(v_env_3163_, v_s_3164_, v_inst_3165_, v_inst_3166_, v_inst_3167_, v_live_3168_, v___x_1877__boxed_3173_, v___f_3170_, v_____x_3171_);
lean_dec_ref(v_____x_3171_);
return v_res_3174_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7(lean_object* v___f_3175_, lean_object* v_x_3176_){
_start:
{
if (lean_ptr_tag(v_x_3176_) == 0)
{
lean_object* v_a_3178_; lean_object* v___x_3180_; uint8_t v_isShared_3181_; uint8_t v_isSharedCheck_3186_; 
lean_dec_ref(v___f_3175_);
v_a_3178_ = lean_ctor_get(v_x_3176_, 0);
v_isSharedCheck_3186_ = !lean_is_exclusive(v_x_3176_);
if (v_isSharedCheck_3186_ == 0)
{
v___x_3180_ = v_x_3176_;
v_isShared_3181_ = v_isSharedCheck_3186_;
goto v_resetjp_3179_;
}
else
{
lean_inc(v_a_3178_);
lean_dec(v_x_3176_);
v___x_3180_ = lean_box(0);
v_isShared_3181_ = v_isSharedCheck_3186_;
goto v_resetjp_3179_;
}
v_resetjp_3179_:
{
lean_object* v___x_3183_; 
if (v_isShared_3181_ == 0)
{
v___x_3183_ = v___x_3180_;
goto v_reusejp_3182_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v_a_3178_);
v___x_3183_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3182_;
}
v_reusejp_3182_:
{
lean_object* v___x_3184_; 
v___x_3184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3184_, 0, v___x_3183_);
return v___x_3184_;
}
}
}
else
{
lean_object* v_a_3187_; lean_object* v___x_3188_; 
v_a_3187_ = lean_ctor_get(v_x_3176_, 0);
lean_inc(v_a_3187_);
lean_dec_ref_known(v_x_3176_, 1);
v___x_3188_ = lean_apply_2(v___f_3175_, v_a_3187_, lean_box(0));
return v___x_3188_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed(lean_object* v___f_3189_, lean_object* v_x_3190_, lean_object* v___y_3191_){
_start:
{
lean_object* v_res_3192_; 
v_res_3192_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7(v___f_3189_, v_x_3190_);
return v_res_3192_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10(uint8_t v___x_3193_, uint8_t v___x_3194_, lean_object* v_____do__lift_3195_, lean_object* v___y_3196_){
_start:
{
uint8_t v___y_3199_; lean_object* v_ended_3203_; 
v_ended_3203_ = lean_ctor_get(v_____do__lift_3195_, 4);
if (!lean_is_scalar(v_ended_3203_))
{
v___y_3199_ = v___x_3194_;
goto v___jp_3198_;
}
else
{
v___y_3199_ = v___x_3193_;
goto v___jp_3198_;
}
v___jp_3198_:
{
lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; 
v___x_3200_ = lean_box(v___y_3199_);
v___x_3201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3201_, 0, v___x_3200_);
v___x_3202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3202_, 0, v___x_3201_);
return v___x_3202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10___boxed(lean_object* v___x_3204_, lean_object* v___x_3205_, lean_object* v_____do__lift_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_){
_start:
{
uint8_t v___x_1978__boxed_3209_; uint8_t v___x_1979__boxed_3210_; lean_object* v_res_3211_; 
v___x_1978__boxed_3209_ = lean_unbox(v___x_3204_);
v___x_1979__boxed_3210_ = lean_unbox(v___x_3205_);
v_res_3211_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10(v___x_1978__boxed_3209_, v___x_1979__boxed_3210_, v_____do__lift_3206_, v___y_3207_);
lean_dec(v___y_3207_);
lean_dec_ref(v_____do__lift_3206_);
return v_res_3211_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9(uint8_t v___y_3212_, uint8_t v___x_3213_, lean_object* v___f_3214_, uint8_t v_____do__lift_3215_){
_start:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; 
v___x_3217_ = lean_box(v___y_3212_);
v___x_3218_ = lean_box(v_____do__lift_3215_);
v___x_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3219_, 0, v___x_3217_);
lean_ctor_set(v___x_3219_, 1, v___x_3218_);
v___x_3220_ = lean_unsigned_to_nat(0u);
v___x_3221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3221_, 0, v___x_3219_);
v___x_3222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3222_, 0, v___x_3221_);
v___x_3223_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3220_, v___x_3213_, v___x_3222_, v___f_3214_);
return v___x_3223_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9___boxed(lean_object* v___y_3224_, lean_object* v___x_3225_, lean_object* v___f_3226_, lean_object* v_____do__lift_3227_, lean_object* v___y_3228_){
_start:
{
uint8_t v___y_2004__boxed_3229_; uint8_t v___x_2005__boxed_3230_; uint8_t v_____do__lift_2007__boxed_3231_; lean_object* v_res_3232_; 
v___y_2004__boxed_3229_ = lean_unbox(v___y_3224_);
v___x_2005__boxed_3230_ = lean_unbox(v___x_3225_);
v_____do__lift_2007__boxed_3231_ = lean_unbox(v_____do__lift_3227_);
v_res_3232_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9(v___y_2004__boxed_3229_, v___x_2005__boxed_3230_, v___f_3226_, v_____do__lift_2007__boxed_3231_);
return v_res_3232_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13(uint8_t v___x_3233_, lean_object* v___f_3234_, lean_object* v_requestStream_3235_, uint8_t v___x_3236_, lean_object* v_x_3237_){
_start:
{
uint8_t v___y_3240_; 
if (lean_ptr_tag(v_x_3237_) == 0)
{
lean_object* v_a_3254_; lean_object* v___x_3256_; uint8_t v_isShared_3257_; uint8_t v_isSharedCheck_3262_; 
lean_dec_ref(v_requestStream_3235_);
lean_dec_ref(v___f_3234_);
v_a_3254_ = lean_ctor_get(v_x_3237_, 0);
v_isSharedCheck_3262_ = !lean_is_exclusive(v_x_3237_);
if (v_isSharedCheck_3262_ == 0)
{
v___x_3256_ = v_x_3237_;
v_isShared_3257_ = v_isSharedCheck_3262_;
goto v_resetjp_3255_;
}
else
{
lean_inc(v_a_3254_);
lean_dec(v_x_3237_);
v___x_3256_ = lean_box(0);
v_isShared_3257_ = v_isSharedCheck_3262_;
goto v_resetjp_3255_;
}
v_resetjp_3255_:
{
lean_object* v___x_3259_; 
if (v_isShared_3257_ == 0)
{
v___x_3259_ = v___x_3256_;
goto v_reusejp_3258_;
}
else
{
lean_object* v_reuseFailAlloc_3261_; 
v_reuseFailAlloc_3261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3261_, 0, v_a_3254_);
v___x_3259_ = v_reuseFailAlloc_3261_;
goto v_reusejp_3258_;
}
v_reusejp_3258_:
{
lean_object* v___x_3260_; 
v___x_3260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3260_, 0, v___x_3259_);
return v___x_3260_;
}
}
}
else
{
lean_object* v_a_3263_; uint8_t v___x_3264_; 
v_a_3263_ = lean_ctor_get(v_x_3237_, 0);
lean_inc(v_a_3263_);
lean_dec_ref_known(v_x_3237_, 1);
v___x_3264_ = lean_unbox(v_a_3263_);
lean_dec(v_a_3263_);
if (v___x_3264_ == 0)
{
v___y_3240_ = v___x_3236_;
goto v___jp_3239_;
}
else
{
v___y_3240_ = v___x_3233_;
goto v___jp_3239_;
}
}
v___jp_3239_:
{
lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___f_3243_; 
v___x_3241_ = lean_box(v___y_3240_);
v___x_3242_ = lean_box(v___x_3233_);
v___f_3243_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9___boxed), 5, 3);
lean_closure_set(v___f_3243_, 0, v___x_3241_);
lean_closure_set(v___f_3243_, 1, v___x_3242_);
lean_closure_set(v___f_3243_, 2, v___f_3234_);
if (v___y_3240_ == 0)
{
lean_object* v___f_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; 
lean_dec_ref(v_requestStream_3235_);
v___f_3244_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3244_, 0, v___f_3243_);
v___x_3245_ = lean_unsigned_to_nat(0u);
v___x_3246_ = lean_box(v___y_3240_);
v___x_3247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3247_, 0, v___x_3246_);
v___x_3248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3248_, 0, v___x_3247_);
v___x_3249_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3245_, v___y_3240_, v___x_3248_, v___f_3244_);
return v___x_3249_;
}
else
{
lean_object* v___f_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; 
v___f_3250_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3250_, 0, v___f_3243_);
v___x_3251_ = lean_unsigned_to_nat(0u);
v___x_3252_ = l_Std_Http_Body_Stream_hasInterest(v_requestStream_3235_);
v___x_3253_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3251_, v___x_3233_, v___x_3252_, v___f_3250_);
return v___x_3253_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13___boxed(lean_object* v___x_3265_, lean_object* v___f_3266_, lean_object* v_requestStream_3267_, lean_object* v___x_3268_, lean_object* v_x_3269_, lean_object* v___y_3270_){
_start:
{
uint8_t v___x_2033__boxed_3271_; uint8_t v___x_2035__boxed_3272_; lean_object* v_res_3273_; 
v___x_2033__boxed_3271_ = lean_unbox(v___x_3265_);
v___x_2035__boxed_3272_ = lean_unbox(v___x_3268_);
v_res_3273_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13(v___x_2033__boxed_3271_, v___f_3266_, v_requestStream_3267_, v___x_2035__boxed_3272_, v_x_3269_);
return v_res_3273_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3(void){
_start:
{
lean_object* v___x_3281_; lean_object* v___f_3282_; lean_object* v___f_3283_; 
v___x_3281_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4);
v___f_3282_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__2));
v___f_3283_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3283_, 0, v___f_3282_);
lean_closure_set(v___f_3283_, 1, v___x_3281_);
return v___f_3283_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4(void){
_start:
{
lean_object* v___f_3284_; lean_object* v___x_3285_; 
v___f_3284_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3);
v___x_3285_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_3285_, 0, lean_box(0));
lean_closure_set(v___x_3285_, 1, lean_box(0));
lean_closure_set(v___x_3285_, 2, lean_box(0));
lean_closure_set(v___x_3285_, 3, v___f_3284_);
return v___x_3285_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(lean_object* v_inst_3286_, lean_object* v_inst_3287_, lean_object* v_inst_3288_, lean_object* v_env_3289_, lean_object* v_s_3290_, lean_object* v_live_3291_){
_start:
{
uint8_t v___x_3293_; 
v___x_3293_ = l_Std_Http_Server_Driver_State_asksContinue(v_s_3290_);
if (v___x_3293_ == 0)
{
uint8_t v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___f_3297_; lean_object* v___f_3298_; lean_object* v___x_3299_; lean_object* v___f_3300_; lean_object* v___x_3301_; lean_object* v___f_3302_; uint8_t v___x_3303_; 
v___x_3294_ = 1;
v___x_3295_ = lean_box(v___x_3294_);
v___x_3296_ = lean_box(v___x_3293_);
lean_inc_ref_n(v_live_3291_, 3);
v___f_3297_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3297_, 0, v___x_3295_);
lean_closure_set(v___f_3297_, 1, v___x_3296_);
lean_closure_set(v___f_3297_, 2, v_live_3291_);
lean_inc_ref(v___f_3297_);
v___f_3298_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3298_, 0, v___f_3297_);
v___x_3299_ = lean_box(v___x_3293_);
lean_inc_ref_n(v_s_3290_, 2);
lean_inc_ref(v_inst_3288_);
lean_inc_ref(v_env_3289_);
v___f_3300_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4___boxed), 9, 7);
lean_closure_set(v___f_3300_, 0, v_env_3289_);
lean_closure_set(v___f_3300_, 1, v_inst_3288_);
lean_closure_set(v___f_3300_, 2, v_s_3290_);
lean_closure_set(v___f_3300_, 3, v_live_3291_);
lean_closure_set(v___f_3300_, 4, v___f_3297_);
lean_closure_set(v___f_3300_, 5, v___x_3299_);
lean_closure_set(v___f_3300_, 6, v___f_3298_);
v___x_3301_ = lean_box(v___x_3293_);
v___f_3302_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_3302_, 0, v_env_3289_);
lean_closure_set(v___f_3302_, 1, v_s_3290_);
lean_closure_set(v___f_3302_, 2, v_inst_3286_);
lean_closure_set(v___f_3302_, 3, v_inst_3287_);
lean_closure_set(v___f_3302_, 4, v_inst_3288_);
lean_closure_set(v___f_3302_, 5, v_live_3291_);
lean_closure_set(v___f_3302_, 6, v___x_3301_);
lean_closure_set(v___f_3302_, 7, v___f_3300_);
v___x_3303_ = l_Std_Http_Server_Driver_State_readsBodyState(v_s_3290_);
lean_dec_ref(v_s_3290_);
if (v___x_3303_ == 0)
{
lean_object* v___f_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; 
lean_dec_ref(v_live_3291_);
v___f_3304_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_3304_, 0, v___f_3302_);
v___x_3305_ = lean_box(v___x_3303_);
v___x_3306_ = lean_box(v___x_3303_);
v___x_3307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3307_, 0, v___x_3305_);
lean_ctor_set(v___x_3307_, 1, v___x_3306_);
v___x_3308_ = lean_unsigned_to_nat(0u);
v___x_3309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3309_, 0, v___x_3307_);
v___x_3310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3310_, 0, v___x_3309_);
v___x_3311_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3308_, v___x_3303_, v___x_3310_, v___f_3304_);
return v___x_3311_;
}
else
{
lean_object* v_requestStream_3312_; lean_object* v___f_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___f_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___f_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___f_3322_; lean_object* v___f_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_1352__overap_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; 
v_requestStream_3312_ = lean_ctor_get(v_live_3291_, 0);
lean_inc_ref_n(v_requestStream_3312_, 2);
lean_dec_ref(v_live_3291_);
v___f_3313_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_3313_, 0, v___f_3302_);
v___x_3314_ = lean_box(v___x_3293_);
v___x_3315_ = lean_box(v___x_3303_);
v___f_3316_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10___boxed), 5, 2);
lean_closure_set(v___f_3316_, 0, v___x_3314_);
lean_closure_set(v___f_3316_, 1, v___x_3315_);
v___x_3317_ = lean_box(v___x_3293_);
v___x_3318_ = lean_box(v___x_3303_);
v___f_3319_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13___boxed), 6, 4);
lean_closure_set(v___f_3319_, 0, v___x_3317_);
lean_closure_set(v___f_3319_, 1, v___f_3313_);
lean_closure_set(v___f_3319_, 2, v_requestStream_3312_);
lean_closure_set(v___f_3319_, 3, v___x_3318_);
v___x_3320_ = lean_unsigned_to_nat(0u);
v___x_3321_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3);
v___f_3322_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8);
v___f_3323_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__9));
v___x_3324_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4);
v___x_3325_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_3325_, 0, lean_box(0));
lean_closure_set(v___x_3325_, 1, lean_box(0));
lean_closure_set(v___x_3325_, 2, v___x_3321_);
lean_closure_set(v___x_3325_, 3, lean_box(0));
lean_closure_set(v___x_3325_, 4, lean_box(0));
lean_closure_set(v___x_3325_, 5, v___x_3324_);
lean_closure_set(v___x_3325_, 6, v___f_3316_);
v___x_1352__overap_3326_ = l_Std_Mutex_atomically___redArg(v___x_3321_, v___f_3322_, v___f_3323_, v_requestStream_3312_, v___x_3325_);
v___x_3327_ = lean_apply_1(v___x_1352__overap_3326_, lean_box(0));
v___x_3328_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3320_, v___x_3293_, v___x_3327_, v___f_3319_);
return v___x_3328_;
}
}
else
{
lean_object* v___x_3329_; 
lean_dec_ref(v_s_3290_);
lean_dec_ref(v_inst_3288_);
lean_dec_ref(v_inst_3287_);
lean_dec_ref(v_inst_3286_);
v___x_3329_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(v_env_3289_, v_live_3291_);
return v___x_3329_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___boxed(lean_object* v_inst_3330_, lean_object* v_inst_3331_, lean_object* v_inst_3332_, lean_object* v_env_3333_, lean_object* v_s_3334_, lean_object* v_live_3335_, lean_object* v_a_3336_){
_start:
{
lean_object* v_res_3337_; 
v_res_3337_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(v_inst_3330_, v_inst_3331_, v_inst_3332_, v_env_3333_, v_s_3334_, v_live_3335_);
return v_res_3337_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait(lean_object* v_00_u03b1_3338_, lean_object* v_00_u03c3_3339_, lean_object* v_inst_3340_, lean_object* v_inst_3341_, lean_object* v_inst_3342_, lean_object* v_env_3343_, lean_object* v_s_3344_, lean_object* v_live_3345_){
_start:
{
lean_object* v___x_3347_; 
v___x_3347_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(v_inst_3340_, v_inst_3341_, v_inst_3342_, v_env_3343_, v_s_3344_, v_live_3345_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___boxed(lean_object* v_00_u03b1_3348_, lean_object* v_00_u03c3_3349_, lean_object* v_inst_3350_, lean_object* v_inst_3351_, lean_object* v_inst_3352_, lean_object* v_env_3353_, lean_object* v_s_3354_, lean_object* v_live_3355_, lean_object* v_a_3356_){
_start:
{
lean_object* v_res_3357_; 
v_res_3357_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait(v_00_u03b1_3348_, v_00_u03c3_3349_, v_inst_3350_, v_inst_3351_, v_inst_3352_, v_env_3353_, v_s_3354_, v_live_3355_);
return v_res_3357_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0(lean_object* v_x_3358_){
_start:
{
if (lean_ptr_tag(v_x_3358_) == 0)
{
lean_object* v_a_3360_; lean_object* v___x_3362_; uint8_t v_isShared_3363_; uint8_t v_isSharedCheck_3368_; 
v_a_3360_ = lean_ctor_get(v_x_3358_, 0);
v_isSharedCheck_3368_ = !lean_is_exclusive(v_x_3358_);
if (v_isSharedCheck_3368_ == 0)
{
v___x_3362_ = v_x_3358_;
v_isShared_3363_ = v_isSharedCheck_3368_;
goto v_resetjp_3361_;
}
else
{
lean_inc(v_a_3360_);
lean_dec(v_x_3358_);
v___x_3362_ = lean_box(0);
v_isShared_3363_ = v_isSharedCheck_3368_;
goto v_resetjp_3361_;
}
v_resetjp_3361_:
{
lean_object* v___x_3365_; 
if (v_isShared_3363_ == 0)
{
v___x_3365_ = v___x_3362_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v_a_3360_);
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
else
{
lean_object* v_a_3369_; lean_object* v___x_3371_; uint8_t v_isShared_3372_; uint8_t v_isSharedCheck_3378_; 
v_a_3369_ = lean_ctor_get(v_x_3358_, 0);
v_isSharedCheck_3378_ = !lean_is_exclusive(v_x_3358_);
if (v_isSharedCheck_3378_ == 0)
{
v___x_3371_ = v_x_3358_;
v_isShared_3372_ = v_isSharedCheck_3378_;
goto v_resetjp_3370_;
}
else
{
lean_inc(v_a_3369_);
lean_dec(v_x_3358_);
v___x_3371_ = lean_box(0);
v_isShared_3372_ = v_isSharedCheck_3378_;
goto v_resetjp_3370_;
}
v_resetjp_3370_:
{
lean_object* v_fst_3373_; lean_object* v___x_3375_; 
v_fst_3373_ = lean_ctor_get(v_a_3369_, 0);
lean_inc(v_fst_3373_);
lean_dec(v_a_3369_);
if (v_isShared_3372_ == 0)
{
lean_ctor_set(v___x_3371_, 0, v_fst_3373_);
v___x_3375_ = v___x_3371_;
goto v_reusejp_3374_;
}
else
{
lean_object* v_reuseFailAlloc_3377_; 
v_reuseFailAlloc_3377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3377_, 0, v_fst_3373_);
v___x_3375_ = v_reuseFailAlloc_3377_;
goto v_reusejp_3374_;
}
v_reusejp_3374_:
{
lean_object* v___x_3376_; 
v___x_3376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3376_, 0, v___x_3375_);
return v___x_3376_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0___boxed(lean_object* v_x_3379_, lean_object* v___y_3380_){
_start:
{
lean_object* v_res_3381_; 
v_res_3381_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0(v_x_3379_);
return v_res_3381_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1(lean_object* v_x_3382_){
_start:
{
lean_object* v_fst_3383_; 
v_fst_3383_ = lean_ctor_get(v_x_3382_, 0);
lean_inc(v_fst_3383_);
return v_fst_3383_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1___boxed(lean_object* v_x_3384_){
_start:
{
lean_object* v_res_3385_; 
v_res_3385_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1(v_x_3384_);
lean_dec_ref(v_x_3384_);
return v_res_3385_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2(lean_object* v_____s_3386_){
_start:
{
lean_object* v_snd_3388_; lean_object* v_fst_3389_; lean_object* v___x_3391_; uint8_t v_isShared_3392_; uint8_t v_isSharedCheck_3409_; 
v_snd_3388_ = lean_ctor_get(v_____s_3386_, 1);
v_fst_3389_ = lean_ctor_get(v_____s_3386_, 0);
v_isSharedCheck_3409_ = !lean_is_exclusive(v_____s_3386_);
if (v_isSharedCheck_3409_ == 0)
{
v___x_3391_ = v_____s_3386_;
v_isShared_3392_ = v_isSharedCheck_3409_;
goto v_resetjp_3390_;
}
else
{
lean_inc(v_snd_3388_);
lean_inc(v_fst_3389_);
lean_dec(v_____s_3386_);
v___x_3391_ = lean_box(0);
v_isShared_3392_ = v_isSharedCheck_3409_;
goto v_resetjp_3390_;
}
v_resetjp_3390_:
{
lean_object* v_fst_3393_; lean_object* v_snd_3394_; lean_object* v___x_3396_; uint8_t v_isShared_3397_; uint8_t v_isSharedCheck_3408_; 
v_fst_3393_ = lean_ctor_get(v_snd_3388_, 0);
v_snd_3394_ = lean_ctor_get(v_snd_3388_, 1);
v_isSharedCheck_3408_ = !lean_is_exclusive(v_snd_3388_);
if (v_isSharedCheck_3408_ == 0)
{
v___x_3396_ = v_snd_3388_;
v_isShared_3397_ = v_isSharedCheck_3408_;
goto v_resetjp_3395_;
}
else
{
lean_inc(v_snd_3394_);
lean_inc(v_fst_3393_);
lean_dec(v_snd_3388_);
v___x_3396_ = lean_box(0);
v_isShared_3397_ = v_isSharedCheck_3408_;
goto v_resetjp_3395_;
}
v_resetjp_3395_:
{
lean_object* v___x_3398_; lean_object* v___x_3400_; 
v___x_3398_ = lean_box(0);
if (v_isShared_3397_ == 0)
{
v___x_3400_ = v___x_3396_;
goto v_reusejp_3399_;
}
else
{
lean_object* v_reuseFailAlloc_3407_; 
v_reuseFailAlloc_3407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3407_, 0, v_fst_3393_);
lean_ctor_set(v_reuseFailAlloc_3407_, 1, v_snd_3394_);
v___x_3400_ = v_reuseFailAlloc_3407_;
goto v_reusejp_3399_;
}
v_reusejp_3399_:
{
lean_object* v___x_3402_; 
if (v_isShared_3392_ == 0)
{
lean_ctor_set(v___x_3391_, 1, v___x_3400_);
v___x_3402_ = v___x_3391_;
goto v_reusejp_3401_;
}
else
{
lean_object* v_reuseFailAlloc_3406_; 
v_reuseFailAlloc_3406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3406_, 0, v_fst_3389_);
lean_ctor_set(v_reuseFailAlloc_3406_, 1, v___x_3400_);
v___x_3402_ = v_reuseFailAlloc_3406_;
goto v_reusejp_3401_;
}
v_reusejp_3401_:
{
lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; 
v___x_3403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3403_, 0, v___x_3398_);
lean_ctor_set(v___x_3403_, 1, v___x_3402_);
v___x_3404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3404_, 0, v___x_3403_);
v___x_3405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3405_, 0, v___x_3404_);
return v___x_3405_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2___boxed(lean_object* v_____s_3410_, lean_object* v___y_3411_){
_start:
{
lean_object* v_res_3412_; 
v_res_3412_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2(v_____s_3410_);
return v_res_3412_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3(lean_object* v_a_3413_, lean_object* v_x_3414_){
_start:
{
if (lean_ptr_tag(v_x_3414_) == 0)
{
lean_object* v___x_3416_; 
v___x_3416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3416_, 0, v_x_3414_);
return v___x_3416_;
}
else
{
lean_object* v___x_3418_; uint8_t v_isShared_3419_; uint8_t v_isSharedCheck_3425_; 
v_isSharedCheck_3425_ = !lean_is_exclusive(v_x_3414_);
if (v_isSharedCheck_3425_ == 0)
{
lean_object* v_unused_3426_; 
v_unused_3426_ = lean_ctor_get(v_x_3414_, 0);
lean_dec(v_unused_3426_);
v___x_3418_ = v_x_3414_;
v_isShared_3419_ = v_isSharedCheck_3425_;
goto v_resetjp_3417_;
}
else
{
lean_dec(v_x_3414_);
v___x_3418_ = lean_box(0);
v_isShared_3419_ = v_isSharedCheck_3425_;
goto v_resetjp_3417_;
}
v_resetjp_3417_:
{
lean_object* v___x_3420_; lean_object* v___x_3422_; 
v___x_3420_ = l_Std_Http_Internal_Outbox_stop___redArg(v_a_3413_);
if (v_isShared_3419_ == 0)
{
lean_ctor_set(v___x_3418_, 0, v___x_3420_);
v___x_3422_ = v___x_3418_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3424_; 
v_reuseFailAlloc_3424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3424_, 0, v___x_3420_);
v___x_3422_ = v_reuseFailAlloc_3424_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
lean_object* v___x_3423_; 
v___x_3423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3423_, 0, v___x_3422_);
return v___x_3423_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3___boxed(lean_object* v_a_3427_, lean_object* v_x_3428_, lean_object* v___y_3429_){
_start:
{
lean_object* v_res_3430_; 
v_res_3430_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3(v_a_3427_, v_x_3428_);
lean_dec_ref(v_a_3427_);
return v_res_3430_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4(lean_object* v_fst_3431_, lean_object* v_x_3432_){
_start:
{
if (lean_ptr_tag(v_x_3432_) == 0)
{
lean_object* v_a_3434_; lean_object* v___x_3436_; uint8_t v_isShared_3437_; uint8_t v_isSharedCheck_3442_; 
lean_dec_ref(v_fst_3431_);
v_a_3434_ = lean_ctor_get(v_x_3432_, 0);
v_isSharedCheck_3442_ = !lean_is_exclusive(v_x_3432_);
if (v_isSharedCheck_3442_ == 0)
{
v___x_3436_ = v_x_3432_;
v_isShared_3437_ = v_isSharedCheck_3442_;
goto v_resetjp_3435_;
}
else
{
lean_inc(v_a_3434_);
lean_dec(v_x_3432_);
v___x_3436_ = lean_box(0);
v_isShared_3437_ = v_isSharedCheck_3442_;
goto v_resetjp_3435_;
}
v_resetjp_3435_:
{
lean_object* v___x_3439_; 
if (v_isShared_3437_ == 0)
{
v___x_3439_ = v___x_3436_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3441_; 
v_reuseFailAlloc_3441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3441_, 0, v_a_3434_);
v___x_3439_ = v_reuseFailAlloc_3441_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
lean_object* v___x_3440_; 
v___x_3440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3440_, 0, v___x_3439_);
return v___x_3440_;
}
}
}
else
{
lean_object* v_a_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3462_; 
v_a_3443_ = lean_ctor_get(v_x_3432_, 0);
v_isSharedCheck_3462_ = !lean_is_exclusive(v_x_3432_);
if (v_isSharedCheck_3462_ == 0)
{
v___x_3445_ = v_x_3432_;
v_isShared_3446_ = v_isSharedCheck_3462_;
goto v_resetjp_3444_;
}
else
{
lean_inc(v_a_3443_);
lean_dec(v_x_3432_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3462_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
lean_object* v_fst_3447_; lean_object* v_snd_3448_; lean_object* v___x_3450_; uint8_t v_isShared_3451_; uint8_t v_isSharedCheck_3461_; 
v_fst_3447_ = lean_ctor_get(v_a_3443_, 0);
v_snd_3448_ = lean_ctor_get(v_a_3443_, 1);
v_isSharedCheck_3461_ = !lean_is_exclusive(v_a_3443_);
if (v_isSharedCheck_3461_ == 0)
{
v___x_3450_ = v_a_3443_;
v_isShared_3451_ = v_isSharedCheck_3461_;
goto v_resetjp_3449_;
}
else
{
lean_inc(v_snd_3448_);
lean_inc(v_fst_3447_);
lean_dec(v_a_3443_);
v___x_3450_ = lean_box(0);
v_isShared_3451_ = v_isSharedCheck_3461_;
goto v_resetjp_3449_;
}
v_resetjp_3449_:
{
lean_object* v___x_3453_; 
if (v_isShared_3451_ == 0)
{
lean_ctor_set(v___x_3450_, 1, v_fst_3447_);
lean_ctor_set(v___x_3450_, 0, v_fst_3431_);
v___x_3453_ = v___x_3450_;
goto v_reusejp_3452_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v_fst_3431_);
lean_ctor_set(v_reuseFailAlloc_3460_, 1, v_fst_3447_);
v___x_3453_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3452_;
}
v_reusejp_3452_:
{
lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3457_; 
v___x_3454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3454_, 0, v_snd_3448_);
lean_ctor_set(v___x_3454_, 1, v___x_3453_);
v___x_3455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3455_, 0, v___x_3454_);
if (v_isShared_3446_ == 0)
{
lean_ctor_set(v___x_3445_, 0, v___x_3455_);
v___x_3457_ = v___x_3445_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3459_; 
v_reuseFailAlloc_3459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3459_, 0, v___x_3455_);
v___x_3457_ = v_reuseFailAlloc_3459_;
goto v_reusejp_3456_;
}
v_reusejp_3456_:
{
lean_object* v___x_3458_; 
v___x_3458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3458_, 0, v___x_3457_);
return v___x_3458_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4___boxed(lean_object* v_fst_3463_, lean_object* v_x_3464_, lean_object* v___y_3465_){
_start:
{
lean_object* v_res_3466_; 
v_res_3466_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4(v_fst_3463_, v_x_3464_);
return v_res_3466_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5(lean_object* v_fst_3467_, lean_object* v___x_3468_, lean_object* v_inst_3469_, lean_object* v_h_3470_, lean_object* v_responseBodyInstance_3471_, lean_object* v___x_3472_, lean_object* v___f_3473_, lean_object* v_snd_3474_, lean_object* v_x_3475_){
_start:
{
if (lean_ptr_tag(v_x_3475_) == 0)
{
lean_object* v_a_3477_; lean_object* v___x_3479_; uint8_t v_isShared_3480_; uint8_t v_isSharedCheck_3485_; 
lean_dec(v_snd_3474_);
lean_dec_ref(v___f_3473_);
lean_dec_ref(v___x_3472_);
lean_dec_ref(v_responseBodyInstance_3471_);
lean_dec_ref(v_h_3470_);
lean_dec_ref(v_inst_3469_);
lean_dec(v___x_3468_);
lean_dec_ref(v_fst_3467_);
v_a_3477_ = lean_ctor_get(v_x_3475_, 0);
v_isSharedCheck_3485_ = !lean_is_exclusive(v_x_3475_);
if (v_isSharedCheck_3485_ == 0)
{
v___x_3479_ = v_x_3475_;
v_isShared_3480_ = v_isSharedCheck_3485_;
goto v_resetjp_3478_;
}
else
{
lean_inc(v_a_3477_);
lean_dec(v_x_3475_);
v___x_3479_ = lean_box(0);
v_isShared_3480_ = v_isSharedCheck_3485_;
goto v_resetjp_3478_;
}
v_resetjp_3478_:
{
lean_object* v___x_3482_; 
if (v_isShared_3480_ == 0)
{
v___x_3482_ = v___x_3479_;
goto v_reusejp_3481_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v_a_3477_);
v___x_3482_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3481_;
}
v_reusejp_3481_:
{
lean_object* v___x_3483_; 
v___x_3483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3483_, 0, v___x_3482_);
return v___x_3483_;
}
}
}
else
{
lean_object* v_a_3486_; lean_object* v___x_3488_; uint8_t v_isShared_3489_; uint8_t v_isSharedCheck_3537_; 
v_a_3486_ = lean_ctor_get(v_x_3475_, 0);
v_isSharedCheck_3537_ = !lean_is_exclusive(v_x_3475_);
if (v_isSharedCheck_3537_ == 0)
{
v___x_3488_ = v_x_3475_;
v_isShared_3489_ = v_isSharedCheck_3537_;
goto v_resetjp_3487_;
}
else
{
lean_inc(v_a_3486_);
lean_dec(v_x_3475_);
v___x_3488_ = lean_box(0);
v_isShared_3489_ = v_isSharedCheck_3537_;
goto v_resetjp_3487_;
}
v_resetjp_3487_:
{
lean_object* v_fst_3490_; lean_object* v_snd_3491_; lean_object* v___x_3493_; uint8_t v_isShared_3494_; uint8_t v_isSharedCheck_3536_; 
v_fst_3490_ = lean_ctor_get(v_a_3486_, 0);
v_snd_3491_ = lean_ctor_get(v_a_3486_, 1);
v_isSharedCheck_3536_ = !lean_is_exclusive(v_a_3486_);
if (v_isSharedCheck_3536_ == 0)
{
v___x_3493_ = v_a_3486_;
v_isShared_3494_ = v_isSharedCheck_3536_;
goto v_resetjp_3492_;
}
else
{
lean_inc(v_snd_3491_);
lean_inc(v_fst_3490_);
lean_dec(v_a_3486_);
v___x_3493_ = lean_box(0);
v_isShared_3494_ = v_isSharedCheck_3536_;
goto v_resetjp_3492_;
}
v_resetjp_3492_:
{
uint8_t v___x_3495_; 
v___x_3495_ = l_Std_Http_Server_Driver_State_isClosed(v_fst_3467_);
if (v___x_3495_ == 0)
{
lean_dec(v_snd_3474_);
if (!lean_is_scalar(v_snd_3491_))
{
lean_object* v_val_3509_; lean_object* v___x_3511_; uint8_t v_isShared_3512_; uint8_t v_isSharedCheck_3526_; 
lean_dec_ref(v___f_3473_);
lean_dec_ref(v___x_3472_);
lean_dec_ref(v_responseBodyInstance_3471_);
lean_dec_ref(v_h_3470_);
lean_dec_ref(v_inst_3469_);
lean_dec(v___x_3468_);
v_val_3509_ = lean_ctor_get(v_snd_3491_, 0);
v_isSharedCheck_3526_ = !lean_is_exclusive(v_snd_3491_);
if (v_isSharedCheck_3526_ == 0)
{
v___x_3511_ = v_snd_3491_;
v_isShared_3512_ = v_isSharedCheck_3526_;
goto v_resetjp_3510_;
}
else
{
lean_inc(v_val_3509_);
lean_dec(v_snd_3491_);
v___x_3511_ = lean_box(0);
v_isShared_3512_ = v_isSharedCheck_3526_;
goto v_resetjp_3510_;
}
v_resetjp_3510_:
{
lean_object* v___x_3513_; uint8_t v___x_3514_; lean_object* v___x_3516_; 
v___x_3513_ = lean_alloc_ctor(2, 0, 1);
v___x_3514_ = lean_unbox(v_val_3509_);
lean_dec(v_val_3509_);
lean_ctor_set_uint8(v___x_3513_, 0, v___x_3514_);
if (v_isShared_3494_ == 0)
{
lean_ctor_set(v___x_3493_, 1, v___x_3513_);
lean_ctor_set(v___x_3493_, 0, v_fst_3467_);
v___x_3516_ = v___x_3493_;
goto v_reusejp_3515_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v_fst_3467_);
lean_ctor_set(v_reuseFailAlloc_3525_, 1, v___x_3513_);
v___x_3516_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3515_;
}
v_reusejp_3515_:
{
lean_object* v___x_3517_; lean_object* v___x_3519_; 
v___x_3517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3517_, 0, v_fst_3490_);
lean_ctor_set(v___x_3517_, 1, v___x_3516_);
if (v_isShared_3512_ == 0)
{
lean_ctor_set(v___x_3511_, 0, v___x_3517_);
v___x_3519_ = v___x_3511_;
goto v_reusejp_3518_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v___x_3517_);
v___x_3519_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3518_;
}
v_reusejp_3518_:
{
lean_object* v___x_3521_; 
if (v_isShared_3489_ == 0)
{
lean_ctor_set(v___x_3488_, 0, v___x_3519_);
v___x_3521_ = v___x_3488_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3523_; 
v_reuseFailAlloc_3523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3523_, 0, v___x_3519_);
v___x_3521_ = v_reuseFailAlloc_3523_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
lean_object* v___x_3522_; 
v___x_3522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3522_, 0, v___x_3521_);
return v___x_3522_;
}
}
}
}
}
else
{
uint8_t v___x_3496_; 
v___x_3496_ = l_Std_Http_Server_Driver_State_waits(v_fst_3467_);
if (v___x_3496_ == 0)
{
lean_object* v___x_3498_; 
lean_dec_ref(v___f_3473_);
lean_dec_ref(v___x_3472_);
lean_dec_ref(v_responseBodyInstance_3471_);
lean_dec_ref(v_h_3470_);
lean_dec_ref(v_inst_3469_);
if (v_isShared_3494_ == 0)
{
lean_ctor_set(v___x_3493_, 1, v___x_3468_);
lean_ctor_set(v___x_3493_, 0, v_fst_3467_);
v___x_3498_ = v___x_3493_;
goto v_reusejp_3497_;
}
else
{
lean_object* v_reuseFailAlloc_3505_; 
v_reuseFailAlloc_3505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3505_, 0, v_fst_3467_);
lean_ctor_set(v_reuseFailAlloc_3505_, 1, v___x_3468_);
v___x_3498_ = v_reuseFailAlloc_3505_;
goto v_reusejp_3497_;
}
v_reusejp_3497_:
{
lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3502_; 
v___x_3499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3499_, 0, v_fst_3490_);
lean_ctor_set(v___x_3499_, 1, v___x_3498_);
v___x_3500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3500_, 0, v___x_3499_);
if (v_isShared_3489_ == 0)
{
lean_ctor_set(v___x_3488_, 0, v___x_3500_);
v___x_3502_ = v___x_3488_;
goto v_reusejp_3501_;
}
else
{
lean_object* v_reuseFailAlloc_3504_; 
v_reuseFailAlloc_3504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3504_, 0, v___x_3500_);
v___x_3502_ = v_reuseFailAlloc_3504_;
goto v_reusejp_3501_;
}
v_reusejp_3501_:
{
lean_object* v___x_3503_; 
v___x_3503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3503_, 0, v___x_3502_);
return v___x_3503_;
}
}
}
else
{
lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; 
lean_del_object(v___x_3493_);
lean_del_object(v___x_3488_);
lean_dec(v___x_3468_);
v___x_3506_ = lean_unsigned_to_nat(0u);
v___x_3507_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(v_inst_3469_, v_h_3470_, v_responseBodyInstance_3471_, v___x_3472_, v_fst_3467_, v_fst_3490_);
v___x_3508_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3506_, v___x_3495_, v___x_3507_, v___f_3473_);
return v___x_3508_;
}
}
}
else
{
lean_object* v___x_3528_; 
lean_dec(v_snd_3491_);
lean_dec_ref(v___f_3473_);
lean_dec_ref(v___x_3472_);
lean_dec_ref(v_responseBodyInstance_3471_);
lean_dec_ref(v_h_3470_);
lean_dec_ref(v_inst_3469_);
lean_dec(v___x_3468_);
if (v_isShared_3494_ == 0)
{
lean_ctor_set(v___x_3493_, 1, v_snd_3474_);
lean_ctor_set(v___x_3493_, 0, v_fst_3467_);
v___x_3528_ = v___x_3493_;
goto v_reusejp_3527_;
}
else
{
lean_object* v_reuseFailAlloc_3535_; 
v_reuseFailAlloc_3535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3535_, 0, v_fst_3467_);
lean_ctor_set(v_reuseFailAlloc_3535_, 1, v_snd_3474_);
v___x_3528_ = v_reuseFailAlloc_3535_;
goto v_reusejp_3527_;
}
v_reusejp_3527_:
{
lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3532_; 
v___x_3529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3529_, 0, v_fst_3490_);
lean_ctor_set(v___x_3529_, 1, v___x_3528_);
v___x_3530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3530_, 0, v___x_3529_);
if (v_isShared_3489_ == 0)
{
lean_ctor_set(v___x_3488_, 0, v___x_3530_);
v___x_3532_ = v___x_3488_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3534_; 
v_reuseFailAlloc_3534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3534_, 0, v___x_3530_);
v___x_3532_ = v_reuseFailAlloc_3534_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
lean_object* v___x_3533_; 
v___x_3533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3533_, 0, v___x_3532_);
return v___x_3533_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5___boxed(lean_object* v_fst_3538_, lean_object* v___x_3539_, lean_object* v_inst_3540_, lean_object* v_h_3541_, lean_object* v_responseBodyInstance_3542_, lean_object* v___x_3543_, lean_object* v___f_3544_, lean_object* v_snd_3545_, lean_object* v_x_3546_, lean_object* v___y_3547_){
_start:
{
lean_object* v_res_3548_; 
v_res_3548_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5(v_fst_3538_, v___x_3539_, v_inst_3540_, v_h_3541_, v_responseBodyInstance_3542_, v___x_3543_, v___f_3544_, v_snd_3545_, v_x_3546_);
return v_res_3548_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6(lean_object* v_config_3549_, lean_object* v_fst_3550_, lean_object* v_a_3551_, lean_object* v_snd_3552_, lean_object* v___x_3553_, lean_object* v_inst_3554_, lean_object* v_h_3555_, lean_object* v_responseBodyInstance_3556_, lean_object* v___x_3557_, lean_object* v_fst_3558_, lean_object* v_x_3559_){
_start:
{
if (lean_ptr_tag(v_x_3559_) == 0)
{
lean_object* v_a_3561_; lean_object* v___x_3563_; uint8_t v_isShared_3564_; uint8_t v_isSharedCheck_3569_; 
lean_dec(v_fst_3558_);
lean_dec_ref(v___x_3557_);
lean_dec_ref(v_responseBodyInstance_3556_);
lean_dec_ref(v_h_3555_);
lean_dec_ref(v_inst_3554_);
lean_dec(v___x_3553_);
lean_dec(v_snd_3552_);
lean_dec(v_fst_3550_);
v_a_3561_ = lean_ctor_get(v_x_3559_, 0);
v_isSharedCheck_3569_ = !lean_is_exclusive(v_x_3559_);
if (v_isSharedCheck_3569_ == 0)
{
v___x_3563_ = v_x_3559_;
v_isShared_3564_ = v_isSharedCheck_3569_;
goto v_resetjp_3562_;
}
else
{
lean_inc(v_a_3561_);
lean_dec(v_x_3559_);
v___x_3563_ = lean_box(0);
v_isShared_3564_ = v_isSharedCheck_3569_;
goto v_resetjp_3562_;
}
v_resetjp_3562_:
{
lean_object* v___x_3566_; 
if (v_isShared_3564_ == 0)
{
v___x_3566_ = v___x_3563_;
goto v_reusejp_3565_;
}
else
{
lean_object* v_reuseFailAlloc_3568_; 
v_reuseFailAlloc_3568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3568_, 0, v_a_3561_);
v___x_3566_ = v_reuseFailAlloc_3568_;
goto v_reusejp_3565_;
}
v_reusejp_3565_:
{
lean_object* v___x_3567_; 
v___x_3567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3567_, 0, v___x_3566_);
return v___x_3567_;
}
}
}
else
{
lean_object* v_a_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v_fst_3573_; lean_object* v_snd_3574_; lean_object* v___f_3575_; lean_object* v___f_3576_; lean_object* v___x_3577_; uint8_t v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; 
v_a_3570_ = lean_ctor_get(v_x_3559_, 0);
lean_inc(v_a_3570_);
lean_dec_ref_known(v_x_3559_, 1);
v___x_3571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3571_, 0, v_a_3570_);
lean_inc(v_snd_3552_);
v___x_3572_ = l_Std_Http_Server_Driver_step(v_config_3549_, v_fst_3550_, v_a_3551_, v_snd_3552_, v___x_3571_);
v_fst_3573_ = lean_ctor_get(v___x_3572_, 0);
lean_inc_n(v_fst_3573_, 2);
v_snd_3574_ = lean_ctor_get(v___x_3572_, 1);
lean_inc(v_snd_3574_);
lean_dec_ref(v___x_3572_);
v___f_3575_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_3575_, 0, v_fst_3573_);
lean_inc_ref(v___x_3557_);
lean_inc_ref(v_responseBodyInstance_3556_);
lean_inc_ref(v_h_3555_);
lean_inc_ref(v_inst_3554_);
v___f_3576_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5___boxed), 10, 8);
lean_closure_set(v___f_3576_, 0, v_fst_3573_);
lean_closure_set(v___f_3576_, 1, v___x_3553_);
lean_closure_set(v___f_3576_, 2, v_inst_3554_);
lean_closure_set(v___f_3576_, 3, v_h_3555_);
lean_closure_set(v___f_3576_, 4, v_responseBodyInstance_3556_);
lean_closure_set(v___f_3576_, 5, v___x_3557_);
lean_closure_set(v___f_3576_, 6, v___f_3575_);
lean_closure_set(v___f_3576_, 7, v_snd_3552_);
v___x_3577_ = lean_unsigned_to_nat(0u);
v___x_3578_ = 0;
v___x_3579_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(v_inst_3554_, v_h_3555_, v_responseBodyInstance_3556_, v___x_3557_, v_fst_3558_, v_snd_3574_);
v___x_3580_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3577_, v___x_3578_, v___x_3579_, v___f_3576_);
return v___x_3580_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6___boxed(lean_object* v_config_3581_, lean_object* v_fst_3582_, lean_object* v_a_3583_, lean_object* v_snd_3584_, lean_object* v___x_3585_, lean_object* v_inst_3586_, lean_object* v_h_3587_, lean_object* v_responseBodyInstance_3588_, lean_object* v___x_3589_, lean_object* v_fst_3590_, lean_object* v_x_3591_, lean_object* v___y_3592_){
_start:
{
lean_object* v_res_3593_; 
v_res_3593_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6(v_config_3581_, v_fst_3582_, v_a_3583_, v_snd_3584_, v___x_3585_, v_inst_3586_, v_h_3587_, v_responseBodyInstance_3588_, v___x_3589_, v_fst_3590_, v_x_3591_);
lean_dec(v_a_3583_);
lean_dec_ref(v_config_3581_);
return v_res_3593_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7(lean_object* v_config_3594_, lean_object* v_fst_3595_, lean_object* v_snd_3596_, lean_object* v___x_3597_, lean_object* v_inst_3598_, lean_object* v_h_3599_, lean_object* v_responseBodyInstance_3600_, lean_object* v___x_3601_, lean_object* v_fst_3602_, lean_object* v_x_3603_){
_start:
{
if (lean_ptr_tag(v_x_3603_) == 0)
{
lean_object* v_a_3605_; lean_object* v___x_3607_; uint8_t v_isShared_3608_; uint8_t v_isSharedCheck_3613_; 
lean_dec(v_fst_3602_);
lean_dec_ref(v___x_3601_);
lean_dec_ref(v_responseBodyInstance_3600_);
lean_dec_ref(v_h_3599_);
lean_dec_ref(v_inst_3598_);
lean_dec(v___x_3597_);
lean_dec(v_snd_3596_);
lean_dec(v_fst_3595_);
lean_dec_ref(v_config_3594_);
v_a_3605_ = lean_ctor_get(v_x_3603_, 0);
v_isSharedCheck_3613_ = !lean_is_exclusive(v_x_3603_);
if (v_isSharedCheck_3613_ == 0)
{
v___x_3607_ = v_x_3603_;
v_isShared_3608_ = v_isSharedCheck_3613_;
goto v_resetjp_3606_;
}
else
{
lean_inc(v_a_3605_);
lean_dec(v_x_3603_);
v___x_3607_ = lean_box(0);
v_isShared_3608_ = v_isSharedCheck_3613_;
goto v_resetjp_3606_;
}
v_resetjp_3606_:
{
lean_object* v___x_3610_; 
if (v_isShared_3608_ == 0)
{
v___x_3610_ = v___x_3607_;
goto v_reusejp_3609_;
}
else
{
lean_object* v_reuseFailAlloc_3612_; 
v_reuseFailAlloc_3612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3612_, 0, v_a_3605_);
v___x_3610_ = v_reuseFailAlloc_3612_;
goto v_reusejp_3609_;
}
v_reusejp_3609_:
{
lean_object* v___x_3611_; 
v___x_3611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3611_, 0, v___x_3610_);
return v___x_3611_;
}
}
}
else
{
lean_object* v_a_3614_; lean_object* v___x_3616_; uint8_t v_isShared_3617_; uint8_t v_isSharedCheck_3634_; 
v_a_3614_ = lean_ctor_get(v_x_3603_, 0);
v_isSharedCheck_3634_ = !lean_is_exclusive(v_x_3603_);
if (v_isSharedCheck_3634_ == 0)
{
v___x_3616_ = v_x_3603_;
v_isShared_3617_ = v_isSharedCheck_3634_;
goto v_resetjp_3615_;
}
else
{
lean_inc(v_a_3614_);
lean_dec(v_x_3603_);
v___x_3616_ = lean_box(0);
v_isShared_3617_ = v_isSharedCheck_3634_;
goto v_resetjp_3615_;
}
v_resetjp_3615_:
{
lean_object* v___f_3618_; lean_object* v___x_3619_; uint8_t v___x_3620_; lean_object* v_val_3622_; lean_object* v___x_3625_; 
v___f_3618_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6___boxed), 12, 10);
lean_closure_set(v___f_3618_, 0, v_config_3594_);
lean_closure_set(v___f_3618_, 1, v_fst_3595_);
lean_closure_set(v___f_3618_, 2, v_a_3614_);
lean_closure_set(v___f_3618_, 3, v_snd_3596_);
lean_closure_set(v___f_3618_, 4, v___x_3597_);
lean_closure_set(v___f_3618_, 5, v_inst_3598_);
lean_closure_set(v___f_3618_, 6, v_h_3599_);
lean_closure_set(v___f_3618_, 7, v_responseBodyInstance_3600_);
lean_closure_set(v___f_3618_, 8, v___x_3601_);
lean_closure_set(v___f_3618_, 9, v_fst_3602_);
v___x_3619_ = lean_unsigned_to_nat(0u);
v___x_3620_ = 0;
v___x_3625_ = lean_get_current_time();
if (lean_ptr_tag(v___x_3625_) == 0)
{
lean_object* v_a_3626_; lean_object* v___x_3628_; 
v_a_3626_ = lean_ctor_get(v___x_3625_, 0);
lean_inc(v_a_3626_);
lean_dec_ref_known(v___x_3625_, 1);
if (v_isShared_3617_ == 0)
{
lean_ctor_set(v___x_3616_, 0, v_a_3626_);
v___x_3628_ = v___x_3616_;
goto v_reusejp_3627_;
}
else
{
lean_object* v_reuseFailAlloc_3629_; 
v_reuseFailAlloc_3629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3629_, 0, v_a_3626_);
v___x_3628_ = v_reuseFailAlloc_3629_;
goto v_reusejp_3627_;
}
v_reusejp_3627_:
{
v_val_3622_ = v___x_3628_;
goto v___jp_3621_;
}
}
else
{
lean_object* v_a_3630_; lean_object* v___x_3632_; 
v_a_3630_ = lean_ctor_get(v___x_3625_, 0);
lean_inc(v_a_3630_);
lean_dec_ref_known(v___x_3625_, 1);
if (v_isShared_3617_ == 0)
{
lean_ctor_set_tag(v___x_3616_, 0);
lean_ctor_set(v___x_3616_, 0, v_a_3630_);
v___x_3632_ = v___x_3616_;
goto v_reusejp_3631_;
}
else
{
lean_object* v_reuseFailAlloc_3633_; 
v_reuseFailAlloc_3633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3633_, 0, v_a_3630_);
v___x_3632_ = v_reuseFailAlloc_3633_;
goto v_reusejp_3631_;
}
v_reusejp_3631_:
{
v_val_3622_ = v___x_3632_;
goto v___jp_3621_;
}
}
v___jp_3621_:
{
lean_object* v___x_3623_; lean_object* v___x_3624_; 
v___x_3623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3623_, 0, v_val_3622_);
v___x_3624_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3619_, v___x_3620_, v___x_3623_, v___f_3618_);
return v___x_3624_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7___boxed(lean_object* v_config_3635_, lean_object* v_fst_3636_, lean_object* v_snd_3637_, lean_object* v___x_3638_, lean_object* v_inst_3639_, lean_object* v_h_3640_, lean_object* v_responseBodyInstance_3641_, lean_object* v___x_3642_, lean_object* v_fst_3643_, lean_object* v_x_3644_, lean_object* v___y_3645_){
_start:
{
lean_object* v_res_3646_; 
v_res_3646_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7(v_config_3635_, v_fst_3636_, v_snd_3637_, v___x_3638_, v_inst_3639_, v_h_3640_, v_responseBodyInstance_3641_, v___x_3642_, v_fst_3643_, v_x_3644_);
return v_res_3646_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8(lean_object* v_config_3647_, lean_object* v___x_3648_, lean_object* v_inst_3649_, lean_object* v_h_3650_, lean_object* v_responseBodyInstance_3651_, lean_object* v___x_3652_, lean_object* v_x_3653_, lean_object* v_____s_3654_){
_start:
{
lean_object* v_snd_3656_; lean_object* v_fst_3657_; lean_object* v_fst_3658_; lean_object* v_snd_3659_; lean_object* v___f_3660_; lean_object* v___x_3661_; uint8_t v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; 
v_snd_3656_ = lean_ctor_get(v_____s_3654_, 1);
lean_inc(v_snd_3656_);
v_fst_3657_ = lean_ctor_get(v_____s_3654_, 0);
lean_inc(v_fst_3657_);
lean_dec_ref(v_____s_3654_);
v_fst_3658_ = lean_ctor_get(v_snd_3656_, 0);
lean_inc(v_fst_3658_);
v_snd_3659_ = lean_ctor_get(v_snd_3656_, 1);
lean_inc(v_snd_3659_);
lean_dec(v_snd_3656_);
v___f_3660_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7___boxed), 11, 9);
lean_closure_set(v___f_3660_, 0, v_config_3647_);
lean_closure_set(v___f_3660_, 1, v_fst_3658_);
lean_closure_set(v___f_3660_, 2, v_snd_3659_);
lean_closure_set(v___f_3660_, 3, v___x_3648_);
lean_closure_set(v___f_3660_, 4, v_inst_3649_);
lean_closure_set(v___f_3660_, 5, v_h_3650_);
lean_closure_set(v___f_3660_, 6, v_responseBodyInstance_3651_);
lean_closure_set(v___f_3660_, 7, v___x_3652_);
lean_closure_set(v___f_3660_, 8, v_fst_3657_);
v___x_3661_ = lean_unsigned_to_nat(0u);
v___x_3662_ = 0;
v___x_3663_ = lean_io_mono_ms_now();
v___x_3664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3664_, 0, v___x_3663_);
v___x_3665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3664_);
v___x_3666_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3661_, v___x_3662_, v___x_3665_, v___f_3660_);
return v___x_3666_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8___boxed(lean_object* v_config_3667_, lean_object* v___x_3668_, lean_object* v_inst_3669_, lean_object* v_h_3670_, lean_object* v_responseBodyInstance_3671_, lean_object* v___x_3672_, lean_object* v_x_3673_, lean_object* v_____s_3674_, lean_object* v___y_3675_){
_start:
{
lean_object* v_res_3676_; 
v_res_3676_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8(v_config_3667_, v___x_3668_, v_inst_3669_, v_h_3670_, v_responseBodyInstance_3671_, v___x_3672_, v_x_3673_, v_____s_3674_);
return v_res_3676_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10(lean_object* v___f_3677_, lean_object* v___x_3678_){
_start:
{
lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___f_3682_; lean_object* v___x_3683_; 
v___x_3680_ = lean_unsigned_to_nat(0u);
v___x_3681_ = lean_box(0);
v___f_3682_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__0));
v___x_3683_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3682_, v___f_3677_, v___x_3680_, v___x_3681_, v___x_3678_);
return v___x_3683_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10___boxed(lean_object* v___f_3684_, lean_object* v___x_3685_, lean_object* v___y_3686_){
_start:
{
lean_object* v_res_3687_; 
v_res_3687_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10(v___f_3684_, v___x_3685_);
return v_res_3687_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9(lean_object* v___f_3688_, lean_object* v_close_3689_, lean_object* v_socket_3690_, lean_object* v_x_3691_){
_start:
{
lean_object* v___x_3693_; uint8_t v___x_3694_; lean_object* v_val_3696_; lean_object* v___x_3699_; 
v___x_3693_ = lean_unsigned_to_nat(0u);
v___x_3694_ = 0;
v___x_3699_ = lean_apply_2(v_close_3689_, v_socket_3690_, lean_box(0));
if (lean_ptr_tag(v___x_3699_) == 0)
{
lean_object* v_a_3700_; lean_object* v___x_3702_; uint8_t v_isShared_3703_; uint8_t v_isSharedCheck_3707_; 
v_a_3700_ = lean_ctor_get(v___x_3699_, 0);
v_isSharedCheck_3707_ = !lean_is_exclusive(v___x_3699_);
if (v_isSharedCheck_3707_ == 0)
{
v___x_3702_ = v___x_3699_;
v_isShared_3703_ = v_isSharedCheck_3707_;
goto v_resetjp_3701_;
}
else
{
lean_inc(v_a_3700_);
lean_dec(v___x_3699_);
v___x_3702_ = lean_box(0);
v_isShared_3703_ = v_isSharedCheck_3707_;
goto v_resetjp_3701_;
}
v_resetjp_3701_:
{
lean_object* v___x_3705_; 
if (v_isShared_3703_ == 0)
{
lean_ctor_set_tag(v___x_3702_, 1);
v___x_3705_ = v___x_3702_;
goto v_reusejp_3704_;
}
else
{
lean_object* v_reuseFailAlloc_3706_; 
v_reuseFailAlloc_3706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3706_, 0, v_a_3700_);
v___x_3705_ = v_reuseFailAlloc_3706_;
goto v_reusejp_3704_;
}
v_reusejp_3704_:
{
v_val_3696_ = v___x_3705_;
goto v___jp_3695_;
}
}
}
else
{
lean_object* v_a_3708_; lean_object* v___x_3710_; uint8_t v_isShared_3711_; uint8_t v_isSharedCheck_3715_; 
v_a_3708_ = lean_ctor_get(v___x_3699_, 0);
v_isSharedCheck_3715_ = !lean_is_exclusive(v___x_3699_);
if (v_isSharedCheck_3715_ == 0)
{
v___x_3710_ = v___x_3699_;
v_isShared_3711_ = v_isSharedCheck_3715_;
goto v_resetjp_3709_;
}
else
{
lean_inc(v_a_3708_);
lean_dec(v___x_3699_);
v___x_3710_ = lean_box(0);
v_isShared_3711_ = v_isSharedCheck_3715_;
goto v_resetjp_3709_;
}
v_resetjp_3709_:
{
lean_object* v___x_3713_; 
if (v_isShared_3711_ == 0)
{
lean_ctor_set_tag(v___x_3710_, 0);
v___x_3713_ = v___x_3710_;
goto v_reusejp_3712_;
}
else
{
lean_object* v_reuseFailAlloc_3714_; 
v_reuseFailAlloc_3714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3714_, 0, v_a_3708_);
v___x_3713_ = v_reuseFailAlloc_3714_;
goto v_reusejp_3712_;
}
v_reusejp_3712_:
{
v_val_3696_ = v___x_3713_;
goto v___jp_3695_;
}
}
}
v___jp_3695_:
{
lean_object* v___x_3697_; lean_object* v___x_3698_; 
v___x_3697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3697_, 0, v_val_3696_);
v___x_3698_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3693_, v___x_3694_, v___x_3697_, v___f_3688_);
return v___x_3698_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9___boxed(lean_object* v___f_3716_, lean_object* v_close_3717_, lean_object* v_socket_3718_, lean_object* v_x_3719_, lean_object* v___y_3720_){
_start:
{
lean_object* v_res_3721_; 
v_res_3721_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9(v___f_3716_, v_close_3717_, v_socket_3718_, v_x_3719_);
lean_dec(v_x_3719_);
return v_res_3721_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11(lean_object* v_inst_3722_, lean_object* v_a_3723_, lean_object* v_machine_3724_, lean_object* v_config_3725_, lean_object* v_h_3726_, lean_object* v_responseBodyInstance_3727_, lean_object* v___x_3728_, lean_object* v___f_3729_, lean_object* v___f_3730_, lean_object* v_socket_3731_, lean_object* v___f_3732_, lean_object* v___f_3733_, lean_object* v_x_3734_){
_start:
{
if (lean_ptr_tag(v_x_3734_) == 0)
{
lean_object* v_a_3736_; lean_object* v___x_3738_; uint8_t v_isShared_3739_; uint8_t v_isSharedCheck_3744_; 
lean_dec_ref(v___f_3733_);
lean_dec_ref(v___f_3732_);
lean_dec(v_socket_3731_);
lean_dec_ref(v___f_3730_);
lean_dec_ref(v___f_3729_);
lean_dec_ref(v___x_3728_);
lean_dec_ref(v_responseBodyInstance_3727_);
lean_dec_ref(v_h_3726_);
lean_dec_ref(v_config_3725_);
lean_dec_ref(v_machine_3724_);
lean_dec_ref(v_a_3723_);
lean_dec_ref(v_inst_3722_);
v_a_3736_ = lean_ctor_get(v_x_3734_, 0);
v_isSharedCheck_3744_ = !lean_is_exclusive(v_x_3734_);
if (v_isSharedCheck_3744_ == 0)
{
v___x_3738_ = v_x_3734_;
v_isShared_3739_ = v_isSharedCheck_3744_;
goto v_resetjp_3737_;
}
else
{
lean_inc(v_a_3736_);
lean_dec(v_x_3734_);
v___x_3738_ = lean_box(0);
v_isShared_3739_ = v_isSharedCheck_3744_;
goto v_resetjp_3737_;
}
v_resetjp_3737_:
{
lean_object* v___x_3741_; 
if (v_isShared_3739_ == 0)
{
v___x_3741_ = v___x_3738_;
goto v_reusejp_3740_;
}
else
{
lean_object* v_reuseFailAlloc_3743_; 
v_reuseFailAlloc_3743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3743_, 0, v_a_3736_);
v___x_3741_ = v_reuseFailAlloc_3743_;
goto v_reusejp_3740_;
}
v_reusejp_3740_:
{
lean_object* v___x_3742_; 
v___x_3742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3742_, 0, v___x_3741_);
return v___x_3742_;
}
}
}
else
{
lean_object* v_a_3745_; lean_object* v_close_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___f_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___f_3754_; lean_object* v___x_3755_; lean_object* v___f_3756_; lean_object* v___x_3757_; uint8_t v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___y_3762_; 
v_a_3745_ = lean_ctor_get(v_x_3734_, 0);
lean_inc(v_a_3745_);
lean_dec_ref_known(v_x_3734_, 1);
v_close_3746_ = lean_ctor_get(v_inst_3722_, 3);
lean_inc_ref(v_close_3746_);
v___x_3747_ = lean_box(0);
v___x_3748_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3748_, 0, v_a_3723_);
lean_ctor_set(v___x_3748_, 1, v_a_3745_);
lean_ctor_set(v___x_3748_, 2, v___x_3747_);
lean_ctor_set(v___x_3748_, 3, v___x_3747_);
lean_ctor_set(v___x_3748_, 4, v___x_3747_);
v___x_3749_ = l_Std_Http_Server_Driver_init(v_machine_3724_);
v___x_3750_ = lean_box(0);
v___f_3751_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8___boxed), 9, 6);
lean_closure_set(v___f_3751_, 0, v_config_3725_);
lean_closure_set(v___f_3751_, 1, v___x_3750_);
lean_closure_set(v___f_3751_, 2, v_inst_3722_);
lean_closure_set(v___f_3751_, 3, v_h_3726_);
lean_closure_set(v___f_3751_, 4, v_responseBodyInstance_3727_);
lean_closure_set(v___f_3751_, 5, v___x_3728_);
v___x_3752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3752_, 0, v___x_3749_);
lean_ctor_set(v___x_3752_, 1, v___x_3750_);
v___x_3753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3753_, 0, v___x_3748_);
lean_ctor_set(v___x_3753_, 1, v___x_3752_);
v___f_3754_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10___boxed), 3, 2);
lean_closure_set(v___f_3754_, 0, v___f_3751_);
lean_closure_set(v___f_3754_, 1, v___x_3753_);
v___x_3755_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_3755_, 0, lean_box(0));
lean_closure_set(v___x_3755_, 1, lean_box(0));
lean_closure_set(v___x_3755_, 2, lean_box(0));
lean_closure_set(v___x_3755_, 3, v___f_3754_);
lean_closure_set(v___x_3755_, 4, v___f_3729_);
v___f_3756_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9___boxed), 5, 3);
lean_closure_set(v___f_3756_, 0, v___f_3730_);
lean_closure_set(v___f_3756_, 1, v_close_3746_);
lean_closure_set(v___f_3756_, 2, v_socket_3731_);
v___x_3757_ = lean_unsigned_to_nat(0u);
v___x_3758_ = 0;
v___x_3759_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_3759_, 0, lean_box(0));
lean_closure_set(v___x_3759_, 1, lean_box(0));
lean_closure_set(v___x_3759_, 2, lean_box(0));
lean_closure_set(v___x_3759_, 3, v___f_3732_);
v___x_3760_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_3755_, v___f_3756_, v___x_3757_, v___x_3758_);
if (lean_ptr_tag(v___x_3760_) == 0)
{
lean_object* v_a_3765_; 
lean_dec_ref(v___x_3759_);
v_a_3765_ = lean_ctor_get(v___x_3760_, 0);
lean_inc(v_a_3765_);
lean_dec_ref_known(v___x_3760_, 1);
if (lean_obj_tag(v_a_3765_) == 0)
{
lean_object* v_a_3766_; lean_object* v___x_3768_; uint8_t v_isShared_3769_; uint8_t v_isSharedCheck_3773_; 
v_a_3766_ = lean_ctor_get(v_a_3765_, 0);
v_isSharedCheck_3773_ = !lean_is_exclusive(v_a_3765_);
if (v_isSharedCheck_3773_ == 0)
{
v___x_3768_ = v_a_3765_;
v_isShared_3769_ = v_isSharedCheck_3773_;
goto v_resetjp_3767_;
}
else
{
lean_inc(v_a_3766_);
lean_dec(v_a_3765_);
v___x_3768_ = lean_box(0);
v_isShared_3769_ = v_isSharedCheck_3773_;
goto v_resetjp_3767_;
}
v_resetjp_3767_:
{
lean_object* v___x_3771_; 
if (v_isShared_3769_ == 0)
{
v___x_3771_ = v___x_3768_;
goto v_reusejp_3770_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v_a_3766_);
v___x_3771_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3770_;
}
v_reusejp_3770_:
{
v___y_3762_ = v___x_3771_;
goto v___jp_3761_;
}
}
}
else
{
lean_object* v_a_3774_; lean_object* v___x_3776_; uint8_t v_isShared_3777_; uint8_t v_isSharedCheck_3782_; 
v_a_3774_ = lean_ctor_get(v_a_3765_, 0);
v_isSharedCheck_3782_ = !lean_is_exclusive(v_a_3765_);
if (v_isSharedCheck_3782_ == 0)
{
v___x_3776_ = v_a_3765_;
v_isShared_3777_ = v_isSharedCheck_3782_;
goto v_resetjp_3775_;
}
else
{
lean_inc(v_a_3774_);
lean_dec(v_a_3765_);
v___x_3776_ = lean_box(0);
v_isShared_3777_ = v_isSharedCheck_3782_;
goto v_resetjp_3775_;
}
v_resetjp_3775_:
{
lean_object* v_fst_3778_; lean_object* v___x_3780_; 
v_fst_3778_ = lean_ctor_get(v_a_3774_, 0);
lean_inc(v_fst_3778_);
lean_dec(v_a_3774_);
if (v_isShared_3777_ == 0)
{
lean_ctor_set(v___x_3776_, 0, v_fst_3778_);
v___x_3780_ = v___x_3776_;
goto v_reusejp_3779_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v_fst_3778_);
v___x_3780_ = v_reuseFailAlloc_3781_;
goto v_reusejp_3779_;
}
v_reusejp_3779_:
{
v___y_3762_ = v___x_3780_;
goto v___jp_3761_;
}
}
}
}
else
{
lean_object* v_a_3783_; lean_object* v___x_3785_; uint8_t v_isShared_3786_; uint8_t v_isSharedCheck_3792_; 
v_a_3783_ = lean_ctor_get(v___x_3760_, 0);
v_isSharedCheck_3792_ = !lean_is_exclusive(v___x_3760_);
if (v_isSharedCheck_3792_ == 0)
{
v___x_3785_ = v___x_3760_;
v_isShared_3786_ = v_isSharedCheck_3792_;
goto v_resetjp_3784_;
}
else
{
lean_inc(v_a_3783_);
lean_dec(v___x_3760_);
v___x_3785_ = lean_box(0);
v_isShared_3786_ = v_isSharedCheck_3792_;
goto v_resetjp_3784_;
}
v_resetjp_3784_:
{
lean_object* v___x_3787_; lean_object* v___x_3789_; 
v___x_3787_ = lean_task_map(v___x_3759_, v_a_3783_, v___x_3757_, v___x_3758_);
if (v_isShared_3786_ == 0)
{
lean_ctor_set(v___x_3785_, 0, v___x_3787_);
v___x_3789_ = v___x_3785_;
goto v_reusejp_3788_;
}
else
{
lean_object* v_reuseFailAlloc_3791_; 
v_reuseFailAlloc_3791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3791_, 0, v___x_3787_);
v___x_3789_ = v_reuseFailAlloc_3791_;
goto v_reusejp_3788_;
}
v_reusejp_3788_:
{
lean_object* v___x_3790_; 
v___x_3790_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3757_, v___x_3758_, v___x_3789_, v___f_3733_);
return v___x_3790_;
}
}
}
v___jp_3761_:
{
lean_object* v___x_3763_; lean_object* v___x_3764_; 
v___x_3763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3763_, 0, v___y_3762_);
v___x_3764_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3757_, v___x_3758_, v___x_3763_, v___f_3733_);
return v___x_3764_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11___boxed(lean_object* v_inst_3793_, lean_object* v_a_3794_, lean_object* v_machine_3795_, lean_object* v_config_3796_, lean_object* v_h_3797_, lean_object* v_responseBodyInstance_3798_, lean_object* v___x_3799_, lean_object* v___f_3800_, lean_object* v___f_3801_, lean_object* v_socket_3802_, lean_object* v___f_3803_, lean_object* v___f_3804_, lean_object* v_x_3805_, lean_object* v___y_3806_){
_start:
{
lean_object* v_res_3807_; 
v_res_3807_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11(v_inst_3793_, v_a_3794_, v_machine_3795_, v_config_3796_, v_h_3797_, v_responseBodyInstance_3798_, v___x_3799_, v___f_3800_, v___f_3801_, v_socket_3802_, v___f_3803_, v___f_3804_, v_x_3805_);
return v_res_3807_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12(lean_object* v_inst_3808_, lean_object* v_machine_3809_, lean_object* v_config_3810_, lean_object* v_h_3811_, lean_object* v_responseBodyInstance_3812_, lean_object* v___x_3813_, lean_object* v___f_3814_, lean_object* v___f_3815_, lean_object* v_socket_3816_, lean_object* v___f_3817_, lean_object* v___f_3818_, lean_object* v___x_3819_, lean_object* v_x_3820_){
_start:
{
if (lean_ptr_tag(v_x_3820_) == 0)
{
lean_object* v_a_3822_; lean_object* v___x_3824_; uint8_t v_isShared_3825_; uint8_t v_isSharedCheck_3830_; 
lean_dec(v___x_3819_);
lean_dec_ref(v___f_3818_);
lean_dec_ref(v___f_3817_);
lean_dec(v_socket_3816_);
lean_dec_ref(v___f_3815_);
lean_dec_ref(v___f_3814_);
lean_dec_ref(v___x_3813_);
lean_dec_ref(v_responseBodyInstance_3812_);
lean_dec_ref(v_h_3811_);
lean_dec_ref(v_config_3810_);
lean_dec_ref(v_machine_3809_);
lean_dec_ref(v_inst_3808_);
v_a_3822_ = lean_ctor_get(v_x_3820_, 0);
v_isSharedCheck_3830_ = !lean_is_exclusive(v_x_3820_);
if (v_isSharedCheck_3830_ == 0)
{
v___x_3824_ = v_x_3820_;
v_isShared_3825_ = v_isSharedCheck_3830_;
goto v_resetjp_3823_;
}
else
{
lean_inc(v_a_3822_);
lean_dec(v_x_3820_);
v___x_3824_ = lean_box(0);
v_isShared_3825_ = v_isSharedCheck_3830_;
goto v_resetjp_3823_;
}
v_resetjp_3823_:
{
lean_object* v___x_3827_; 
if (v_isShared_3825_ == 0)
{
v___x_3827_ = v___x_3824_;
goto v_reusejp_3826_;
}
else
{
lean_object* v_reuseFailAlloc_3829_; 
v_reuseFailAlloc_3829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3829_, 0, v_a_3822_);
v___x_3827_ = v_reuseFailAlloc_3829_;
goto v_reusejp_3826_;
}
v_reusejp_3826_:
{
lean_object* v___x_3828_; 
v___x_3828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3828_, 0, v___x_3827_);
return v___x_3828_;
}
}
}
else
{
lean_object* v_a_3831_; lean_object* v___x_3833_; uint8_t v_isShared_3834_; uint8_t v_isSharedCheck_3844_; 
v_a_3831_ = lean_ctor_get(v_x_3820_, 0);
v_isSharedCheck_3844_ = !lean_is_exclusive(v_x_3820_);
if (v_isSharedCheck_3844_ == 0)
{
v___x_3833_ = v_x_3820_;
v_isShared_3834_ = v_isSharedCheck_3844_;
goto v_resetjp_3832_;
}
else
{
lean_inc(v_a_3831_);
lean_dec(v_x_3820_);
v___x_3833_ = lean_box(0);
v_isShared_3834_ = v_isSharedCheck_3844_;
goto v_resetjp_3832_;
}
v_resetjp_3832_:
{
lean_object* v___f_3835_; lean_object* v___x_3836_; uint8_t v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3840_; 
v___f_3835_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11___boxed), 14, 12);
lean_closure_set(v___f_3835_, 0, v_inst_3808_);
lean_closure_set(v___f_3835_, 1, v_a_3831_);
lean_closure_set(v___f_3835_, 2, v_machine_3809_);
lean_closure_set(v___f_3835_, 3, v_config_3810_);
lean_closure_set(v___f_3835_, 4, v_h_3811_);
lean_closure_set(v___f_3835_, 5, v_responseBodyInstance_3812_);
lean_closure_set(v___f_3835_, 6, v___x_3813_);
lean_closure_set(v___f_3835_, 7, v___f_3814_);
lean_closure_set(v___f_3835_, 8, v___f_3815_);
lean_closure_set(v___f_3835_, 9, v_socket_3816_);
lean_closure_set(v___f_3835_, 10, v___f_3817_);
lean_closure_set(v___f_3835_, 11, v___f_3818_);
v___x_3836_ = lean_unsigned_to_nat(0u);
v___x_3837_ = 0;
v___x_3838_ = l_Std_CloseableChannel_new___redArg(v___x_3819_);
if (v_isShared_3834_ == 0)
{
lean_ctor_set(v___x_3833_, 0, v___x_3838_);
v___x_3840_ = v___x_3833_;
goto v_reusejp_3839_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v___x_3838_);
v___x_3840_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3839_;
}
v_reusejp_3839_:
{
lean_object* v___x_3841_; lean_object* v___x_3842_; 
v___x_3841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3841_, 0, v___x_3840_);
v___x_3842_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3836_, v___x_3837_, v___x_3841_, v___f_3835_);
return v___x_3842_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12___boxed(lean_object* v_inst_3845_, lean_object* v_machine_3846_, lean_object* v_config_3847_, lean_object* v_h_3848_, lean_object* v_responseBodyInstance_3849_, lean_object* v___x_3850_, lean_object* v___f_3851_, lean_object* v___f_3852_, lean_object* v_socket_3853_, lean_object* v___f_3854_, lean_object* v___f_3855_, lean_object* v___x_3856_, lean_object* v_x_3857_, lean_object* v___y_3858_){
_start:
{
lean_object* v_res_3859_; 
v_res_3859_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12(v_inst_3845_, v_machine_3846_, v_config_3847_, v_h_3848_, v_responseBodyInstance_3849_, v___x_3850_, v___f_3851_, v___f_3852_, v_socket_3853_, v___f_3854_, v___f_3855_, v___x_3856_, v_x_3857_);
return v_res_3859_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13(lean_object* v_handler_3860_, lean_object* v_config_3861_, lean_object* v_extensions_3862_, lean_object* v_socket_3863_, lean_object* v_serverContext_3864_, lean_object* v_connectionContext_3865_, lean_object* v_wd_3866_, lean_object* v_inst_3867_, lean_object* v_machine_3868_, lean_object* v_h_3869_, lean_object* v_responseBodyInstance_3870_, lean_object* v___f_3871_, lean_object* v___f_3872_, lean_object* v___f_3873_, lean_object* v___x_3874_, lean_object* v_x_3875_){
_start:
{
if (lean_ptr_tag(v_x_3875_) == 0)
{
lean_object* v_a_3877_; lean_object* v___x_3879_; uint8_t v_isShared_3880_; uint8_t v_isSharedCheck_3885_; 
lean_dec(v___x_3874_);
lean_dec_ref(v___f_3873_);
lean_dec_ref(v___f_3872_);
lean_dec_ref(v___f_3871_);
lean_dec_ref(v_responseBodyInstance_3870_);
lean_dec_ref(v_h_3869_);
lean_dec_ref(v_machine_3868_);
lean_dec_ref(v_inst_3867_);
lean_dec_ref(v_wd_3866_);
lean_dec_ref(v_connectionContext_3865_);
lean_dec_ref(v_serverContext_3864_);
lean_dec(v_socket_3863_);
lean_dec(v_extensions_3862_);
lean_dec_ref(v_config_3861_);
lean_dec(v_handler_3860_);
v_a_3877_ = lean_ctor_get(v_x_3875_, 0);
v_isSharedCheck_3885_ = !lean_is_exclusive(v_x_3875_);
if (v_isSharedCheck_3885_ == 0)
{
v___x_3879_ = v_x_3875_;
v_isShared_3880_ = v_isSharedCheck_3885_;
goto v_resetjp_3878_;
}
else
{
lean_inc(v_a_3877_);
lean_dec(v_x_3875_);
v___x_3879_ = lean_box(0);
v_isShared_3880_ = v_isSharedCheck_3885_;
goto v_resetjp_3878_;
}
v_resetjp_3878_:
{
lean_object* v___x_3882_; 
if (v_isShared_3880_ == 0)
{
v___x_3882_ = v___x_3879_;
goto v_reusejp_3881_;
}
else
{
lean_object* v_reuseFailAlloc_3884_; 
v_reuseFailAlloc_3884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3884_, 0, v_a_3877_);
v___x_3882_ = v_reuseFailAlloc_3884_;
goto v_reusejp_3881_;
}
v_reusejp_3881_:
{
lean_object* v___x_3883_; 
v___x_3883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3883_, 0, v___x_3882_);
return v___x_3883_;
}
}
}
else
{
lean_object* v_a_3886_; lean_object* v___f_3887_; lean_object* v___x_3888_; lean_object* v___f_3889_; lean_object* v___x_3890_; uint8_t v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; 
v_a_3886_ = lean_ctor_get(v_x_3875_, 0);
lean_inc_n(v_a_3886_, 2);
lean_dec_ref_known(v_x_3875_, 1);
v___f_3887_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_3887_, 0, v_a_3886_);
lean_inc(v_socket_3863_);
lean_inc_ref(v_config_3861_);
v___x_3888_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3888_, 0, v_handler_3860_);
lean_ctor_set(v___x_3888_, 1, v_config_3861_);
lean_ctor_set(v___x_3888_, 2, v_extensions_3862_);
lean_ctor_set(v___x_3888_, 3, v_socket_3863_);
lean_ctor_set(v___x_3888_, 4, v_a_3886_);
lean_ctor_set(v___x_3888_, 5, v_serverContext_3864_);
lean_ctor_set(v___x_3888_, 6, v_connectionContext_3865_);
lean_ctor_set(v___x_3888_, 7, v_wd_3866_);
v___f_3889_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12___boxed), 14, 12);
lean_closure_set(v___f_3889_, 0, v_inst_3867_);
lean_closure_set(v___f_3889_, 1, v_machine_3868_);
lean_closure_set(v___f_3889_, 2, v_config_3861_);
lean_closure_set(v___f_3889_, 3, v_h_3869_);
lean_closure_set(v___f_3889_, 4, v_responseBodyInstance_3870_);
lean_closure_set(v___f_3889_, 5, v___x_3888_);
lean_closure_set(v___f_3889_, 6, v___f_3871_);
lean_closure_set(v___f_3889_, 7, v___f_3887_);
lean_closure_set(v___f_3889_, 8, v_socket_3863_);
lean_closure_set(v___f_3889_, 9, v___f_3872_);
lean_closure_set(v___f_3889_, 10, v___f_3873_);
lean_closure_set(v___f_3889_, 11, v___x_3874_);
v___x_3890_ = lean_unsigned_to_nat(0u);
v___x_3891_ = 0;
v___x_3892_ = l_Std_Http_Body_mkStream();
v___x_3893_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3890_, v___x_3891_, v___x_3892_, v___f_3889_);
return v___x_3893_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13___boxed(lean_object** _args){
lean_object* v_handler_3894_ = _args[0];
lean_object* v_config_3895_ = _args[1];
lean_object* v_extensions_3896_ = _args[2];
lean_object* v_socket_3897_ = _args[3];
lean_object* v_serverContext_3898_ = _args[4];
lean_object* v_connectionContext_3899_ = _args[5];
lean_object* v_wd_3900_ = _args[6];
lean_object* v_inst_3901_ = _args[7];
lean_object* v_machine_3902_ = _args[8];
lean_object* v_h_3903_ = _args[9];
lean_object* v_responseBodyInstance_3904_ = _args[10];
lean_object* v___f_3905_ = _args[11];
lean_object* v___f_3906_ = _args[12];
lean_object* v___f_3907_ = _args[13];
lean_object* v___x_3908_ = _args[14];
lean_object* v_x_3909_ = _args[15];
lean_object* v___y_3910_ = _args[16];
_start:
{
lean_object* v_res_3911_; 
v_res_3911_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13(v_handler_3894_, v_config_3895_, v_extensions_3896_, v_socket_3897_, v_serverContext_3898_, v_connectionContext_3899_, v_wd_3900_, v_inst_3901_, v_machine_3902_, v_h_3903_, v_responseBodyInstance_3904_, v___f_3905_, v___f_3906_, v___f_3907_, v___x_3908_, v_x_3909_);
return v_res_3911_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(lean_object* v_inst_3915_, lean_object* v_h_3916_, lean_object* v_connection_3917_, lean_object* v_config_3918_, lean_object* v_serverContext_3919_, lean_object* v_connectionContext_3920_, lean_object* v_wd_3921_, lean_object* v_handler_3922_){
_start:
{
lean_object* v_responseBodyInstance_3924_; lean_object* v_socket_3925_; lean_object* v_machine_3926_; lean_object* v_extensions_3927_; lean_object* v_writeTimeout_3928_; lean_object* v___f_3929_; lean_object* v___f_3930_; lean_object* v___f_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___f_3934_; lean_object* v___x_3935_; uint8_t v___x_3936_; lean_object* v_val_3938_; lean_object* v___x_3941_; 
v_responseBodyInstance_3924_ = lean_ctor_get(v_h_3916_, 0);
lean_inc_ref(v_responseBodyInstance_3924_);
v_socket_3925_ = lean_ctor_get(v_connection_3917_, 0);
lean_inc_n(v_socket_3925_, 2);
v_machine_3926_ = lean_ctor_get(v_connection_3917_, 1);
lean_inc_ref(v_machine_3926_);
v_extensions_3927_ = lean_ctor_get(v_connection_3917_, 2);
lean_inc(v_extensions_3927_);
lean_dec_ref(v_connection_3917_);
v_writeTimeout_3928_ = lean_ctor_get(v_config_3918_, 7);
v___f_3929_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__0));
v___f_3930_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__1));
v___f_3931_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__2));
v___x_3932_ = l_Int_toNat(v_writeTimeout_3928_);
v___x_3933_ = lean_box(0);
v___f_3934_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13___boxed), 17, 15);
lean_closure_set(v___f_3934_, 0, v_handler_3922_);
lean_closure_set(v___f_3934_, 1, v_config_3918_);
lean_closure_set(v___f_3934_, 2, v_extensions_3927_);
lean_closure_set(v___f_3934_, 3, v_socket_3925_);
lean_closure_set(v___f_3934_, 4, v_serverContext_3919_);
lean_closure_set(v___f_3934_, 5, v_connectionContext_3920_);
lean_closure_set(v___f_3934_, 6, v_wd_3921_);
lean_closure_set(v___f_3934_, 7, v_inst_3915_);
lean_closure_set(v___f_3934_, 8, v_machine_3926_);
lean_closure_set(v___f_3934_, 9, v_h_3916_);
lean_closure_set(v___f_3934_, 10, v_responseBodyInstance_3924_);
lean_closure_set(v___f_3934_, 11, v___f_3931_);
lean_closure_set(v___f_3934_, 12, v___f_3930_);
lean_closure_set(v___f_3934_, 13, v___f_3929_);
lean_closure_set(v___f_3934_, 14, v___x_3933_);
v___x_3935_ = lean_unsigned_to_nat(0u);
v___x_3936_ = 0;
v___x_3941_ = l_Std_Http_Internal_Outbox_new___redArg(v_socket_3925_, v___x_3932_, v___x_3933_);
if (lean_ptr_tag(v___x_3941_) == 0)
{
lean_object* v_a_3942_; lean_object* v___x_3944_; uint8_t v_isShared_3945_; uint8_t v_isSharedCheck_3949_; 
v_a_3942_ = lean_ctor_get(v___x_3941_, 0);
v_isSharedCheck_3949_ = !lean_is_exclusive(v___x_3941_);
if (v_isSharedCheck_3949_ == 0)
{
v___x_3944_ = v___x_3941_;
v_isShared_3945_ = v_isSharedCheck_3949_;
goto v_resetjp_3943_;
}
else
{
lean_inc(v_a_3942_);
lean_dec(v___x_3941_);
v___x_3944_ = lean_box(0);
v_isShared_3945_ = v_isSharedCheck_3949_;
goto v_resetjp_3943_;
}
v_resetjp_3943_:
{
lean_object* v___x_3947_; 
if (v_isShared_3945_ == 0)
{
lean_ctor_set_tag(v___x_3944_, 1);
v___x_3947_ = v___x_3944_;
goto v_reusejp_3946_;
}
else
{
lean_object* v_reuseFailAlloc_3948_; 
v_reuseFailAlloc_3948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3948_, 0, v_a_3942_);
v___x_3947_ = v_reuseFailAlloc_3948_;
goto v_reusejp_3946_;
}
v_reusejp_3946_:
{
v_val_3938_ = v___x_3947_;
goto v___jp_3937_;
}
}
}
else
{
lean_object* v_a_3950_; lean_object* v___x_3952_; uint8_t v_isShared_3953_; uint8_t v_isSharedCheck_3957_; 
v_a_3950_ = lean_ctor_get(v___x_3941_, 0);
v_isSharedCheck_3957_ = !lean_is_exclusive(v___x_3941_);
if (v_isSharedCheck_3957_ == 0)
{
v___x_3952_ = v___x_3941_;
v_isShared_3953_ = v_isSharedCheck_3957_;
goto v_resetjp_3951_;
}
else
{
lean_inc(v_a_3950_);
lean_dec(v___x_3941_);
v___x_3952_ = lean_box(0);
v_isShared_3953_ = v_isSharedCheck_3957_;
goto v_resetjp_3951_;
}
v_resetjp_3951_:
{
lean_object* v___x_3955_; 
if (v_isShared_3953_ == 0)
{
lean_ctor_set_tag(v___x_3952_, 0);
v___x_3955_ = v___x_3952_;
goto v_reusejp_3954_;
}
else
{
lean_object* v_reuseFailAlloc_3956_; 
v_reuseFailAlloc_3956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3956_, 0, v_a_3950_);
v___x_3955_ = v_reuseFailAlloc_3956_;
goto v_reusejp_3954_;
}
v_reusejp_3954_:
{
v_val_3938_ = v___x_3955_;
goto v___jp_3937_;
}
}
}
v___jp_3937_:
{
lean_object* v___x_3939_; lean_object* v___x_3940_; 
v___x_3939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3939_, 0, v_val_3938_);
v___x_3940_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3935_, v___x_3936_, v___x_3939_, v___f_3934_);
return v___x_3940_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___boxed(lean_object* v_inst_3958_, lean_object* v_h_3959_, lean_object* v_connection_3960_, lean_object* v_config_3961_, lean_object* v_serverContext_3962_, lean_object* v_connectionContext_3963_, lean_object* v_wd_3964_, lean_object* v_handler_3965_, lean_object* v_a_3966_){
_start:
{
lean_object* v_res_3967_; 
v_res_3967_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(v_inst_3958_, v_h_3959_, v_connection_3960_, v_config_3961_, v_serverContext_3962_, v_connectionContext_3963_, v_wd_3964_, v_handler_3965_);
return v_res_3967_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run(lean_object* v_00_u03b1_3968_, lean_object* v_00_u03c3_3969_, lean_object* v_inst_3970_, lean_object* v_h_3971_, lean_object* v_connection_3972_, lean_object* v_config_3973_, lean_object* v_serverContext_3974_, lean_object* v_connectionContext_3975_, lean_object* v_wd_3976_, lean_object* v_handler_3977_){
_start:
{
lean_object* v___x_3979_; 
v___x_3979_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(v_inst_3970_, v_h_3971_, v_connection_3972_, v_config_3973_, v_serverContext_3974_, v_connectionContext_3975_, v_wd_3976_, v_handler_3977_);
return v___x_3979_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___boxed(lean_object* v_00_u03b1_3980_, lean_object* v_00_u03c3_3981_, lean_object* v_inst_3982_, lean_object* v_h_3983_, lean_object* v_connection_3984_, lean_object* v_config_3985_, lean_object* v_serverContext_3986_, lean_object* v_connectionContext_3987_, lean_object* v_wd_3988_, lean_object* v_handler_3989_, lean_object* v_a_3990_){
_start:
{
lean_object* v_res_3991_; 
v_res_3991_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run(v_00_u03b1_3980_, v_00_u03c3_3981_, v_inst_3982_, v_h_3983_, v_connection_3984_, v_config_3985_, v_serverContext_3986_, v_connectionContext_3987_, v_wd_3988_, v_handler_3989_);
return v_res_3991_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0(lean_object* v_x_3992_){
_start:
{
lean_object* v_fst_3993_; 
v_fst_3993_ = lean_ctor_get(v_x_3992_, 0);
lean_inc(v_fst_3993_);
return v_fst_3993_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0___boxed(lean_object* v_x_3994_){
_start:
{
lean_object* v_res_3995_; 
v_res_3995_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0(v_x_3994_);
lean_dec_ref(v_x_3994_);
return v_res_3995_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1(lean_object* v_a_3996_, lean_object* v___x_3997_, lean_object* v_x_3998_){
_start:
{
lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; 
v___x_4000_ = l_Std_CancellationContext_cancel(v_a_3996_, v___x_3997_);
v___x_4001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4001_, 0, v___x_4000_);
v___x_4002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4002_, 0, v___x_4001_);
return v___x_4002_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1___boxed(lean_object* v_a_4003_, lean_object* v___x_4004_, lean_object* v_x_4005_, lean_object* v___y_4006_){
_start:
{
lean_object* v_res_4007_; 
v_res_4007_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1(v_a_4003_, v___x_4004_, v_x_4005_);
lean_dec(v_x_4005_);
return v_res_4007_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2(lean_object* v_inst_4008_, lean_object* v_inst_4009_, lean_object* v_connection_4010_, lean_object* v_config_4011_, lean_object* v_serverContext_4012_, lean_object* v_a_4013_, lean_object* v_handler_4014_, lean_object* v___f_4015_, lean_object* v_x_4016_){
_start:
{
if (lean_ptr_tag(v_x_4016_) == 0)
{
lean_object* v_a_4018_; lean_object* v___x_4020_; uint8_t v_isShared_4021_; uint8_t v_isSharedCheck_4026_; 
lean_dec_ref(v___f_4015_);
lean_dec(v_handler_4014_);
lean_dec_ref(v_a_4013_);
lean_dec_ref(v_serverContext_4012_);
lean_dec_ref(v_config_4011_);
lean_dec_ref(v_connection_4010_);
lean_dec_ref(v_inst_4009_);
lean_dec_ref(v_inst_4008_);
v_a_4018_ = lean_ctor_get(v_x_4016_, 0);
v_isSharedCheck_4026_ = !lean_is_exclusive(v_x_4016_);
if (v_isSharedCheck_4026_ == 0)
{
v___x_4020_ = v_x_4016_;
v_isShared_4021_ = v_isSharedCheck_4026_;
goto v_resetjp_4019_;
}
else
{
lean_inc(v_a_4018_);
lean_dec(v_x_4016_);
v___x_4020_ = lean_box(0);
v_isShared_4021_ = v_isSharedCheck_4026_;
goto v_resetjp_4019_;
}
v_resetjp_4019_:
{
lean_object* v___x_4023_; 
if (v_isShared_4021_ == 0)
{
v___x_4023_ = v___x_4020_;
goto v_reusejp_4022_;
}
else
{
lean_object* v_reuseFailAlloc_4025_; 
v_reuseFailAlloc_4025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4025_, 0, v_a_4018_);
v___x_4023_ = v_reuseFailAlloc_4025_;
goto v_reusejp_4022_;
}
v_reusejp_4022_:
{
lean_object* v___x_4024_; 
v___x_4024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4024_, 0, v___x_4023_);
return v___x_4024_;
}
}
}
else
{
lean_object* v_a_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___f_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; uint8_t v___x_4033_; lean_object* v___x_4034_; lean_object* v___y_4036_; 
v_a_4027_ = lean_ctor_get(v_x_4016_, 0);
lean_inc(v_a_4027_);
lean_dec_ref_known(v_x_4016_, 1);
lean_inc_ref(v_a_4013_);
v___x_4028_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___boxed), 11, 10);
lean_closure_set(v___x_4028_, 0, lean_box(0));
lean_closure_set(v___x_4028_, 1, lean_box(0));
lean_closure_set(v___x_4028_, 2, v_inst_4008_);
lean_closure_set(v___x_4028_, 3, v_inst_4009_);
lean_closure_set(v___x_4028_, 4, v_connection_4010_);
lean_closure_set(v___x_4028_, 5, v_config_4011_);
lean_closure_set(v___x_4028_, 6, v_serverContext_4012_);
lean_closure_set(v___x_4028_, 7, v_a_4013_);
lean_closure_set(v___x_4028_, 8, v_a_4027_);
lean_closure_set(v___x_4028_, 9, v_handler_4014_);
v___x_4029_ = lean_box(2);
v___f_4030_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4030_, 0, v_a_4013_);
lean_closure_set(v___f_4030_, 1, v___x_4029_);
v___x_4031_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_4031_, 0, lean_box(0));
lean_closure_set(v___x_4031_, 1, lean_box(0));
lean_closure_set(v___x_4031_, 2, lean_box(0));
lean_closure_set(v___x_4031_, 3, v___f_4015_);
v___x_4032_ = lean_unsigned_to_nat(0u);
v___x_4033_ = 0;
v___x_4034_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_4028_, v___f_4030_, v___x_4032_, v___x_4033_);
if (lean_ptr_tag(v___x_4034_) == 0)
{
lean_object* v_a_4038_; 
lean_dec_ref(v___x_4031_);
v_a_4038_ = lean_ctor_get(v___x_4034_, 0);
lean_inc(v_a_4038_);
lean_dec_ref_known(v___x_4034_, 1);
if (lean_obj_tag(v_a_4038_) == 0)
{
lean_object* v_a_4039_; lean_object* v___x_4041_; uint8_t v_isShared_4042_; uint8_t v_isSharedCheck_4046_; 
v_a_4039_ = lean_ctor_get(v_a_4038_, 0);
v_isSharedCheck_4046_ = !lean_is_exclusive(v_a_4038_);
if (v_isSharedCheck_4046_ == 0)
{
v___x_4041_ = v_a_4038_;
v_isShared_4042_ = v_isSharedCheck_4046_;
goto v_resetjp_4040_;
}
else
{
lean_inc(v_a_4039_);
lean_dec(v_a_4038_);
v___x_4041_ = lean_box(0);
v_isShared_4042_ = v_isSharedCheck_4046_;
goto v_resetjp_4040_;
}
v_resetjp_4040_:
{
lean_object* v___x_4044_; 
if (v_isShared_4042_ == 0)
{
v___x_4044_ = v___x_4041_;
goto v_reusejp_4043_;
}
else
{
lean_object* v_reuseFailAlloc_4045_; 
v_reuseFailAlloc_4045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4045_, 0, v_a_4039_);
v___x_4044_ = v_reuseFailAlloc_4045_;
goto v_reusejp_4043_;
}
v_reusejp_4043_:
{
v___y_4036_ = v___x_4044_;
goto v___jp_4035_;
}
}
}
else
{
lean_object* v_a_4047_; lean_object* v___x_4049_; uint8_t v_isShared_4050_; uint8_t v_isSharedCheck_4055_; 
v_a_4047_ = lean_ctor_get(v_a_4038_, 0);
v_isSharedCheck_4055_ = !lean_is_exclusive(v_a_4038_);
if (v_isSharedCheck_4055_ == 0)
{
v___x_4049_ = v_a_4038_;
v_isShared_4050_ = v_isSharedCheck_4055_;
goto v_resetjp_4048_;
}
else
{
lean_inc(v_a_4047_);
lean_dec(v_a_4038_);
v___x_4049_ = lean_box(0);
v_isShared_4050_ = v_isSharedCheck_4055_;
goto v_resetjp_4048_;
}
v_resetjp_4048_:
{
lean_object* v_fst_4051_; lean_object* v___x_4053_; 
v_fst_4051_ = lean_ctor_get(v_a_4047_, 0);
lean_inc(v_fst_4051_);
lean_dec(v_a_4047_);
if (v_isShared_4050_ == 0)
{
lean_ctor_set(v___x_4049_, 0, v_fst_4051_);
v___x_4053_ = v___x_4049_;
goto v_reusejp_4052_;
}
else
{
lean_object* v_reuseFailAlloc_4054_; 
v_reuseFailAlloc_4054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4054_, 0, v_fst_4051_);
v___x_4053_ = v_reuseFailAlloc_4054_;
goto v_reusejp_4052_;
}
v_reusejp_4052_:
{
v___y_4036_ = v___x_4053_;
goto v___jp_4035_;
}
}
}
}
else
{
lean_object* v_a_4056_; lean_object* v___x_4058_; uint8_t v_isShared_4059_; uint8_t v_isSharedCheck_4064_; 
v_a_4056_ = lean_ctor_get(v___x_4034_, 0);
v_isSharedCheck_4064_ = !lean_is_exclusive(v___x_4034_);
if (v_isSharedCheck_4064_ == 0)
{
v___x_4058_ = v___x_4034_;
v_isShared_4059_ = v_isSharedCheck_4064_;
goto v_resetjp_4057_;
}
else
{
lean_inc(v_a_4056_);
lean_dec(v___x_4034_);
v___x_4058_ = lean_box(0);
v_isShared_4059_ = v_isSharedCheck_4064_;
goto v_resetjp_4057_;
}
v_resetjp_4057_:
{
lean_object* v___x_4060_; lean_object* v___x_4062_; 
v___x_4060_ = lean_task_map(v___x_4031_, v_a_4056_, v___x_4032_, v___x_4033_);
if (v_isShared_4059_ == 0)
{
lean_ctor_set(v___x_4058_, 0, v___x_4060_);
v___x_4062_ = v___x_4058_;
goto v_reusejp_4061_;
}
else
{
lean_object* v_reuseFailAlloc_4063_; 
v_reuseFailAlloc_4063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4063_, 0, v___x_4060_);
v___x_4062_ = v_reuseFailAlloc_4063_;
goto v_reusejp_4061_;
}
v_reusejp_4061_:
{
return v___x_4062_;
}
}
}
v___jp_4035_:
{
lean_object* v___x_4037_; 
v___x_4037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4037_, 0, v___y_4036_);
return v___x_4037_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2___boxed(lean_object* v_inst_4065_, lean_object* v_inst_4066_, lean_object* v_connection_4067_, lean_object* v_config_4068_, lean_object* v_serverContext_4069_, lean_object* v_a_4070_, lean_object* v_handler_4071_, lean_object* v___f_4072_, lean_object* v_x_4073_, lean_object* v___y_4074_){
_start:
{
lean_object* v_res_4075_; 
v_res_4075_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2(v_inst_4065_, v_inst_4066_, v_connection_4067_, v_config_4068_, v_serverContext_4069_, v_a_4070_, v_handler_4071_, v___f_4072_, v_x_4073_);
return v_res_4075_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3(lean_object* v_inst_4076_, lean_object* v_inst_4077_, lean_object* v_connection_4078_, lean_object* v_config_4079_, lean_object* v_serverContext_4080_, lean_object* v_handler_4081_, lean_object* v___f_4082_, lean_object* v_x_4083_){
_start:
{
if (lean_ptr_tag(v_x_4083_) == 0)
{
lean_object* v_a_4085_; lean_object* v___x_4087_; uint8_t v_isShared_4088_; uint8_t v_isSharedCheck_4093_; 
lean_dec_ref(v___f_4082_);
lean_dec(v_handler_4081_);
lean_dec_ref(v_serverContext_4080_);
lean_dec_ref(v_config_4079_);
lean_dec_ref(v_connection_4078_);
lean_dec_ref(v_inst_4077_);
lean_dec_ref(v_inst_4076_);
v_a_4085_ = lean_ctor_get(v_x_4083_, 0);
v_isSharedCheck_4093_ = !lean_is_exclusive(v_x_4083_);
if (v_isSharedCheck_4093_ == 0)
{
v___x_4087_ = v_x_4083_;
v_isShared_4088_ = v_isSharedCheck_4093_;
goto v_resetjp_4086_;
}
else
{
lean_inc(v_a_4085_);
lean_dec(v_x_4083_);
v___x_4087_ = lean_box(0);
v_isShared_4088_ = v_isSharedCheck_4093_;
goto v_resetjp_4086_;
}
v_resetjp_4086_:
{
lean_object* v___x_4090_; 
if (v_isShared_4088_ == 0)
{
v___x_4090_ = v___x_4087_;
goto v_reusejp_4089_;
}
else
{
lean_object* v_reuseFailAlloc_4092_; 
v_reuseFailAlloc_4092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4092_, 0, v_a_4085_);
v___x_4090_ = v_reuseFailAlloc_4092_;
goto v_reusejp_4089_;
}
v_reusejp_4089_:
{
lean_object* v___x_4091_; 
v___x_4091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4091_, 0, v___x_4090_);
return v___x_4091_;
}
}
}
else
{
lean_object* v_a_4094_; lean_object* v___x_4096_; uint8_t v_isShared_4097_; uint8_t v_isSharedCheck_4114_; 
v_a_4094_ = lean_ctor_get(v_x_4083_, 0);
v_isSharedCheck_4114_ = !lean_is_exclusive(v_x_4083_);
if (v_isSharedCheck_4114_ == 0)
{
v___x_4096_ = v_x_4083_;
v_isShared_4097_ = v_isSharedCheck_4114_;
goto v_resetjp_4095_;
}
else
{
lean_inc(v_a_4094_);
lean_dec(v_x_4083_);
v___x_4096_ = lean_box(0);
v_isShared_4097_ = v_isSharedCheck_4114_;
goto v_resetjp_4095_;
}
v_resetjp_4095_:
{
lean_object* v___f_4098_; lean_object* v___x_4099_; uint8_t v___x_4100_; lean_object* v_val_4102_; lean_object* v___x_4105_; 
lean_inc(v_a_4094_);
v___f_4098_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2___boxed), 10, 8);
lean_closure_set(v___f_4098_, 0, v_inst_4076_);
lean_closure_set(v___f_4098_, 1, v_inst_4077_);
lean_closure_set(v___f_4098_, 2, v_connection_4078_);
lean_closure_set(v___f_4098_, 3, v_config_4079_);
lean_closure_set(v___f_4098_, 4, v_serverContext_4080_);
lean_closure_set(v___f_4098_, 5, v_a_4094_);
lean_closure_set(v___f_4098_, 6, v_handler_4081_);
lean_closure_set(v___f_4098_, 7, v___f_4082_);
v___x_4099_ = lean_unsigned_to_nat(0u);
v___x_4100_ = 0;
v___x_4105_ = l_Std_Async_Watchdog_new(v_a_4094_);
if (lean_ptr_tag(v___x_4105_) == 0)
{
lean_object* v_a_4106_; lean_object* v___x_4108_; 
v_a_4106_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4106_);
lean_dec_ref_known(v___x_4105_, 1);
if (v_isShared_4097_ == 0)
{
lean_ctor_set(v___x_4096_, 0, v_a_4106_);
v___x_4108_ = v___x_4096_;
goto v_reusejp_4107_;
}
else
{
lean_object* v_reuseFailAlloc_4109_; 
v_reuseFailAlloc_4109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4109_, 0, v_a_4106_);
v___x_4108_ = v_reuseFailAlloc_4109_;
goto v_reusejp_4107_;
}
v_reusejp_4107_:
{
v_val_4102_ = v___x_4108_;
goto v___jp_4101_;
}
}
else
{
lean_object* v_a_4110_; lean_object* v___x_4112_; 
v_a_4110_ = lean_ctor_get(v___x_4105_, 0);
lean_inc(v_a_4110_);
lean_dec_ref_known(v___x_4105_, 1);
if (v_isShared_4097_ == 0)
{
lean_ctor_set_tag(v___x_4096_, 0);
lean_ctor_set(v___x_4096_, 0, v_a_4110_);
v___x_4112_ = v___x_4096_;
goto v_reusejp_4111_;
}
else
{
lean_object* v_reuseFailAlloc_4113_; 
v_reuseFailAlloc_4113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4113_, 0, v_a_4110_);
v___x_4112_ = v_reuseFailAlloc_4113_;
goto v_reusejp_4111_;
}
v_reusejp_4111_:
{
v_val_4102_ = v___x_4112_;
goto v___jp_4101_;
}
}
v___jp_4101_:
{
lean_object* v___x_4103_; lean_object* v___x_4104_; 
v___x_4103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4103_, 0, v_val_4102_);
v___x_4104_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4099_, v___x_4100_, v___x_4103_, v___f_4098_);
return v___x_4104_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3___boxed(lean_object* v_inst_4115_, lean_object* v_inst_4116_, lean_object* v_connection_4117_, lean_object* v_config_4118_, lean_object* v_serverContext_4119_, lean_object* v_handler_4120_, lean_object* v___f_4121_, lean_object* v_x_4122_, lean_object* v___y_4123_){
_start:
{
lean_object* v_res_4124_; 
v_res_4124_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3(v_inst_4115_, v_inst_4116_, v_connection_4117_, v_config_4118_, v_serverContext_4119_, v_handler_4120_, v___f_4121_, v_x_4122_);
return v_res_4124_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(lean_object* v_inst_4126_, lean_object* v_inst_4127_, lean_object* v_connection_4128_, lean_object* v_config_4129_, lean_object* v_serverContext_4130_, lean_object* v_handler_4131_){
_start:
{
lean_object* v___f_4133_; lean_object* v___f_4134_; lean_object* v___x_4135_; uint8_t v___x_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; 
v___f_4133_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___closed__0));
lean_inc_ref(v_serverContext_4130_);
v___f_4134_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3___boxed), 9, 7);
lean_closure_set(v___f_4134_, 0, v_inst_4126_);
lean_closure_set(v___f_4134_, 1, v_inst_4127_);
lean_closure_set(v___f_4134_, 2, v_connection_4128_);
lean_closure_set(v___f_4134_, 3, v_config_4129_);
lean_closure_set(v___f_4134_, 4, v_serverContext_4130_);
lean_closure_set(v___f_4134_, 5, v_handler_4131_);
lean_closure_set(v___f_4134_, 6, v___f_4133_);
v___x_4135_ = lean_unsigned_to_nat(0u);
v___x_4136_ = 0;
v___x_4137_ = l_Std_CancellationContext_fork(v_serverContext_4130_);
v___x_4138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4138_, 0, v___x_4137_);
v___x_4139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4139_, 0, v___x_4138_);
v___x_4140_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4135_, v___x_4136_, v___x_4139_, v___f_4134_);
return v___x_4140_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___boxed(lean_object* v_inst_4141_, lean_object* v_inst_4142_, lean_object* v_connection_4143_, lean_object* v_config_4144_, lean_object* v_serverContext_4145_, lean_object* v_handler_4146_, lean_object* v_a_4147_){
_start:
{
lean_object* v_res_4148_; 
v_res_4148_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(v_inst_4141_, v_inst_4142_, v_connection_4143_, v_config_4144_, v_serverContext_4145_, v_handler_4146_);
return v_res_4148_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle(lean_object* v_00_u03b1_4149_, lean_object* v_00_u03c3_4150_, lean_object* v_inst_4151_, lean_object* v_inst_4152_, lean_object* v_connection_4153_, lean_object* v_config_4154_, lean_object* v_serverContext_4155_, lean_object* v_handler_4156_){
_start:
{
lean_object* v___x_4158_; 
v___x_4158_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(v_inst_4151_, v_inst_4152_, v_connection_4153_, v_config_4154_, v_serverContext_4155_, v_handler_4156_);
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___boxed(lean_object* v_00_u03b1_4159_, lean_object* v_00_u03c3_4160_, lean_object* v_inst_4161_, lean_object* v_inst_4162_, lean_object* v_connection_4163_, lean_object* v_config_4164_, lean_object* v_serverContext_4165_, lean_object* v_handler_4166_, lean_object* v_a_4167_){
_start:
{
lean_object* v_res_4168_; 
v_res_4168_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle(v_00_u03b1_4159_, v_00_u03c3_4160_, v_inst_4161_, v_inst_4162_, v_connection_4163_, v_config_4164_, v_serverContext_4165_, v_handler_4166_);
return v_res_4168_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4171_; lean_object* v___x_4172_; 
v___x_4171_ = lean_unsigned_to_nat(4096u);
v___x_4172_ = lean_mk_empty_byte_array(v___x_4171_);
return v___x_4172_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4173_; lean_object* v___x_4174_; 
v___x_4173_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1);
v___x_4174_ = l_ByteArray_mkIterator(v___x_4173_);
return v___x_4174_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_4180_; lean_object* v___x_4181_; uint8_t v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; 
v___x_4180_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__3));
v___x_4181_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__0));
v___x_4182_ = 0;
v___x_4183_ = lean_unsigned_to_nat(0u);
v___x_4184_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2);
v___x_4185_ = lean_box(1);
v___x_4186_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v___x_4186_, 0, v___x_4185_);
lean_ctor_set(v___x_4186_, 1, v___x_4184_);
lean_ctor_set(v___x_4186_, 2, v___x_4183_);
lean_ctor_set(v___x_4186_, 3, v___x_4183_);
lean_ctor_set(v___x_4186_, 4, v___x_4183_);
lean_ctor_set(v___x_4186_, 5, v___x_4181_);
lean_ctor_set(v___x_4186_, 6, v___x_4180_);
lean_ctor_set_uint8(v___x_4186_, sizeof(void*)*7, v___x_4182_);
lean_ctor_set_uint8(v___x_4186_, sizeof(void*)*7 + 1, v___x_4182_);
return v___x_4186_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_4192_; lean_object* v___x_4193_; uint8_t v___x_4194_; uint8_t v___x_4195_; lean_object* v___x_4196_; 
v___x_4192_ = l_Std_Http_Headers_empty;
v___x_4193_ = lean_box(3);
v___x_4194_ = 1;
v___x_4195_ = 8;
v___x_4196_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_4196_, 0, v___x_4193_);
lean_ctor_set(v___x_4196_, 1, v___x_4192_);
lean_ctor_set_uint8(v___x_4196_, sizeof(void*)*2, v___x_4195_);
lean_ctor_set_uint8(v___x_4196_, sizeof(void*)*2 + 1, v___x_4194_);
return v___x_4196_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_4204_; uint8_t v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; 
v___x_4204_ = l_Std_Http_Headers_empty;
v___x_4205_ = 1;
v___x_4206_ = lean_box(4);
v___x_4207_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_4207_, 0, v___x_4206_);
lean_ctor_set(v___x_4207_, 1, v___x_4204_);
lean_ctor_set_uint8(v___x_4207_, sizeof(void*)*2, v___x_4205_);
return v___x_4207_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0(lean_object* v_config_4208_, lean_object* v_client_4209_, lean_object* v_extensions_4210_, lean_object* v_inst_4211_, lean_object* v_inst_4212_, lean_object* v_handler_4213_, lean_object* v_x_4214_){
_start:
{
if (lean_ptr_tag(v_x_4214_) == 0)
{
lean_object* v_a_4216_; lean_object* v___x_4218_; uint8_t v_isShared_4219_; uint8_t v_isSharedCheck_4224_; 
lean_dec(v_handler_4213_);
lean_dec_ref(v_inst_4212_);
lean_dec_ref(v_inst_4211_);
lean_dec(v_extensions_4210_);
lean_dec(v_client_4209_);
lean_dec_ref(v_config_4208_);
v_a_4216_ = lean_ctor_get(v_x_4214_, 0);
v_isSharedCheck_4224_ = !lean_is_exclusive(v_x_4214_);
if (v_isSharedCheck_4224_ == 0)
{
v___x_4218_ = v_x_4214_;
v_isShared_4219_ = v_isSharedCheck_4224_;
goto v_resetjp_4217_;
}
else
{
lean_inc(v_a_4216_);
lean_dec(v_x_4214_);
v___x_4218_ = lean_box(0);
v_isShared_4219_ = v_isSharedCheck_4224_;
goto v_resetjp_4217_;
}
v_resetjp_4217_:
{
lean_object* v___x_4221_; 
if (v_isShared_4219_ == 0)
{
v___x_4221_ = v___x_4218_;
goto v_reusejp_4220_;
}
else
{
lean_object* v_reuseFailAlloc_4223_; 
v_reuseFailAlloc_4223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4223_, 0, v_a_4216_);
v___x_4221_ = v_reuseFailAlloc_4223_;
goto v_reusejp_4220_;
}
v_reusejp_4220_:
{
lean_object* v___x_4222_; 
v___x_4222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4222_, 0, v___x_4221_);
return v___x_4222_;
}
}
}
else
{
lean_object* v_a_4225_; lean_object* v___x_4226_; uint8_t v___x_4227_; lean_object* v___x_4228_; lean_object* v___x_4229_; uint8_t v_enableKeepAlive_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; 
v_a_4225_ = lean_ctor_get(v_x_4214_, 0);
lean_inc(v_a_4225_);
lean_dec_ref_known(v_x_4214_, 1);
v___x_4226_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__0));
v___x_4227_ = 0;
v___x_4228_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4);
v___x_4229_ = l_Std_Http_Config_toH1Config(v_config_4208_);
v_enableKeepAlive_4230_ = lean_ctor_get_uint8(v___x_4229_, sizeof(void*)*22);
v___x_4231_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7);
v___x_4232_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__8));
v___x_4233_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9);
v___x_4234_ = lean_box(0);
v___x_4235_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_4235_, 0, v___x_4228_);
lean_ctor_set(v___x_4235_, 1, v___x_4232_);
lean_ctor_set(v___x_4235_, 2, v___x_4229_);
lean_ctor_set(v___x_4235_, 3, v___x_4231_);
lean_ctor_set(v___x_4235_, 4, v___x_4233_);
lean_ctor_set(v___x_4235_, 5, v___x_4226_);
lean_ctor_set(v___x_4235_, 6, v___x_4234_);
lean_ctor_set(v___x_4235_, 7, v___x_4234_);
lean_ctor_set_uint8(v___x_4235_, sizeof(void*)*8, v_enableKeepAlive_4230_);
lean_ctor_set_uint8(v___x_4235_, sizeof(void*)*8 + 1, v___x_4227_);
v___x_4236_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4236_, 0, v_client_4209_);
lean_ctor_set(v___x_4236_, 1, v___x_4235_);
lean_ctor_set(v___x_4236_, 2, v_extensions_4210_);
v___x_4237_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(v_inst_4211_, v_inst_4212_, v___x_4236_, v_config_4208_, v_a_4225_, v_handler_4213_);
return v___x_4237_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___boxed(lean_object* v_config_4238_, lean_object* v_client_4239_, lean_object* v_extensions_4240_, lean_object* v_inst_4241_, lean_object* v_inst_4242_, lean_object* v_handler_4243_, lean_object* v_x_4244_, lean_object* v___y_4245_){
_start:
{
lean_object* v_res_4246_; 
v_res_4246_ = l_Std_Http_Server_serveConnection___redArg___lam__0(v_config_4238_, v_client_4239_, v_extensions_4240_, v_inst_4241_, v_inst_4242_, v_handler_4243_, v_x_4244_);
return v_res_4246_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg(lean_object* v_inst_4247_, lean_object* v_inst_4248_, lean_object* v_client_4249_, lean_object* v_handler_4250_, lean_object* v_config_4251_, lean_object* v_extensions_4252_, lean_object* v_a_4253_){
_start:
{
lean_object* v___f_4255_; lean_object* v___x_4256_; uint8_t v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; 
v___f_4255_ = lean_alloc_closure((void*)(l_Std_Http_Server_serveConnection___redArg___lam__0___boxed), 8, 6);
lean_closure_set(v___f_4255_, 0, v_config_4251_);
lean_closure_set(v___f_4255_, 1, v_client_4249_);
lean_closure_set(v___f_4255_, 2, v_extensions_4252_);
lean_closure_set(v___f_4255_, 3, v_inst_4247_);
lean_closure_set(v___f_4255_, 4, v_inst_4248_);
lean_closure_set(v___f_4255_, 5, v_handler_4250_);
v___x_4256_ = lean_unsigned_to_nat(0u);
v___x_4257_ = 0;
lean_inc_ref(v_a_4253_);
v___x_4258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4258_, 0, v_a_4253_);
v___x_4259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4259_, 0, v___x_4258_);
v___x_4260_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4256_, v___x_4257_, v___x_4259_, v___f_4255_);
return v___x_4260_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___boxed(lean_object* v_inst_4261_, lean_object* v_inst_4262_, lean_object* v_client_4263_, lean_object* v_handler_4264_, lean_object* v_config_4265_, lean_object* v_extensions_4266_, lean_object* v_a_4267_, lean_object* v_a_4268_){
_start:
{
lean_object* v_res_4269_; 
v_res_4269_ = l_Std_Http_Server_serveConnection___redArg(v_inst_4261_, v_inst_4262_, v_client_4263_, v_handler_4264_, v_config_4265_, v_extensions_4266_, v_a_4267_);
lean_dec_ref(v_a_4267_);
return v_res_4269_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection(lean_object* v_t_4270_, lean_object* v_00_u03c3_4271_, lean_object* v_inst_4272_, lean_object* v_inst_4273_, lean_object* v_client_4274_, lean_object* v_handler_4275_, lean_object* v_config_4276_, lean_object* v_extensions_4277_, lean_object* v_a_4278_){
_start:
{
lean_object* v___x_4280_; 
v___x_4280_ = l_Std_Http_Server_serveConnection___redArg(v_inst_4272_, v_inst_4273_, v_client_4274_, v_handler_4275_, v_config_4276_, v_extensions_4277_, v_a_4278_);
return v___x_4280_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___boxed(lean_object* v_t_4281_, lean_object* v_00_u03c3_4282_, lean_object* v_inst_4283_, lean_object* v_inst_4284_, lean_object* v_client_4285_, lean_object* v_handler_4286_, lean_object* v_config_4287_, lean_object* v_extensions_4288_, lean_object* v_a_4289_, lean_object* v_a_4290_){
_start:
{
lean_object* v_res_4291_; 
v_res_4291_ = l_Std_Http_Server_serveConnection(v_t_4281_, v_00_u03c3_4282_, v_inst_4283_, v_inst_4284_, v_client_4285_, v_handler_4286_, v_config_4287_, v_extensions_4288_, v_a_4289_);
lean_dec_ref(v_a_4289_);
return v_res_4291_;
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
