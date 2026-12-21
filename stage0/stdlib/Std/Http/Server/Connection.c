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
lean_object* l_Std_Http_Internal_Outbox_new___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(10) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__0_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__1_value)}};
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_const___boxed, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__0_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__0_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__8 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__8_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__7_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__10 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__10_value;
static lean_once_cell_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__19, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__12 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__12_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_comp, .m_arity = 6, .m_num_fixed = 5, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__3_value),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__12_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__13 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__13_value;
static const lean_closure_object l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_comp, .m_arity = 6, .m_num_fixed = 5, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__4_value),((lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__13_value)} };
static const lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__14 = (const lean_object*)&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__14_value;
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
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_addr_15_) == 0)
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
if (lean_obj_tag(v_x_110_) == 0)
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
lean_object* v_onFailure_122_; lean_object* v___f_123_; lean_object* v___x_124_; uint8_t v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v_onFailure_122_ = lean_ctor_get(v_inst_118_, 2);
lean_inc_ref(v_onFailure_122_);
lean_dec_ref(v_inst_118_);
v___f_123_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___closed__0));
v___x_124_ = lean_unsigned_to_nat(0u);
v___x_125_ = 0;
v___x_126_ = lean_apply_3(v_onFailure_122_, v_handler_119_, v_error_120_, lean_box(0));
v___x_127_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_124_, v___x_125_, v___x_126_, v___f_123_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___boxed(lean_object* v_inst_128_, lean_object* v_handler_129_, lean_object* v_error_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_128_, v_handler_129_, v_error_130_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure(lean_object* v_00_u03c3_133_, lean_object* v_inst_134_, lean_object* v_handler_135_, lean_object* v_error_136_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_134_, v_handler_135_, v_error_136_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___boxed(lean_object* v_00_u03c3_139_, lean_object* v_inst_140_, lean_object* v_handler_141_, lean_object* v_error_142_, lean_object* v_a_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure(v_00_u03c3_139_, v_inst_140_, v_handler_141_, v_error_142_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0(lean_object* v_inst_145_, lean_object* v_handler_146_, lean_object* v_x_147_){
_start:
{
if (lean_obj_tag(v_x_147_) == 0)
{
lean_object* v_a_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_157_; 
lean_dec(v_handler_146_);
lean_dec_ref(v_inst_145_);
v_a_149_ = lean_ctor_get(v_x_147_, 0);
v_isSharedCheck_157_ = !lean_is_exclusive(v_x_147_);
if (v_isSharedCheck_157_ == 0)
{
v___x_151_ = v_x_147_;
v_isShared_152_ = v_isSharedCheck_157_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_a_149_);
lean_dec(v_x_147_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_157_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___x_154_; 
if (v_isShared_152_ == 0)
{
v___x_154_ = v___x_151_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_a_149_);
v___x_154_ = v_reuseFailAlloc_156_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
lean_object* v___x_155_; 
v___x_155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
return v___x_155_;
}
}
}
else
{
lean_object* v_a_158_; 
v_a_158_ = lean_ctor_get(v_x_147_, 0);
lean_inc(v_a_158_);
lean_dec_ref_known(v_x_147_, 1);
if (lean_obj_tag(v_a_158_) == 1)
{
lean_object* v_val_159_; lean_object* v___x_160_; 
v_val_159_ = lean_ctor_get(v_a_158_, 0);
lean_inc(v_val_159_);
lean_dec_ref_known(v_a_158_, 1);
v___x_160_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_145_, v_handler_146_, v_val_159_);
return v___x_160_;
}
else
{
lean_object* v___x_161_; 
lean_dec(v_a_158_);
lean_dec(v_handler_146_);
lean_dec_ref(v_inst_145_);
v___x_161_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_161_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0___boxed(lean_object* v_inst_162_, lean_object* v_handler_163_, lean_object* v_x_164_, lean_object* v___y_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0(v_inst_162_, v_handler_163_, v_x_164_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(lean_object* v_inst_167_, lean_object* v_handler_168_, lean_object* v_outbox_169_){
_start:
{
lean_object* v___f_171_; lean_object* v___x_172_; uint8_t v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; 
v___f_171_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_171_, 0, v_inst_167_);
lean_closure_set(v___f_171_, 1, v_handler_168_);
v___x_172_ = lean_unsigned_to_nat(0u);
v___x_173_ = 0;
v___x_174_ = l_Std_Http_Internal_Outbox_takeError_x3f___redArg(v_outbox_169_);
v___x_175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
v___x_176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
v___x_177_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_172_, v___x_173_, v___x_176_, v___f_171_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg___boxed(lean_object* v_inst_178_, lean_object* v_handler_179_, lean_object* v_outbox_180_, lean_object* v_a_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(v_inst_178_, v_handler_179_, v_outbox_180_);
lean_dec_ref(v_outbox_180_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure(lean_object* v_00_u03c3_183_, lean_object* v_00_u03b1_184_, lean_object* v_inst_185_, lean_object* v_handler_186_, lean_object* v_outbox_187_){
_start:
{
lean_object* v___x_189_; 
v___x_189_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(v_inst_185_, v_handler_186_, v_outbox_187_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___boxed(lean_object* v_00_u03c3_190_, lean_object* v_00_u03b1_191_, lean_object* v_inst_192_, lean_object* v_handler_193_, lean_object* v_outbox_194_, lean_object* v_a_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure(v_00_u03c3_190_, v_00_u03b1_191_, v_inst_192_, v_handler_193_, v_outbox_194_);
lean_dec_ref(v_outbox_194_);
return v_res_196_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0(lean_object* v_x_197_, lean_object* v_x_198_){
_start:
{
if (lean_obj_tag(v_x_197_) == 0)
{
if (lean_obj_tag(v_x_198_) == 0)
{
uint8_t v___x_199_; 
v___x_199_ = 1;
return v___x_199_;
}
else
{
uint8_t v___x_200_; 
v___x_200_ = 0;
return v___x_200_;
}
}
else
{
if (lean_obj_tag(v_x_198_) == 0)
{
uint8_t v___x_201_; 
v___x_201_ = 0;
return v___x_201_;
}
else
{
lean_object* v_val_202_; lean_object* v_val_203_; uint8_t v___x_204_; 
v_val_202_ = lean_ctor_get(v_x_197_, 0);
v_val_203_ = lean_ctor_get(v_x_198_, 0);
v___x_204_ = l_Std_Http_Body_instBEqLength_beq(v_val_202_, v_val_203_);
return v___x_204_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0___boxed(lean_object* v_x_205_, lean_object* v_x_206_){
_start:
{
uint8_t v_res_207_; lean_object* v_r_208_; 
v_res_207_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0(v_x_205_, v_x_206_);
lean_dec(v_x_206_);
lean_dec(v_x_205_);
v_r_208_ = lean_box(v_res_207_);
return v_r_208_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__0(lean_object* v___y_209_){
_start:
{
if (lean_obj_tag(v___y_209_) == 0)
{
lean_object* v_a_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_217_; 
v_a_210_ = lean_ctor_get(v___y_209_, 0);
v_isSharedCheck_217_ = !lean_is_exclusive(v___y_209_);
if (v_isSharedCheck_217_ == 0)
{
v___x_212_ = v___y_209_;
v_isShared_213_ = v_isSharedCheck_217_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_a_210_);
lean_dec(v___y_209_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_217_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_215_; 
if (v_isShared_213_ == 0)
{
v___x_215_ = v___x_212_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v_a_210_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
else
{
lean_object* v_a_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_226_; 
v_a_218_ = lean_ctor_get(v___y_209_, 0);
v_isSharedCheck_226_ = !lean_is_exclusive(v___y_209_);
if (v_isSharedCheck_226_ == 0)
{
v___x_220_ = v___y_209_;
v_isShared_221_ = v_isSharedCheck_226_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_a_218_);
lean_dec(v___y_209_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_226_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v_fst_222_; lean_object* v___x_224_; 
v_fst_222_ = lean_ctor_get(v_a_218_, 0);
lean_inc(v_fst_222_);
lean_dec(v_a_218_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 0, v_fst_222_);
v___x_224_ = v___x_220_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_fst_222_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1(lean_object* v_mutex_227_, lean_object* v_x_228_){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_230_ = lean_io_basemutex_unlock(v_mutex_227_);
v___x_231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
v___x_232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_232_, 0, v___x_231_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1___boxed(lean_object* v_mutex_233_, lean_object* v_x_234_, lean_object* v___y_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1(v_mutex_233_, v_x_234_);
lean_dec(v_x_234_);
lean_dec(v_mutex_233_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2(lean_object* v_k_237_, lean_object* v_ref_238_, lean_object* v_x_239_){
_start:
{
if (lean_obj_tag(v_x_239_) == 0)
{
lean_object* v_a_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_249_; 
lean_dec(v_ref_238_);
lean_dec_ref(v_k_237_);
v_a_241_ = lean_ctor_get(v_x_239_, 0);
v_isSharedCheck_249_ = !lean_is_exclusive(v_x_239_);
if (v_isSharedCheck_249_ == 0)
{
v___x_243_ = v_x_239_;
v_isShared_244_ = v_isSharedCheck_249_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_a_241_);
lean_dec(v_x_239_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_249_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v___x_246_; 
if (v_isShared_244_ == 0)
{
v___x_246_ = v___x_243_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v_a_241_);
v___x_246_ = v_reuseFailAlloc_248_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_247_; 
v___x_247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
return v___x_247_;
}
}
}
else
{
lean_object* v___x_250_; 
lean_dec_ref_known(v_x_239_, 1);
v___x_250_ = lean_apply_2(v_k_237_, v_ref_238_, lean_box(0));
return v___x_250_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2___boxed(lean_object* v_k_251_, lean_object* v_ref_252_, lean_object* v_x_253_, lean_object* v___y_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2(v_k_251_, v_ref_252_, v_x_253_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3(lean_object* v_mutex_256_, lean_object* v___f_257_){
_start:
{
lean_object* v___x_259_; uint8_t v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_259_ = lean_unsigned_to_nat(0u);
v___x_260_ = 0;
v___x_261_ = lean_io_basemutex_lock(v_mutex_256_);
v___x_262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_262_, 0, v___x_261_);
v___x_263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_263_, 0, v___x_262_);
v___x_264_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_259_, v___x_260_, v___x_263_, v___f_257_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3___boxed(lean_object* v_mutex_265_, lean_object* v___f_266_, lean_object* v___y_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3(v_mutex_265_, v___f_266_);
lean_dec(v_mutex_265_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(lean_object* v_mutex_270_, lean_object* v_k_271_){
_start:
{
lean_object* v_ref_273_; lean_object* v_mutex_274_; lean_object* v___f_275_; lean_object* v___f_276_; lean_object* v___f_277_; lean_object* v___f_278_; lean_object* v___x_279_; uint8_t v___x_280_; lean_object* v___x_281_; lean_object* v___y_283_; 
v_ref_273_ = lean_ctor_get(v_mutex_270_, 0);
lean_inc(v_ref_273_);
v_mutex_274_ = lean_ctor_get(v_mutex_270_, 1);
lean_inc_n(v_mutex_274_, 2);
lean_dec_ref(v_mutex_270_);
v___f_275_ = ((lean_object*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___closed__0));
v___f_276_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_276_, 0, v_mutex_274_);
v___f_277_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_277_, 0, v_k_271_);
lean_closure_set(v___f_277_, 1, v_ref_273_);
v___f_278_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_278_, 0, v_mutex_274_);
lean_closure_set(v___f_278_, 1, v___f_277_);
v___x_279_ = lean_unsigned_to_nat(0u);
v___x_280_ = 0;
v___x_281_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_278_, v___f_276_, v___x_279_, v___x_280_);
if (lean_obj_tag(v___x_281_) == 0)
{
lean_object* v_a_285_; 
v_a_285_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_a_285_);
lean_dec_ref_known(v___x_281_, 1);
if (lean_obj_tag(v_a_285_) == 0)
{
lean_object* v_a_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_293_; 
v_a_286_ = lean_ctor_get(v_a_285_, 0);
v_isSharedCheck_293_ = !lean_is_exclusive(v_a_285_);
if (v_isSharedCheck_293_ == 0)
{
v___x_288_ = v_a_285_;
v_isShared_289_ = v_isSharedCheck_293_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_a_286_);
lean_dec(v_a_285_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_293_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_291_; 
if (v_isShared_289_ == 0)
{
v___x_291_ = v___x_288_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v_a_286_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
v___y_283_ = v___x_291_;
goto v___jp_282_;
}
}
}
else
{
lean_object* v_a_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_302_; 
v_a_294_ = lean_ctor_get(v_a_285_, 0);
v_isSharedCheck_302_ = !lean_is_exclusive(v_a_285_);
if (v_isSharedCheck_302_ == 0)
{
v___x_296_ = v_a_285_;
v_isShared_297_ = v_isSharedCheck_302_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_a_294_);
lean_dec(v_a_285_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_302_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v_fst_298_; lean_object* v___x_300_; 
v_fst_298_ = lean_ctor_get(v_a_294_, 0);
lean_inc(v_fst_298_);
lean_dec(v_a_294_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 0, v_fst_298_);
v___x_300_ = v___x_296_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v_fst_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
v___y_283_ = v___x_300_;
goto v___jp_282_;
}
}
}
}
else
{
lean_object* v_a_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_311_; 
v_a_303_ = lean_ctor_get(v___x_281_, 0);
v_isSharedCheck_311_ = !lean_is_exclusive(v___x_281_);
if (v_isSharedCheck_311_ == 0)
{
v___x_305_ = v___x_281_;
v_isShared_306_ = v_isSharedCheck_311_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_a_303_);
lean_dec(v___x_281_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_311_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
lean_object* v___x_307_; lean_object* v___x_309_; 
v___x_307_ = lean_task_map(v___f_275_, v_a_303_, v___x_279_, v___x_280_);
if (v_isShared_306_ == 0)
{
lean_ctor_set(v___x_305_, 0, v___x_307_);
v___x_309_ = v___x_305_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v___x_307_);
v___x_309_ = v_reuseFailAlloc_310_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
return v___x_309_;
}
}
}
v___jp_282_:
{
lean_object* v___x_284_; 
v___x_284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_284_, 0, v___y_283_);
return v___x_284_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg___boxed(lean_object* v_mutex_312_, lean_object* v_k_313_, lean_object* v___y_314_){
_start:
{
lean_object* v_res_315_; 
v_res_315_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_mutex_312_, v_k_313_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1(lean_object* v_00_u03b1_316_, lean_object* v_00_u03b2_317_, lean_object* v_mutex_318_, lean_object* v_k_319_){
_start:
{
lean_object* v___x_321_; 
v___x_321_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_mutex_318_, v_k_319_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___boxed(lean_object* v_00_u03b1_322_, lean_object* v_00_u03b2_323_, lean_object* v_mutex_324_, lean_object* v_k_325_, lean_object* v___y_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1(v_00_u03b1_322_, v_00_u03b2_323_, v_mutex_324_, v_k_325_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0(lean_object* v_x_328_){
_start:
{
if (lean_obj_tag(v_x_328_) == 0)
{
lean_object* v_a_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_338_; 
v_a_330_ = lean_ctor_get(v_x_328_, 0);
v_isSharedCheck_338_ = !lean_is_exclusive(v_x_328_);
if (v_isSharedCheck_338_ == 0)
{
v___x_332_ = v_x_328_;
v_isShared_333_ = v_isSharedCheck_338_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_a_330_);
lean_dec(v_x_328_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_338_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_335_; 
if (v_isShared_333_ == 0)
{
v___x_335_ = v___x_332_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v_a_330_);
v___x_335_ = v_reuseFailAlloc_337_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_336_; 
v___x_336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
return v___x_336_;
}
}
}
else
{
lean_object* v_a_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_348_; 
v_a_339_ = lean_ctor_get(v_x_328_, 0);
v_isSharedCheck_348_ = !lean_is_exclusive(v_x_328_);
if (v_isSharedCheck_348_ == 0)
{
v___x_341_ = v_x_328_;
v_isShared_342_ = v_isSharedCheck_348_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_a_339_);
lean_dec(v_x_328_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_348_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v_knownSize_343_; lean_object* v___x_345_; 
v_knownSize_343_ = lean_ctor_get(v_a_339_, 5);
lean_inc(v_knownSize_343_);
lean_dec(v_a_339_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 0, v_knownSize_343_);
v___x_345_ = v___x_341_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_knownSize_343_);
v___x_345_ = v_reuseFailAlloc_347_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
lean_object* v___x_346_; 
v___x_346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_346_, 0, v___x_345_);
return v___x_346_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0___boxed(lean_object* v_x_349_, lean_object* v___y_350_){
_start:
{
lean_object* v_res_351_; 
v_res_351_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__0(v_x_349_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1(lean_object* v_reason_356_, lean_object* v_stream_357_, lean_object* v_x_358_){
_start:
{
if (lean_obj_tag(v_x_358_) == 0)
{
lean_object* v_a_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_368_; 
lean_dec_ref(v_stream_357_);
lean_dec_ref(v_reason_356_);
v_a_360_ = lean_ctor_get(v_x_358_, 0);
v_isSharedCheck_368_ = !lean_is_exclusive(v_x_358_);
if (v_isSharedCheck_368_ == 0)
{
v___x_362_ = v_x_358_;
v_isShared_363_ = v_isSharedCheck_368_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_a_360_);
lean_dec(v_x_358_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_368_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v___x_365_; 
if (v_isShared_363_ == 0)
{
v___x_365_ = v___x_362_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_a_360_);
v___x_365_ = v_reuseFailAlloc_367_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
lean_object* v___x_366_; 
v___x_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_366_, 0, v___x_365_);
return v___x_366_;
}
}
}
else
{
lean_object* v_a_369_; lean_object* v___x_370_; uint8_t v___x_371_; 
v_a_369_ = lean_ctor_get(v_x_358_, 0);
lean_inc(v_a_369_);
lean_dec_ref_known(v_x_358_, 1);
v___x_370_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___closed__1));
v___x_371_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__0(v_a_369_, v___x_370_);
lean_dec(v_a_369_);
if (v___x_371_ == 0)
{
lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_372_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_372_, 0, v_reason_356_);
v___x_373_ = l_Std_Http_Body_Stream_closeWithError(v_stream_357_, v___x_372_);
return v___x_373_;
}
else
{
lean_object* v___x_374_; 
lean_dec_ref(v_reason_356_);
v___x_374_ = l_Std_Http_Body_Stream_close(v_stream_357_);
return v___x_374_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___boxed(lean_object* v_reason_375_, lean_object* v_stream_376_, lean_object* v_x_377_, lean_object* v___y_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1(v_reason_375_, v_stream_376_, v_x_377_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2(lean_object* v___x_380_, uint8_t v_a_381_, lean_object* v___f_382_, lean_object* v___y_383_){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_385_ = lean_st_ref_get(v___y_383_);
v___x_386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
v___x_387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
v___x_388_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_380_, v_a_381_, v___x_387_, v___f_382_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2___boxed(lean_object* v___x_389_, lean_object* v_a_390_, lean_object* v___f_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
uint8_t v_a_2002__boxed_394_; lean_object* v_res_395_; 
v_a_2002__boxed_394_ = lean_unbox(v_a_390_);
v_res_395_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2(v___x_389_, v_a_2002__boxed_394_, v___f_391_, v___y_392_);
lean_dec(v___y_392_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3(lean_object* v___f_396_, lean_object* v_stream_397_, lean_object* v___f_398_, lean_object* v_x_399_){
_start:
{
if (lean_obj_tag(v_x_399_) == 0)
{
lean_object* v_a_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_409_; 
lean_dec_ref(v___f_398_);
lean_dec_ref(v_stream_397_);
lean_dec_ref(v___f_396_);
v_a_401_ = lean_ctor_get(v_x_399_, 0);
v_isSharedCheck_409_ = !lean_is_exclusive(v_x_399_);
if (v_isSharedCheck_409_ == 0)
{
v___x_403_ = v_x_399_;
v_isShared_404_ = v_isSharedCheck_409_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_a_401_);
lean_dec(v_x_399_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_409_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v___x_406_; 
if (v_isShared_404_ == 0)
{
v___x_406_ = v___x_403_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v_a_401_);
v___x_406_ = v_reuseFailAlloc_408_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
lean_object* v___x_407_; 
v___x_407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
return v___x_407_;
}
}
}
else
{
lean_object* v_a_410_; uint8_t v___x_411_; 
v_a_410_ = lean_ctor_get(v_x_399_, 0);
lean_inc(v_a_410_);
lean_dec_ref_known(v_x_399_, 1);
v___x_411_ = lean_unbox(v_a_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; lean_object* v___f_413_; lean_object* v___x_414_; uint8_t v___x_415_; lean_object* v___x_416_; 
v___x_412_ = lean_unsigned_to_nat(0u);
lean_inc(v_a_410_);
v___f_413_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__2___boxed), 5, 3);
lean_closure_set(v___f_413_, 0, v___x_412_);
lean_closure_set(v___f_413_, 1, v_a_410_);
lean_closure_set(v___f_413_, 2, v___f_396_);
v___x_414_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_stream_397_, v___f_413_);
v___x_415_ = lean_unbox(v_a_410_);
lean_dec(v_a_410_);
v___x_416_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_412_, v___x_415_, v___x_414_, v___f_398_);
return v___x_416_;
}
else
{
lean_object* v___x_417_; 
lean_dec(v_a_410_);
lean_dec_ref(v___f_398_);
lean_dec_ref(v_stream_397_);
lean_dec_ref(v___f_396_);
v___x_417_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_417_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3___boxed(lean_object* v___f_418_, lean_object* v_stream_419_, lean_object* v___f_420_, lean_object* v_x_421_, lean_object* v___y_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3(v___f_418_, v_stream_419_, v___f_420_, v_x_421_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4(uint8_t v___x_424_, lean_object* v_x_425_){
_start:
{
uint8_t v___y_428_; 
if (lean_obj_tag(v_x_425_) == 0)
{
lean_object* v_a_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_440_; 
v_a_432_ = lean_ctor_get(v_x_425_, 0);
v_isSharedCheck_440_ = !lean_is_exclusive(v_x_425_);
if (v_isSharedCheck_440_ == 0)
{
v___x_434_ = v_x_425_;
v_isShared_435_ = v_isSharedCheck_440_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_a_432_);
lean_dec(v_x_425_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_440_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_437_; 
if (v_isShared_435_ == 0)
{
v___x_437_ = v___x_434_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v_a_432_);
v___x_437_ = v_reuseFailAlloc_439_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
lean_object* v___x_438_; 
v___x_438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_438_, 0, v___x_437_);
return v___x_438_;
}
}
}
else
{
lean_object* v_a_441_; lean_object* v_ended_442_; 
v_a_441_ = lean_ctor_get(v_x_425_, 0);
lean_inc(v_a_441_);
lean_dec_ref_known(v_x_425_, 1);
v_ended_442_ = lean_ctor_get(v_a_441_, 4);
lean_inc(v_ended_442_);
lean_dec(v_a_441_);
if (lean_obj_tag(v_ended_442_) == 0)
{
v___y_428_ = v___x_424_;
goto v___jp_427_;
}
else
{
uint8_t v___x_443_; 
lean_dec_ref_known(v_ended_442_, 1);
v___x_443_ = 1;
v___y_428_ = v___x_443_;
goto v___jp_427_;
}
}
v___jp_427_:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_429_ = lean_box(v___y_428_);
v___x_430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
v___x_431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
return v___x_431_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4___boxed(lean_object* v___x_444_, lean_object* v_x_445_, lean_object* v___y_446_){
_start:
{
uint8_t v___x_2076__boxed_447_; lean_object* v_res_448_; 
v___x_2076__boxed_447_ = lean_unbox(v___x_444_);
v_res_448_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__4(v___x_2076__boxed_447_, v_x_445_);
return v_res_448_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5(lean_object* v___x_449_, uint8_t v___x_450_, lean_object* v___f_451_, lean_object* v___y_452_){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; 
v___x_454_ = lean_st_ref_get(v___y_452_);
v___x_455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_455_, 0, v___x_454_);
v___x_456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_456_, 0, v___x_455_);
v___x_457_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_449_, v___x_450_, v___x_456_, v___f_451_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5___boxed(lean_object* v___x_458_, lean_object* v___x_459_, lean_object* v___f_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
uint8_t v___x_2119__boxed_463_; lean_object* v_res_464_; 
v___x_2119__boxed_463_ = lean_unbox(v___x_459_);
v_res_464_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__5(v___x_458_, v___x_2119__boxed_463_, v___f_460_, v___y_461_);
lean_dec(v___y_461_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(lean_object* v_stream_474_, lean_object* v_reason_475_){
_start:
{
lean_object* v___f_477_; lean_object* v___f_478_; lean_object* v___f_479_; lean_object* v___x_480_; uint8_t v___x_481_; lean_object* v___f_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v___f_477_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__0));
lean_inc_ref_n(v_stream_474_, 2);
v___f_478_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__1___boxed), 4, 2);
lean_closure_set(v___f_478_, 0, v_reason_475_);
lean_closure_set(v___f_478_, 1, v_stream_474_);
v___f_479_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___lam__3___boxed), 5, 3);
lean_closure_set(v___f_479_, 0, v___f_477_);
lean_closure_set(v___f_479_, 1, v_stream_474_);
lean_closure_set(v___f_479_, 2, v___f_478_);
v___x_480_ = lean_unsigned_to_nat(0u);
v___x_481_ = 0;
v___f_482_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___closed__2));
v___x_483_ = l_Std_Mutex_atomically___at___00__private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream_spec__1___redArg(v_stream_474_, v___f_482_);
v___x_484_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_480_, v___x_481_, v___x_483_, v___f_479_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream___boxed(lean_object* v_stream_485_, lean_object* v_reason_486_, lean_object* v_a_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(v_stream_485_, v_reason_486_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0(lean_object* v_x_489_){
_start:
{
if (lean_obj_tag(v_x_489_) == 0)
{
lean_object* v___x_491_; 
v___x_491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_491_, 0, v_x_489_);
return v___x_491_;
}
else
{
lean_object* v___x_492_; 
lean_dec_ref_known(v_x_489_, 1);
v___x_492_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_492_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0___boxed(lean_object* v_x_493_, lean_object* v___y_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__0(v_x_493_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__1(lean_object* v___x_496_, lean_object* v_x_497_){
_start:
{
lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_496_);
lean_ctor_set(v___x_498_, 1, v___x_496_);
v___x_499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_499_, 0, v___x_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2(lean_object* v___x_500_, lean_object* v_x_501_){
_start:
{
if (lean_obj_tag(v_x_501_) == 0)
{
lean_object* v_a_503_; lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_511_; 
v_a_503_ = lean_ctor_get(v_x_501_, 0);
v_isSharedCheck_511_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_511_ == 0)
{
v___x_505_ = v_x_501_;
v_isShared_506_ = v_isSharedCheck_511_;
goto v_resetjp_504_;
}
else
{
lean_inc(v_a_503_);
lean_dec(v_x_501_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_511_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
lean_object* v___x_508_; 
if (v_isShared_506_ == 0)
{
v___x_508_ = v___x_505_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v_a_503_);
v___x_508_ = v_reuseFailAlloc_510_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
lean_object* v___x_509_; 
v___x_509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
return v___x_509_;
}
}
}
else
{
lean_object* v_a_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_527_; 
v_a_512_ = lean_ctor_get(v_x_501_, 0);
v_isSharedCheck_527_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_527_ == 0)
{
v___x_514_ = v_x_501_;
v_isShared_515_ = v_isSharedCheck_527_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_a_512_);
lean_dec(v_x_501_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_527_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
uint8_t v___x_516_; 
v___x_516_ = lean_unbox(v_a_512_);
lean_dec(v_a_512_);
if (v___x_516_ == 0)
{
lean_object* v___x_517_; lean_object* v___x_519_; 
v___x_517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_517_, 0, v___x_500_);
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 0, v___x_517_);
v___x_519_ = v___x_514_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_517_);
v___x_519_ = v_reuseFailAlloc_521_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_520_; 
v___x_520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
return v___x_520_;
}
}
else
{
lean_object* v___x_522_; lean_object* v___x_524_; 
v___x_522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_522_, 0, v___x_500_);
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 0, v___x_522_);
v___x_524_ = v___x_514_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v___x_522_);
v___x_524_ = v_reuseFailAlloc_526_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_525_; 
v___x_525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_525_, 0, v___x_524_);
return v___x_525_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2___boxed(lean_object* v___x_528_, lean_object* v_x_529_, lean_object* v___y_530_){
_start:
{
lean_object* v_res_531_; 
v_res_531_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__2(v___x_528_, v_x_529_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3(uint8_t v___x_532_, lean_object* v_x_533_){
_start:
{
if (lean_obj_tag(v_x_533_) == 0)
{
lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_543_; 
v_isSharedCheck_543_ = !lean_is_exclusive(v_x_533_);
if (v_isSharedCheck_543_ == 0)
{
lean_object* v_unused_544_; 
v_unused_544_ = lean_ctor_get(v_x_533_, 0);
lean_dec(v_unused_544_);
v___x_536_ = v_x_533_;
v_isShared_537_ = v_isSharedCheck_543_;
goto v_resetjp_535_;
}
else
{
lean_dec(v_x_533_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_543_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v___x_538_; lean_object* v___x_540_; 
v___x_538_ = lean_box(v___x_532_);
if (v_isShared_537_ == 0)
{
lean_ctor_set_tag(v___x_536_, 1);
lean_ctor_set(v___x_536_, 0, v___x_538_);
v___x_540_ = v___x_536_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_538_);
v___x_540_ = v_reuseFailAlloc_542_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
lean_object* v___x_541_; 
v___x_541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_541_, 0, v___x_540_);
return v___x_541_;
}
}
}
else
{
lean_object* v___x_545_; 
v___x_545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_545_, 0, v_x_533_);
return v___x_545_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3___boxed(lean_object* v___x_546_, lean_object* v_x_547_, lean_object* v___y_548_){
_start:
{
uint8_t v___x_2324__boxed_549_; lean_object* v_res_550_; 
v___x_2324__boxed_549_ = lean_unbox(v___x_546_);
v_res_550_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3(v___x_2324__boxed_549_, v_x_547_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4(uint8_t v___x_551_, uint8_t v_a_552_, lean_object* v_data_553_){
_start:
{
uint8_t v___y_556_; 
if (lean_obj_tag(v_data_553_) == 0)
{
v___y_556_ = v___x_551_;
goto v___jp_555_;
}
else
{
v___y_556_ = v_a_552_;
goto v___jp_555_;
}
v___jp_555_:
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = lean_box(v___y_556_);
v___x_558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
v___x_559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_559_, 0, v___x_558_);
return v___x_559_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4___boxed(lean_object* v___x_560_, lean_object* v_a_561_, lean_object* v_data_562_, lean_object* v___y_563_){
_start:
{
uint8_t v___x_2357__boxed_564_; uint8_t v_a_2358__boxed_565_; lean_object* v_res_566_; 
v___x_2357__boxed_564_ = lean_unbox(v___x_560_);
v_a_2358__boxed_565_ = lean_unbox(v_a_561_);
v_res_566_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4(v___x_2357__boxed_564_, v_a_2358__boxed_565_, v_data_562_);
lean_dec(v_data_562_);
return v_res_566_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5(uint8_t v___x_567_, lean_object* v_x_568_){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_570_ = lean_box(v___x_567_);
v___x_571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_571_, 0, v___x_570_);
v___x_572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5___boxed(lean_object* v___x_573_, lean_object* v_x_574_, lean_object* v___y_575_){
_start:
{
uint8_t v___x_2377__boxed_576_; lean_object* v_res_577_; 
v___x_2377__boxed_576_ = lean_unbox(v___x_573_);
v_res_577_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5(v___x_2377__boxed_576_, v_x_574_);
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6(lean_object* v_connectionContext_578_, lean_object* v_recvSelector_579_, lean_object* v_socket_580_, uint64_t v_readSize_581_, lean_object* v___f_582_, lean_object* v___f_583_, lean_object* v_x_584_){
_start:
{
if (lean_obj_tag(v_x_584_) == 0)
{
lean_object* v_a_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_594_; 
lean_dec_ref(v___f_583_);
lean_dec_ref(v___f_582_);
lean_dec(v_socket_580_);
lean_dec_ref(v_recvSelector_579_);
lean_dec_ref(v_connectionContext_578_);
v_a_586_ = lean_ctor_get(v_x_584_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v_x_584_);
if (v_isSharedCheck_594_ == 0)
{
v___x_588_ = v_x_584_;
v_isShared_589_ = v_isSharedCheck_594_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_a_586_);
lean_dec(v_x_584_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_594_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_591_; 
if (v_isShared_589_ == 0)
{
v___x_591_ = v___x_588_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_a_586_);
v___x_591_ = v_reuseFailAlloc_593_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
lean_object* v___x_592_; 
v___x_592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_592_, 0, v___x_591_);
return v___x_592_;
}
}
}
else
{
lean_object* v_a_595_; lean_object* v_token_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v_a_595_ = lean_ctor_get(v_x_584_, 0);
lean_inc(v_a_595_);
lean_dec_ref_known(v_x_584_, 1);
v_token_596_ = lean_ctor_get(v_connectionContext_578_, 1);
lean_inc_ref(v_token_596_);
lean_dec_ref(v_connectionContext_578_);
v___x_597_ = lean_box_uint64(v_readSize_581_);
v___x_598_ = lean_apply_2(v_recvSelector_579_, v_socket_580_, v___x_597_);
v___x_599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_598_);
lean_ctor_set(v___x_599_, 1, v___f_582_);
v___x_600_ = l_Std_CancellationToken_selector(v_token_596_);
lean_inc_ref(v___f_583_);
v___x_601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_600_);
lean_ctor_set(v___x_601_, 1, v___f_583_);
v___x_602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_602_, 0, v_a_595_);
lean_ctor_set(v___x_602_, 1, v___f_583_);
v___x_603_ = lean_unsigned_to_nat(3u);
v___x_604_ = lean_mk_empty_array_with_capacity(v___x_603_);
v___x_605_ = lean_array_push(v___x_604_, v___x_599_);
v___x_606_ = lean_array_push(v___x_605_, v___x_601_);
v___x_607_ = lean_array_push(v___x_606_, v___x_602_);
v___x_608_ = l_Std_Async_Selectable_one___redArg(v___x_607_);
return v___x_608_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6___boxed(lean_object* v_connectionContext_609_, lean_object* v_recvSelector_610_, lean_object* v_socket_611_, lean_object* v_readSize_612_, lean_object* v___f_613_, lean_object* v___f_614_, lean_object* v_x_615_, lean_object* v___y_616_){
_start:
{
uint64_t v_readSize_boxed_617_; lean_object* v_res_618_; 
v_readSize_boxed_617_ = lean_unbox_uint64(v_readSize_612_);
lean_dec_ref(v_readSize_612_);
v_res_618_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6(v_connectionContext_609_, v_recvSelector_610_, v_socket_611_, v_readSize_boxed_617_, v___f_613_, v___f_614_, v_x_615_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7(lean_object* v___x_619_, uint8_t v_a_620_, lean_object* v_connectionContext_621_, lean_object* v_recvSelector_622_, lean_object* v_socket_623_, uint64_t v_readSize_624_, lean_object* v___f_625_, lean_object* v___x_626_, lean_object* v_x_627_){
_start:
{
if (lean_obj_tag(v_x_627_) == 0)
{
lean_object* v_a_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_637_; 
lean_dec_ref(v___f_625_);
lean_dec(v_socket_623_);
lean_dec_ref(v_recvSelector_622_);
lean_dec_ref(v_connectionContext_621_);
v_a_629_ = lean_ctor_get(v_x_627_, 0);
v_isSharedCheck_637_ = !lean_is_exclusive(v_x_627_);
if (v_isSharedCheck_637_ == 0)
{
v___x_631_ = v_x_627_;
v_isShared_632_ = v_isSharedCheck_637_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_a_629_);
lean_dec(v_x_627_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_637_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
lean_object* v___x_634_; 
if (v_isShared_632_ == 0)
{
v___x_634_ = v___x_631_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_636_; 
v_reuseFailAlloc_636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_636_, 0, v_a_629_);
v___x_634_ = v_reuseFailAlloc_636_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
lean_object* v___x_635_; 
v___x_635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_635_, 0, v___x_634_);
return v___x_635_;
}
}
}
else
{
lean_object* v_a_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_664_; 
v_a_638_ = lean_ctor_get(v_x_627_, 0);
v_isSharedCheck_664_ = !lean_is_exclusive(v_x_627_);
if (v_isSharedCheck_664_ == 0)
{
v___x_640_ = v_x_627_;
v_isShared_641_ = v_isSharedCheck_664_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_a_638_);
lean_dec(v_x_627_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_664_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
uint8_t v___x_642_; 
v___x_642_ = lean_nat_dec_le(v___x_619_, v_a_638_);
if (v___x_642_ == 0)
{
lean_object* v___x_643_; lean_object* v___f_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___f_647_; lean_object* v___x_648_; lean_object* v___f_649_; lean_object* v___x_650_; lean_object* v___f_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
lean_del_object(v___x_640_);
v___x_643_ = lean_box(v___x_642_);
v___f_644_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_644_, 0, v___x_643_);
v___x_645_ = lean_box(v___x_642_);
v___x_646_ = lean_box(v_a_620_);
v___f_647_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_647_, 0, v___x_645_);
lean_closure_set(v___f_647_, 1, v___x_646_);
v___x_648_ = lean_box(v___x_642_);
v___f_649_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_649_, 0, v___x_648_);
v___x_650_ = lean_box_uint64(v_readSize_624_);
v___f_651_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__6___boxed), 8, 6);
lean_closure_set(v___f_651_, 0, v_connectionContext_621_);
lean_closure_set(v___f_651_, 1, v_recvSelector_622_);
lean_closure_set(v___f_651_, 2, v_socket_623_);
lean_closure_set(v___f_651_, 3, v___x_650_);
lean_closure_set(v___f_651_, 4, v___f_647_);
lean_closure_set(v___f_651_, 5, v___f_649_);
v___x_652_ = lean_nat_sub(v___x_619_, v_a_638_);
lean_dec(v_a_638_);
v___x_653_ = lean_nat_to_int(v___x_652_);
v___x_654_ = lean_unsigned_to_nat(0u);
v___x_655_ = l_Std_Async_Selector_sleep(v___x_653_);
lean_dec(v___x_653_);
v___x_656_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_654_, v___x_642_, v___x_655_, v___f_651_);
v___x_657_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_654_, v___x_642_, v___x_656_, v___f_644_);
v___x_658_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_654_, v___x_642_, v___x_657_, v___f_625_);
return v___x_658_;
}
else
{
lean_object* v___x_659_; lean_object* v___x_661_; 
lean_dec(v_a_638_);
lean_dec_ref(v___f_625_);
lean_dec(v_socket_623_);
lean_dec_ref(v_recvSelector_622_);
lean_dec_ref(v_connectionContext_621_);
v___x_659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_659_, 0, v___x_626_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 0, v___x_659_);
v___x_661_ = v___x_640_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_659_);
v___x_661_ = v_reuseFailAlloc_663_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
lean_object* v___x_662_; 
v___x_662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_662_, 0, v___x_661_);
return v___x_662_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7___boxed(lean_object* v___x_665_, lean_object* v_a_666_, lean_object* v_connectionContext_667_, lean_object* v_recvSelector_668_, lean_object* v_socket_669_, lean_object* v_readSize_670_, lean_object* v___f_671_, lean_object* v___x_672_, lean_object* v_x_673_, lean_object* v___y_674_){
_start:
{
uint8_t v_a_2449__boxed_675_; uint64_t v_readSize_boxed_676_; lean_object* v_res_677_; 
v_a_2449__boxed_675_ = lean_unbox(v_a_666_);
v_readSize_boxed_676_ = lean_unbox_uint64(v_readSize_670_);
lean_dec_ref(v_readSize_670_);
v_res_677_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7(v___x_665_, v_a_2449__boxed_675_, v_connectionContext_667_, v_recvSelector_668_, v_socket_669_, v_readSize_boxed_676_, v___f_671_, v___x_672_, v_x_673_);
lean_dec(v___x_665_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8(lean_object* v___f_678_, lean_object* v_x_679_, lean_object* v_____s_680_){
_start:
{
lean_object* v___x_682_; uint8_t v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_682_ = lean_unsigned_to_nat(0u);
v___x_683_ = 0;
v___x_684_ = lean_io_mono_ms_now();
v___x_685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
v___x_686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_686_, 0, v___x_685_);
v___x_687_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_682_, v___x_683_, v___x_686_, v___f_678_);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8___boxed(lean_object* v___f_688_, lean_object* v_x_689_, lean_object* v_____s_690_, lean_object* v___y_691_){
_start:
{
lean_object* v_res_692_; 
v_res_692_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8(v___f_688_, v_x_689_, v_____s_690_);
return v_res_692_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9(lean_object* v_timeout_697_, uint8_t v_a_698_, lean_object* v_connectionContext_699_, lean_object* v_recvSelector_700_, lean_object* v_socket_701_, uint64_t v_readSize_702_, lean_object* v___f_703_, lean_object* v_x_704_){
_start:
{
if (lean_obj_tag(v_x_704_) == 0)
{
lean_object* v_a_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_714_; 
lean_dec_ref(v___f_703_);
lean_dec(v_socket_701_);
lean_dec_ref(v_recvSelector_700_);
lean_dec_ref(v_connectionContext_699_);
v_a_706_ = lean_ctor_get(v_x_704_, 0);
v_isSharedCheck_714_ = !lean_is_exclusive(v_x_704_);
if (v_isSharedCheck_714_ == 0)
{
v___x_708_ = v_x_704_;
v_isShared_709_ = v_isSharedCheck_714_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_a_706_);
lean_dec(v_x_704_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_714_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_711_; 
if (v_isShared_709_ == 0)
{
v___x_711_ = v___x_708_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_a_706_);
v___x_711_ = v_reuseFailAlloc_713_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
lean_object* v___x_712_; 
v___x_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
return v___x_712_;
}
}
}
else
{
lean_object* v_a_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___f_719_; lean_object* v___f_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___f_723_; lean_object* v___f_724_; lean_object* v___x_725_; uint8_t v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v_a_715_ = lean_ctor_get(v_x_704_, 0);
lean_inc(v_a_715_);
lean_dec_ref_known(v_x_704_, 1);
v___x_716_ = l_Int_toNat(v_timeout_697_);
v___x_717_ = lean_nat_add(v_a_715_, v___x_716_);
lean_dec(v___x_716_);
lean_dec(v_a_715_);
v___x_718_ = lean_box(0);
v___f_719_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__0));
v___f_720_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__1));
v___x_721_ = lean_box(v_a_698_);
v___x_722_ = lean_box_uint64(v_readSize_702_);
v___f_723_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_723_, 0, v___x_717_);
lean_closure_set(v___f_723_, 1, v___x_721_);
lean_closure_set(v___f_723_, 2, v_connectionContext_699_);
lean_closure_set(v___f_723_, 3, v_recvSelector_700_);
lean_closure_set(v___f_723_, 4, v_socket_701_);
lean_closure_set(v___f_723_, 5, v___x_722_);
lean_closure_set(v___f_723_, 6, v___f_720_);
lean_closure_set(v___f_723_, 7, v___x_718_);
v___f_724_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__8___boxed), 4, 1);
lean_closure_set(v___f_724_, 0, v___f_723_);
v___x_725_ = lean_unsigned_to_nat(0u);
v___x_726_ = 0;
v___x_727_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_719_, v___f_724_, v___x_725_, v___x_718_, v___x_718_);
v___x_728_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_725_, v___x_726_, v___x_727_, v___f_703_);
return v___x_728_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___boxed(lean_object* v_timeout_729_, lean_object* v_a_730_, lean_object* v_connectionContext_731_, lean_object* v_recvSelector_732_, lean_object* v_socket_733_, lean_object* v_readSize_734_, lean_object* v___f_735_, lean_object* v_x_736_, lean_object* v___y_737_){
_start:
{
uint8_t v_a_2570__boxed_738_; uint64_t v_readSize_boxed_739_; lean_object* v_res_740_; 
v_a_2570__boxed_738_ = lean_unbox(v_a_730_);
v_readSize_boxed_739_ = lean_unbox_uint64(v_readSize_734_);
lean_dec_ref(v_readSize_734_);
v_res_740_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9(v_timeout_729_, v_a_2570__boxed_738_, v_connectionContext_731_, v_recvSelector_732_, v_socket_733_, v_readSize_boxed_739_, v___f_735_, v_x_736_);
lean_dec(v_timeout_729_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10(lean_object* v_timeout_741_, lean_object* v_connectionContext_742_, lean_object* v_recvSelector_743_, lean_object* v_socket_744_, uint64_t v_readSize_745_, lean_object* v___f_746_, lean_object* v_x_747_){
_start:
{
if (lean_obj_tag(v_x_747_) == 0)
{
lean_object* v_a_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_757_; 
lean_dec_ref(v___f_746_);
lean_dec(v_socket_744_);
lean_dec_ref(v_recvSelector_743_);
lean_dec_ref(v_connectionContext_742_);
lean_dec(v_timeout_741_);
v_a_749_ = lean_ctor_get(v_x_747_, 0);
v_isSharedCheck_757_ = !lean_is_exclusive(v_x_747_);
if (v_isSharedCheck_757_ == 0)
{
v___x_751_ = v_x_747_;
v_isShared_752_ = v_isSharedCheck_757_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_a_749_);
lean_dec(v_x_747_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_757_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___x_754_; 
if (v_isShared_752_ == 0)
{
v___x_754_ = v___x_751_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_a_749_);
v___x_754_ = v_reuseFailAlloc_756_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
lean_object* v___x_755_; 
v___x_755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_755_, 0, v___x_754_);
return v___x_755_;
}
}
}
else
{
lean_object* v_a_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_774_; 
v_a_758_ = lean_ctor_get(v_x_747_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v_x_747_);
if (v_isSharedCheck_774_ == 0)
{
v___x_760_ = v_x_747_;
v_isShared_761_ = v_isSharedCheck_774_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_a_758_);
lean_dec(v_x_747_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_774_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
uint8_t v___x_762_; 
v___x_762_ = lean_unbox(v_a_758_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; 
lean_del_object(v___x_760_);
lean_dec(v_a_758_);
lean_dec_ref(v___f_746_);
lean_dec(v_socket_744_);
lean_dec_ref(v_recvSelector_743_);
lean_dec_ref(v_connectionContext_742_);
lean_dec(v_timeout_741_);
v___x_763_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_763_;
}
else
{
lean_object* v___x_764_; lean_object* v___f_765_; lean_object* v___x_766_; uint8_t v___x_767_; lean_object* v___x_768_; lean_object* v___x_770_; 
v___x_764_ = lean_box_uint64(v_readSize_745_);
v___f_765_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___boxed), 9, 7);
lean_closure_set(v___f_765_, 0, v_timeout_741_);
lean_closure_set(v___f_765_, 1, v_a_758_);
lean_closure_set(v___f_765_, 2, v_connectionContext_742_);
lean_closure_set(v___f_765_, 3, v_recvSelector_743_);
lean_closure_set(v___f_765_, 4, v_socket_744_);
lean_closure_set(v___f_765_, 5, v___x_764_);
lean_closure_set(v___f_765_, 6, v___f_746_);
v___x_766_ = lean_unsigned_to_nat(0u);
v___x_767_ = 0;
v___x_768_ = lean_io_mono_ms_now();
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 0, v___x_768_);
v___x_770_ = v___x_760_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_768_);
v___x_770_ = v_reuseFailAlloc_773_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_771_, 0, v___x_770_);
v___x_772_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_766_, v___x_767_, v___x_771_, v___f_765_);
return v___x_772_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10___boxed(lean_object* v_timeout_775_, lean_object* v_connectionContext_776_, lean_object* v_recvSelector_777_, lean_object* v_socket_778_, lean_object* v_readSize_779_, lean_object* v___f_780_, lean_object* v_x_781_, lean_object* v___y_782_){
_start:
{
uint64_t v_readSize_boxed_783_; lean_object* v_res_784_; 
v_readSize_boxed_783_ = lean_unbox_uint64(v_readSize_779_);
lean_dec_ref(v_readSize_779_);
v_res_784_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10(v_timeout_775_, v_connectionContext_776_, v_recvSelector_777_, v_socket_778_, v_readSize_boxed_783_, v___f_780_, v_x_781_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11(lean_object* v_x_790_){
_start:
{
if (lean_obj_tag(v_x_790_) == 0)
{
lean_object* v___x_792_; 
lean_dec_ref_known(v_x_790_, 1);
v___x_792_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1));
return v___x_792_;
}
else
{
lean_object* v___x_793_; 
v___x_793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_793_, 0, v_x_790_);
return v___x_793_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___boxed(lean_object* v_x_794_, lean_object* v___y_795_){
_start:
{
lean_object* v_res_796_; 
v_res_796_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11(v_x_794_);
return v_res_796_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(lean_object* v_inst_799_, lean_object* v_socket_800_, lean_object* v_timeout_801_, uint64_t v_readSize_802_, lean_object* v_connectionContext_803_){
_start:
{
lean_object* v_recvSelector_805_; lean_object* v_shutdown_806_; lean_object* v___f_807_; lean_object* v___x_808_; lean_object* v___f_809_; lean_object* v___f_810_; lean_object* v___x_811_; uint8_t v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v_recvSelector_805_ = lean_ctor_get(v_inst_799_, 2);
lean_inc_ref(v_recvSelector_805_);
v_shutdown_806_ = lean_ctor_get(v_inst_799_, 4);
lean_inc_ref(v_shutdown_806_);
lean_dec_ref(v_inst_799_);
v___f_807_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__0));
v___x_808_ = lean_box_uint64(v_readSize_802_);
lean_inc(v_socket_800_);
v___f_809_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__10___boxed), 8, 6);
lean_closure_set(v___f_809_, 0, v_timeout_801_);
lean_closure_set(v___f_809_, 1, v_connectionContext_803_);
lean_closure_set(v___f_809_, 2, v_recvSelector_805_);
lean_closure_set(v___f_809_, 3, v_socket_800_);
lean_closure_set(v___f_809_, 4, v___x_808_);
lean_closure_set(v___f_809_, 5, v___f_807_);
v___f_810_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___closed__1));
v___x_811_ = lean_unsigned_to_nat(0u);
v___x_812_ = 0;
v___x_813_ = lean_apply_2(v_shutdown_806_, v_socket_800_, lean_box(0));
v___x_814_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_811_, v___x_812_, v___x_813_, v___f_810_);
v___x_815_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_811_, v___x_812_, v___x_814_, v___f_809_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___boxed(lean_object* v_inst_816_, lean_object* v_socket_817_, lean_object* v_timeout_818_, lean_object* v_readSize_819_, lean_object* v_connectionContext_820_, lean_object* v_a_821_){
_start:
{
uint64_t v_readSize_boxed_822_; lean_object* v_res_823_; 
v_readSize_boxed_822_ = lean_unbox_uint64(v_readSize_819_);
lean_dec_ref(v_readSize_819_);
v_res_823_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(v_inst_816_, v_socket_817_, v_timeout_818_, v_readSize_boxed_822_, v_connectionContext_820_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger(lean_object* v_00_u03b1_824_, lean_object* v_inst_825_, lean_object* v_socket_826_, lean_object* v_timeout_827_, uint64_t v_readSize_828_, lean_object* v_connectionContext_829_){
_start:
{
lean_object* v___x_831_; 
v___x_831_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(v_inst_825_, v_socket_826_, v_timeout_827_, v_readSize_828_, v_connectionContext_829_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___boxed(lean_object* v_00_u03b1_832_, lean_object* v_inst_833_, lean_object* v_socket_834_, lean_object* v_timeout_835_, lean_object* v_readSize_836_, lean_object* v_connectionContext_837_, lean_object* v_a_838_){
_start:
{
uint64_t v_readSize_boxed_839_; lean_object* v_res_840_; 
v_readSize_boxed_839_ = lean_unbox_uint64(v_readSize_836_);
lean_dec_ref(v_readSize_836_);
v_res_840_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger(v_00_u03b1_832_, v_inst_833_, v_socket_834_, v_timeout_835_, v_readSize_boxed_839_, v_connectionContext_837_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(uint8_t v_a_841_, lean_object* v_live_842_, lean_object* v_____r_843_){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_845_ = lean_box(v_a_841_);
v___x_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_846_, 0, v___x_845_);
v___x_847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_847_, 0, v_live_842_);
lean_ctor_set(v___x_847_, 1, v___x_846_);
v___x_848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_848_, 0, v___x_847_);
v___x_849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0___boxed(lean_object* v_a_850_, lean_object* v_live_851_, lean_object* v_____r_852_, lean_object* v___y_853_){
_start:
{
uint8_t v_a_366__boxed_854_; lean_object* v_res_855_; 
v_a_366__boxed_854_ = lean_unbox(v_a_850_);
v_res_855_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(v_a_366__boxed_854_, v_live_851_, v_____r_852_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1(lean_object* v___f_856_, lean_object* v_x_857_){
_start:
{
if (lean_obj_tag(v_x_857_) == 0)
{
lean_object* v_a_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_867_; 
lean_dec_ref(v___f_856_);
v_a_859_ = lean_ctor_get(v_x_857_, 0);
v_isSharedCheck_867_ = !lean_is_exclusive(v_x_857_);
if (v_isSharedCheck_867_ == 0)
{
v___x_861_ = v_x_857_;
v_isShared_862_ = v_isSharedCheck_867_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_a_859_);
lean_dec(v_x_857_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_867_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_864_; 
if (v_isShared_862_ == 0)
{
v___x_864_ = v___x_861_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_a_859_);
v___x_864_ = v_reuseFailAlloc_866_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_865_; 
v___x_865_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
return v___x_865_;
}
}
}
else
{
lean_object* v_a_868_; lean_object* v___x_869_; 
v_a_868_ = lean_ctor_get(v_x_857_, 0);
lean_inc(v_a_868_);
lean_dec_ref_known(v_x_857_, 1);
v___x_869_ = lean_apply_2(v___f_856_, v_a_868_, lean_box(0));
return v___x_869_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed(lean_object* v___f_870_, lean_object* v_x_871_, lean_object* v___y_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1(v___f_870_, v_x_871_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2(lean_object* v_live_874_, lean_object* v_env_875_, lean_object* v_inst_876_, lean_object* v_x_877_){
_start:
{
if (lean_obj_tag(v_x_877_) == 0)
{
lean_object* v_a_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_887_; 
lean_dec_ref(v_inst_876_);
lean_dec_ref(v_env_875_);
lean_dec_ref(v_live_874_);
v_a_879_ = lean_ctor_get(v_x_877_, 0);
v_isSharedCheck_887_ = !lean_is_exclusive(v_x_877_);
if (v_isSharedCheck_887_ == 0)
{
v___x_881_ = v_x_877_;
v_isShared_882_ = v_isSharedCheck_887_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_a_879_);
lean_dec(v_x_877_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_887_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v___x_884_; 
if (v_isShared_882_ == 0)
{
v___x_884_ = v___x_881_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v_a_879_);
v___x_884_ = v_reuseFailAlloc_886_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
lean_object* v___x_885_; 
v___x_885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_885_, 0, v___x_884_);
return v___x_885_;
}
}
}
else
{
lean_object* v_a_888_; lean_object* v___f_889_; uint8_t v___x_890_; 
v_a_888_ = lean_ctor_get(v_x_877_, 0);
lean_inc_n(v_a_888_, 2);
lean_dec_ref_known(v_x_877_, 1);
lean_inc_ref(v_live_874_);
v___f_889_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_889_, 0, v_a_888_);
lean_closure_set(v___f_889_, 1, v_live_874_);
v___x_890_ = lean_unbox(v_a_888_);
if (v___x_890_ == 0)
{
lean_object* v_handler_891_; lean_object* v_outbox_892_; lean_object* v___f_893_; lean_object* v___x_894_; lean_object* v___x_895_; uint8_t v___x_896_; lean_object* v___x_897_; 
lean_dec_ref(v_live_874_);
v_handler_891_ = lean_ctor_get(v_env_875_, 0);
lean_inc(v_handler_891_);
v_outbox_892_ = lean_ctor_get(v_env_875_, 4);
lean_inc_ref(v_outbox_892_);
lean_dec_ref(v_env_875_);
v___f_893_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_893_, 0, v___f_889_);
v___x_894_ = lean_unsigned_to_nat(0u);
v___x_895_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportWriteFailure___redArg(v_inst_876_, v_handler_891_, v_outbox_892_);
lean_dec_ref(v_outbox_892_);
v___x_896_ = lean_unbox(v_a_888_);
lean_dec(v_a_888_);
v___x_897_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_894_, v___x_896_, v___x_895_, v___f_893_);
return v___x_897_;
}
else
{
lean_object* v___x_898_; uint8_t v___x_899_; lean_object* v___x_900_; 
lean_dec_ref(v___f_889_);
lean_dec_ref(v_inst_876_);
lean_dec_ref(v_env_875_);
v___x_898_ = lean_box(0);
v___x_899_ = lean_unbox(v_a_888_);
lean_dec(v_a_888_);
v___x_900_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__0(v___x_899_, v_live_874_, v___x_898_);
return v___x_900_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2___boxed(lean_object* v_live_901_, lean_object* v_env_902_, lean_object* v_inst_903_, lean_object* v_x_904_, lean_object* v___y_905_){
_start:
{
lean_object* v_res_906_; 
v_res_906_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2(v_live_901_, v_env_902_, v_inst_903_, v_x_904_);
return v_res_906_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(lean_object* v_inst_907_, lean_object* v_env_908_, lean_object* v_live_909_, lean_object* v_write_910_){
_start:
{
lean_object* v___f_912_; lean_object* v___x_913_; uint8_t v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v___f_912_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_912_, 0, v_live_909_);
lean_closure_set(v___f_912_, 1, v_env_908_);
lean_closure_set(v___f_912_, 2, v_inst_907_);
v___x_913_ = lean_unsigned_to_nat(0u);
v___x_914_ = 0;
v___x_915_ = lean_apply_1(v_write_910_, lean_box(0));
v___x_916_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_913_, v___x_914_, v___x_915_, v___f_912_);
return v___x_916_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___boxed(lean_object* v_inst_917_, lean_object* v_env_918_, lean_object* v_live_919_, lean_object* v_write_920_, lean_object* v_a_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_917_, v_env_918_, v_live_919_, v_write_920_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written(lean_object* v_00_u03b1_923_, lean_object* v_00_u03c3_924_, lean_object* v_inst_925_, lean_object* v_env_926_, lean_object* v_live_927_, lean_object* v_write_928_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_925_, v_env_926_, v_live_927_, v_write_928_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___boxed(lean_object* v_00_u03b1_931_, lean_object* v_00_u03c3_932_, lean_object* v_inst_933_, lean_object* v_env_934_, lean_object* v_live_935_, lean_object* v_write_936_, lean_object* v_a_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written(v_00_u03b1_931_, v_00_u03c3_932_, v_inst_933_, v_env_934_, v_live_935_, v_write_936_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0(lean_object* v_x_939_){
_start:
{
uint8_t v___y_942_; 
if (lean_obj_tag(v_x_939_) == 0)
{
lean_object* v___x_946_; 
v___x_946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_946_, 0, v_x_939_);
return v___x_946_;
}
else
{
lean_object* v_a_947_; uint8_t v___x_948_; 
v_a_947_ = lean_ctor_get(v_x_939_, 0);
lean_inc(v_a_947_);
lean_dec_ref_known(v_x_939_, 1);
v___x_948_ = lean_unbox(v_a_947_);
lean_dec(v_a_947_);
if (v___x_948_ == 0)
{
uint8_t v___x_949_; 
v___x_949_ = 1;
v___y_942_ = v___x_949_;
goto v___jp_941_;
}
else
{
uint8_t v___x_950_; 
v___x_950_ = 0;
v___y_942_ = v___x_950_;
goto v___jp_941_;
}
}
v___jp_941_:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_943_ = lean_box(v___y_942_);
v___x_944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_944_, 0, v___x_943_);
v___x_945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_945_, 0, v___x_944_);
return v___x_945_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0___boxed(lean_object* v_x_951_, lean_object* v___y_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__0(v_x_951_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1(lean_object* v_outbox_954_, lean_object* v___f_955_, lean_object* v_____r_956_){
_start:
{
lean_object* v___x_958_; uint8_t v___x_959_; uint8_t v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_958_ = lean_unsigned_to_nat(0u);
v___x_959_ = 0;
v___x_960_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_954_);
v___x_961_ = lean_box(v___x_960_);
v___x_962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_962_, 0, v___x_961_);
v___x_963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
v___x_964_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_958_, v___x_959_, v___x_963_, v___f_955_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1___boxed(lean_object* v_outbox_965_, lean_object* v___f_966_, lean_object* v_____r_967_, lean_object* v___y_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1(v_outbox_965_, v___f_966_, v_____r_967_);
lean_dec_ref(v_outbox_965_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__2(lean_object* v_x_970_){
_start:
{
if (lean_obj_tag(v_x_970_) == 0)
{
lean_object* v_a_971_; lean_object* v___x_972_; 
v_a_971_ = lean_ctor_get(v_x_970_, 0);
lean_inc(v_a_971_);
lean_dec_ref_known(v_x_970_, 1);
v___x_972_ = lean_task_pure(v_a_971_);
return v___x_972_;
}
else
{
lean_object* v_a_973_; 
v_a_973_ = lean_ctor_get(v_x_970_, 0);
lean_inc_ref(v_a_973_);
lean_dec_ref_known(v_x_970_, 1);
return v_a_973_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3(lean_object* v_a_974_, lean_object* v_requestStream_975_, lean_object* v_response_976_, lean_object* v_responseBody_977_, lean_object* v_continueAnswer_978_, lean_object* v_x_979_){
_start:
{
if (lean_obj_tag(v_x_979_) == 0)
{
lean_object* v_a_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_989_; 
lean_dec(v_continueAnswer_978_);
lean_dec(v_responseBody_977_);
lean_dec_ref(v_response_976_);
lean_dec_ref(v_requestStream_975_);
lean_dec_ref(v_a_974_);
v_a_981_ = lean_ctor_get(v_x_979_, 0);
v_isSharedCheck_989_ = !lean_is_exclusive(v_x_979_);
if (v_isSharedCheck_989_ == 0)
{
v___x_983_ = v_x_979_;
v_isShared_984_ = v_isSharedCheck_989_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_a_981_);
lean_dec(v_x_979_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_989_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_986_; 
if (v_isShared_984_ == 0)
{
v___x_986_ = v___x_983_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v_a_981_);
v___x_986_ = v_reuseFailAlloc_988_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
lean_object* v___x_987_; 
v___x_987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_987_, 0, v___x_986_);
return v___x_987_;
}
}
}
else
{
lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_1001_; 
v_isSharedCheck_1001_ = !lean_is_exclusive(v_x_979_);
if (v_isSharedCheck_1001_ == 0)
{
lean_object* v_unused_1002_; 
v_unused_1002_ = lean_ctor_get(v_x_979_, 0);
lean_dec(v_unused_1002_);
v___x_991_ = v_x_979_;
v_isShared_992_ = v_isSharedCheck_1001_;
goto v_resetjp_990_;
}
else
{
lean_dec(v_x_979_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_1001_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_998_; 
v___x_993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_993_, 0, v_a_974_);
v___x_994_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_994_, 0, v_requestStream_975_);
lean_ctor_set(v___x_994_, 1, v_response_976_);
lean_ctor_set(v___x_994_, 2, v_responseBody_977_);
lean_ctor_set(v___x_994_, 3, v___x_993_);
lean_ctor_set(v___x_994_, 4, v_continueAnswer_978_);
v___x_995_ = lean_box(0);
v___x_996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_994_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
if (v_isShared_992_ == 0)
{
lean_ctor_set(v___x_991_, 0, v___x_996_);
v___x_998_ = v___x_991_;
goto v_reusejp_997_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v___x_996_);
v___x_998_ = v_reuseFailAlloc_1000_;
goto v_reusejp_997_;
}
v_reusejp_997_:
{
lean_object* v___x_999_; 
v___x_999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_999_, 0, v___x_998_);
return v___x_999_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3___boxed(lean_object* v_a_1003_, lean_object* v_requestStream_1004_, lean_object* v_response_1005_, lean_object* v_responseBody_1006_, lean_object* v_continueAnswer_1007_, lean_object* v_x_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3(v_a_1003_, v_requestStream_1004_, v_response_1005_, v_responseBody_1006_, v_continueAnswer_1007_, v_x_1008_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4(lean_object* v_requestStream_1011_, lean_object* v_response_1012_, lean_object* v_responseBody_1013_, lean_object* v_continueAnswer_1014_, lean_object* v_toFunctor_1015_, lean_object* v___x_1016_, lean_object* v_x_1017_){
_start:
{
if (lean_obj_tag(v_x_1017_) == 0)
{
lean_object* v_a_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1027_; 
lean_dec(v___x_1016_);
lean_dec_ref(v_toFunctor_1015_);
lean_dec(v_continueAnswer_1014_);
lean_dec(v_responseBody_1013_);
lean_dec_ref(v_response_1012_);
lean_dec_ref(v_requestStream_1011_);
v_a_1019_ = lean_ctor_get(v_x_1017_, 0);
v_isSharedCheck_1027_ = !lean_is_exclusive(v_x_1017_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1021_ = v_x_1017_;
v_isShared_1022_ = v_isSharedCheck_1027_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_a_1019_);
lean_dec(v_x_1017_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1027_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v___x_1024_; 
if (v_isShared_1022_ == 0)
{
v___x_1024_ = v___x_1021_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_a_1019_);
v___x_1024_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
lean_object* v___x_1025_; 
v___x_1025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1024_);
return v___x_1025_;
}
}
}
else
{
lean_object* v_a_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1043_; 
v_a_1028_ = lean_ctor_get(v_x_1017_, 0);
v_isSharedCheck_1043_ = !lean_is_exclusive(v_x_1017_);
if (v_isSharedCheck_1043_ == 0)
{
v___x_1030_ = v_x_1017_;
v_isShared_1031_ = v_isSharedCheck_1043_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_a_1028_);
lean_dec(v_x_1017_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1043_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___f_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; uint8_t v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1039_; 
lean_inc_ref(v_response_1012_);
lean_inc(v_a_1028_);
v___f_1032_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__3___boxed), 7, 5);
lean_closure_set(v___f_1032_, 0, v_a_1028_);
lean_closure_set(v___f_1032_, 1, v_requestStream_1011_);
lean_closure_set(v___f_1032_, 2, v_response_1012_);
lean_closure_set(v___f_1032_, 3, v_responseBody_1013_);
lean_closure_set(v___f_1032_, 4, v_continueAnswer_1014_);
v___x_1033_ = lean_alloc_closure((void*)(l_Functor_discard), 4, 3);
lean_closure_set(v___x_1033_, 0, lean_box(0));
lean_closure_set(v___x_1033_, 1, lean_box(0));
lean_closure_set(v___x_1033_, 2, v_toFunctor_1015_);
v___x_1034_ = lean_alloc_closure((void*)(l_Std_Channel_send___boxed), 4, 2);
lean_closure_set(v___x_1034_, 0, lean_box(0));
lean_closure_set(v___x_1034_, 1, v_response_1012_);
v___x_1035_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_1035_, 0, lean_box(0));
lean_closure_set(v___x_1035_, 1, lean_box(0));
lean_closure_set(v___x_1035_, 2, lean_box(0));
lean_closure_set(v___x_1035_, 3, v___x_1033_);
lean_closure_set(v___x_1035_, 4, v___x_1034_);
v___x_1036_ = 0;
lean_inc(v___x_1016_);
v___x_1037_ = l_BaseIO_chainTask___redArg(v_a_1028_, v___x_1035_, v___x_1016_, v___x_1036_);
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 0, v___x_1037_);
v___x_1039_ = v___x_1030_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v___x_1037_);
v___x_1039_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1039_);
v___x_1041_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1016_, v___x_1036_, v___x_1040_, v___f_1032_);
return v___x_1041_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4___boxed(lean_object* v_requestStream_1044_, lean_object* v_response_1045_, lean_object* v_responseBody_1046_, lean_object* v_continueAnswer_1047_, lean_object* v_toFunctor_1048_, lean_object* v___x_1049_, lean_object* v_x_1050_, lean_object* v___y_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4(v_requestStream_1044_, v_response_1045_, v_responseBody_1046_, v_continueAnswer_1047_, v_toFunctor_1048_, v___x_1049_, v_x_1050_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__5(lean_object* v_x_1053_){
_start:
{
if (lean_obj_tag(v_x_1053_) == 0)
{
lean_object* v_a_1054_; lean_object* v___x_1055_; 
v_a_1054_ = lean_ctor_get(v_x_1053_, 0);
lean_inc(v_a_1054_);
lean_dec_ref_known(v_x_1053_, 1);
v___x_1055_ = lean_task_pure(v_a_1054_);
return v___x_1055_;
}
else
{
lean_object* v_a_1056_; 
v_a_1056_ = lean_ctor_get(v_x_1053_, 0);
lean_inc_ref(v_a_1056_);
lean_dec_ref_known(v_x_1053_, 1);
return v_a_1056_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6(lean_object* v_a_1057_, lean_object* v_x_1058_){
_start:
{
if (lean_obj_tag(v_x_1058_) == 0)
{
uint8_t v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
lean_dec_ref_known(v_x_1058_, 1);
v___x_1060_ = 0;
v___x_1061_ = lean_box(0);
v___x_1062_ = lean_box(v___x_1060_);
v___x_1063_ = l_Std_Channel_send___redArg(v_a_1057_, v___x_1062_);
lean_dec_ref(v___x_1063_);
return v___x_1061_;
}
else
{
lean_object* v_a_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; 
v_a_1064_ = lean_ctor_get(v_x_1058_, 0);
lean_inc(v_a_1064_);
lean_dec_ref_known(v_x_1058_, 1);
v___x_1065_ = lean_box(0);
v___x_1066_ = l_Std_Channel_send___redArg(v_a_1057_, v_a_1064_);
lean_dec_ref(v___x_1066_);
return v___x_1065_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6___boxed(lean_object* v_a_1067_, lean_object* v_x_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6(v_a_1067_, v_x_1068_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7(lean_object* v_live_1071_, lean_object* v_a_1072_, lean_object* v_x_1073_){
_start:
{
if (lean_obj_tag(v_x_1073_) == 0)
{
lean_object* v_a_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1083_; 
lean_dec_ref(v_a_1072_);
lean_dec_ref(v_live_1071_);
v_a_1075_ = lean_ctor_get(v_x_1073_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v_x_1073_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1077_ = v_x_1073_;
v_isShared_1078_ = v_isSharedCheck_1083_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_a_1075_);
lean_dec(v_x_1073_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1083_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v___x_1080_; 
if (v_isShared_1078_ == 0)
{
v___x_1080_ = v___x_1077_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v_a_1075_);
v___x_1080_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v___x_1081_; 
v___x_1081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1080_);
return v___x_1081_;
}
}
}
else
{
lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1106_; 
v_isSharedCheck_1106_ = !lean_is_exclusive(v_x_1073_);
if (v_isSharedCheck_1106_ == 0)
{
lean_object* v_unused_1107_; 
v_unused_1107_ = lean_ctor_get(v_x_1073_, 0);
lean_dec(v_unused_1107_);
v___x_1085_ = v_x_1073_;
v_isShared_1086_ = v_isSharedCheck_1106_;
goto v_resetjp_1084_;
}
else
{
lean_dec(v_x_1073_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1106_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v_requestStream_1087_; lean_object* v_response_1088_; lean_object* v_responseBody_1089_; lean_object* v_handlerTask_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1104_; 
v_requestStream_1087_ = lean_ctor_get(v_live_1071_, 0);
v_response_1088_ = lean_ctor_get(v_live_1071_, 1);
v_responseBody_1089_ = lean_ctor_get(v_live_1071_, 2);
v_handlerTask_1090_ = lean_ctor_get(v_live_1071_, 3);
v_isSharedCheck_1104_ = !lean_is_exclusive(v_live_1071_);
if (v_isSharedCheck_1104_ == 0)
{
lean_object* v_unused_1105_; 
v_unused_1105_ = lean_ctor_get(v_live_1071_, 4);
lean_dec(v_unused_1105_);
v___x_1092_ = v_live_1071_;
v_isShared_1093_ = v_isSharedCheck_1104_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_handlerTask_1090_);
lean_inc(v_responseBody_1089_);
lean_inc(v_response_1088_);
lean_inc(v_requestStream_1087_);
lean_dec(v_live_1071_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1104_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___x_1094_; lean_object* v___x_1096_; 
v___x_1094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1094_, 0, v_a_1072_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v___x_1094_);
v___x_1096_ = v___x_1092_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_requestStream_1087_);
lean_ctor_set(v_reuseFailAlloc_1103_, 1, v_response_1088_);
lean_ctor_set(v_reuseFailAlloc_1103_, 2, v_responseBody_1089_);
lean_ctor_set(v_reuseFailAlloc_1103_, 3, v_handlerTask_1090_);
lean_ctor_set(v_reuseFailAlloc_1103_, 4, v___x_1094_);
v___x_1096_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1100_; 
v___x_1097_ = lean_box(0);
v___x_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1096_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 0, v___x_1098_);
v___x_1100_ = v___x_1085_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1098_);
v___x_1100_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
lean_object* v___x_1101_; 
v___x_1101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1100_);
return v___x_1101_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7___boxed(lean_object* v_live_1108_, lean_object* v_a_1109_, lean_object* v_x_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v_res_1112_; 
v_res_1112_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7(v_live_1108_, v_a_1109_, v_x_1110_);
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8(lean_object* v___f_1113_, lean_object* v___x_1114_, lean_object* v___f_1115_, lean_object* v_x_1116_){
_start:
{
if (lean_obj_tag(v_x_1116_) == 0)
{
lean_object* v_a_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1126_; 
lean_dec_ref(v___f_1115_);
lean_dec(v___x_1114_);
lean_dec_ref(v___f_1113_);
v_a_1118_ = lean_ctor_get(v_x_1116_, 0);
v_isSharedCheck_1126_ = !lean_is_exclusive(v_x_1116_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1120_ = v_x_1116_;
v_isShared_1121_ = v_isSharedCheck_1126_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_a_1118_);
lean_dec(v_x_1116_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1126_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1123_; 
if (v_isShared_1121_ == 0)
{
v___x_1123_ = v___x_1120_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_a_1118_);
v___x_1123_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
lean_object* v___x_1124_; 
v___x_1124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1123_);
return v___x_1124_;
}
}
}
else
{
lean_object* v_a_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1138_; 
v_a_1127_ = lean_ctor_get(v_x_1116_, 0);
v_isSharedCheck_1138_ = !lean_is_exclusive(v_x_1116_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1129_ = v_x_1116_;
v_isShared_1130_ = v_isSharedCheck_1138_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_a_1127_);
lean_dec(v_x_1116_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1138_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
uint8_t v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1134_; 
v___x_1131_ = 0;
lean_inc(v___x_1114_);
v___x_1132_ = l_BaseIO_chainTask___redArg(v_a_1127_, v___f_1113_, v___x_1114_, v___x_1131_);
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 0, v___x_1132_);
v___x_1134_ = v___x_1129_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v___x_1132_);
v___x_1134_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1134_);
v___x_1136_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1114_, v___x_1131_, v___x_1135_, v___f_1115_);
return v___x_1136_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8___boxed(lean_object* v___f_1139_, lean_object* v___x_1140_, lean_object* v___f_1141_, lean_object* v_x_1142_, lean_object* v___y_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8(v___f_1139_, v___x_1140_, v___f_1141_, v_x_1142_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9(lean_object* v_inst_1145_, lean_object* v_env_1146_, lean_object* v_live_1147_, lean_object* v_head_1148_, lean_object* v___f_1149_, lean_object* v_x_1150_){
_start:
{
if (lean_obj_tag(v_x_1150_) == 0)
{
lean_object* v_a_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1160_; 
lean_dec_ref(v___f_1149_);
lean_dec_ref(v_head_1148_);
lean_dec_ref(v_live_1147_);
lean_dec_ref(v_env_1146_);
lean_dec_ref(v_inst_1145_);
v_a_1152_ = lean_ctor_get(v_x_1150_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v_x_1150_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1154_ = v_x_1150_;
v_isShared_1155_ = v_isSharedCheck_1160_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_a_1152_);
lean_dec(v_x_1150_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1160_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1157_; 
if (v_isShared_1155_ == 0)
{
v___x_1157_ = v___x_1154_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_a_1152_);
v___x_1157_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
lean_object* v___x_1158_; 
v___x_1158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
return v___x_1158_;
}
}
}
else
{
lean_object* v_a_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1182_; 
v_a_1161_ = lean_ctor_get(v_x_1150_, 0);
v_isSharedCheck_1182_ = !lean_is_exclusive(v_x_1150_);
if (v_isSharedCheck_1182_ == 0)
{
v___x_1163_ = v_x_1150_;
v_isShared_1164_ = v_isSharedCheck_1182_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_a_1161_);
lean_dec(v_x_1150_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1182_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v_onContinue_1165_; lean_object* v_handler_1166_; lean_object* v___f_1167_; lean_object* v___f_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___f_1171_; uint8_t v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1178_; 
v_onContinue_1165_ = lean_ctor_get(v_inst_1145_, 3);
lean_inc_ref(v_onContinue_1165_);
lean_dec_ref(v_inst_1145_);
v_handler_1166_ = lean_ctor_get(v_env_1146_, 0);
lean_inc(v_handler_1166_);
lean_dec_ref(v_env_1146_);
lean_inc(v_a_1161_);
v___f_1167_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_1167_, 0, v_a_1161_);
v___f_1168_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_1168_, 0, v_live_1147_);
lean_closure_set(v___f_1168_, 1, v_a_1161_);
v___x_1169_ = lean_apply_2(v_onContinue_1165_, v_handler_1166_, v_head_1148_);
v___x_1170_ = lean_unsigned_to_nat(0u);
v___f_1171_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_1171_, 0, v___f_1167_);
lean_closure_set(v___f_1171_, 1, v___x_1170_);
lean_closure_set(v___f_1171_, 2, v___f_1168_);
v___x_1172_ = 0;
v___x_1173_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1173_, 0, lean_box(0));
lean_closure_set(v___x_1173_, 1, v___x_1169_);
v___x_1174_ = lean_io_as_task(v___x_1173_, v___x_1170_);
v___x_1175_ = 1;
v___x_1176_ = lean_task_bind(v___x_1174_, v___f_1149_, v___x_1170_, v___x_1175_);
if (v_isShared_1164_ == 0)
{
lean_ctor_set(v___x_1163_, 0, v___x_1176_);
v___x_1178_ = v___x_1163_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v___x_1176_);
v___x_1178_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
v___x_1180_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1170_, v___x_1172_, v___x_1179_, v___f_1171_);
return v___x_1180_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9___boxed(lean_object* v_inst_1183_, lean_object* v_env_1184_, lean_object* v_live_1185_, lean_object* v_head_1186_, lean_object* v___f_1187_, lean_object* v_x_1188_, lean_object* v___y_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9(v_inst_1183_, v_env_1184_, v_live_1185_, v_head_1186_, v___f_1187_, v_x_1188_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10(lean_object* v_live_1191_, lean_object* v_x_1192_){
_start:
{
if (lean_obj_tag(v_x_1192_) == 0)
{
lean_object* v_a_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1202_; 
lean_dec_ref(v_live_1191_);
v_a_1194_ = lean_ctor_get(v_x_1192_, 0);
v_isSharedCheck_1202_ = !lean_is_exclusive(v_x_1192_);
if (v_isSharedCheck_1202_ == 0)
{
v___x_1196_ = v_x_1192_;
v_isShared_1197_ = v_isSharedCheck_1202_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_a_1194_);
lean_dec(v_x_1192_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1202_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1199_; 
if (v_isShared_1197_ == 0)
{
v___x_1199_ = v___x_1196_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v_a_1194_);
v___x_1199_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
lean_object* v___x_1200_; 
v___x_1200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1199_);
return v___x_1200_;
}
}
}
else
{
lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1212_; 
v_isSharedCheck_1212_ = !lean_is_exclusive(v_x_1192_);
if (v_isSharedCheck_1212_ == 0)
{
lean_object* v_unused_1213_; 
v_unused_1213_ = lean_ctor_get(v_x_1192_, 0);
lean_dec(v_unused_1213_);
v___x_1204_ = v_x_1192_;
v_isShared_1205_ = v_isSharedCheck_1212_;
goto v_resetjp_1203_;
}
else
{
lean_dec(v_x_1192_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1212_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1209_; 
v___x_1206_ = lean_box(0);
v___x_1207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1207_, 0, v_live_1191_);
lean_ctor_set(v___x_1207_, 1, v___x_1206_);
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 0, v___x_1207_);
v___x_1209_ = v___x_1204_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1207_);
v___x_1209_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
lean_object* v___x_1210_; 
v___x_1210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
return v___x_1210_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed(lean_object* v_live_1214_, lean_object* v_x_1215_, lean_object* v___y_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10(v_live_1214_, v_x_1215_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11(lean_object* v___x_1218_, lean_object* v___y_1219_){
_start:
{
lean_object* v___x_1221_; lean_object* v_pendingProducer_1222_; lean_object* v_pendingConsumer_1223_; lean_object* v_interestWaiter_1224_; lean_object* v_closedWaiter_1225_; lean_object* v_ended_1226_; lean_object* v_pendingIncomplete_1227_; uint8_t v_closeAfterProducer_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1237_; 
v___x_1221_ = lean_st_ref_take(v___y_1219_);
v_pendingProducer_1222_ = lean_ctor_get(v___x_1221_, 0);
v_pendingConsumer_1223_ = lean_ctor_get(v___x_1221_, 1);
v_interestWaiter_1224_ = lean_ctor_get(v___x_1221_, 2);
v_closedWaiter_1225_ = lean_ctor_get(v___x_1221_, 3);
v_ended_1226_ = lean_ctor_get(v___x_1221_, 4);
v_pendingIncomplete_1227_ = lean_ctor_get(v___x_1221_, 6);
v_closeAfterProducer_1228_ = lean_ctor_get_uint8(v___x_1221_, sizeof(void*)*7);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1221_);
if (v_isSharedCheck_1237_ == 0)
{
lean_object* v_unused_1238_; 
v_unused_1238_ = lean_ctor_get(v___x_1221_, 5);
lean_dec(v_unused_1238_);
v___x_1230_ = v___x_1221_;
v_isShared_1231_ = v_isSharedCheck_1237_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_pendingIncomplete_1227_);
lean_inc(v_ended_1226_);
lean_inc(v_closedWaiter_1225_);
lean_inc(v_interestWaiter_1224_);
lean_inc(v_pendingConsumer_1223_);
lean_inc(v_pendingProducer_1222_);
lean_dec(v___x_1221_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1237_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1233_; 
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 5, v___x_1218_);
v___x_1233_ = v___x_1230_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_pendingProducer_1222_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_pendingConsumer_1223_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_interestWaiter_1224_);
lean_ctor_set(v_reuseFailAlloc_1236_, 3, v_closedWaiter_1225_);
lean_ctor_set(v_reuseFailAlloc_1236_, 4, v_ended_1226_);
lean_ctor_set(v_reuseFailAlloc_1236_, 5, v___x_1218_);
lean_ctor_set(v_reuseFailAlloc_1236_, 6, v_pendingIncomplete_1227_);
lean_ctor_set_uint8(v_reuseFailAlloc_1236_, sizeof(void*)*7, v_closeAfterProducer_1228_);
v___x_1233_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1234_ = lean_st_ref_put(v___y_1219_, v___x_1233_);
v___x_1235_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_1235_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11___boxed(lean_object* v___x_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_){
_start:
{
lean_object* v_res_1242_; 
v_res_1242_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11(v___x_1239_, v___y_1240_);
lean_dec(v___y_1240_);
return v_res_1242_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13(lean_object* v_env_1243_, lean_object* v_inst_1244_, lean_object* v_x_1245_){
_start:
{
if (lean_obj_tag(v_x_1245_) == 0)
{
lean_object* v_a_1247_; lean_object* v_handler_1248_; lean_object* v___x_1249_; 
v_a_1247_ = lean_ctor_get(v_x_1245_, 0);
lean_inc(v_a_1247_);
lean_dec_ref_known(v_x_1245_, 1);
v_handler_1248_ = lean_ctor_get(v_env_1243_, 0);
lean_inc(v_handler_1248_);
lean_dec_ref(v_env_1243_);
v___x_1249_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_1244_, v_handler_1248_, v_a_1247_);
return v___x_1249_;
}
else
{
lean_object* v___x_1250_; 
lean_dec_ref(v_inst_1244_);
lean_dec_ref(v_env_1243_);
v___x_1250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1250_, 0, v_x_1245_);
return v___x_1250_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13___boxed(lean_object* v_env_1251_, lean_object* v_inst_1252_, lean_object* v_x_1253_, lean_object* v___y_1254_){
_start:
{
lean_object* v_res_1255_; 
v_res_1255_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13(v_env_1251_, v_inst_1252_, v_x_1253_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14(lean_object* v_live_1256_, lean_object* v_a_1257_, lean_object* v_x_1258_){
_start:
{
if (lean_obj_tag(v_x_1258_) == 0)
{
lean_object* v_a_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1268_; 
lean_dec_ref(v_a_1257_);
lean_dec_ref(v_live_1256_);
v_a_1260_ = lean_ctor_get(v_x_1258_, 0);
v_isSharedCheck_1268_ = !lean_is_exclusive(v_x_1258_);
if (v_isSharedCheck_1268_ == 0)
{
v___x_1262_ = v_x_1258_;
v_isShared_1263_ = v_isSharedCheck_1268_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_a_1260_);
lean_dec(v_x_1258_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1268_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v___x_1265_; 
if (v_isShared_1263_ == 0)
{
v___x_1265_ = v___x_1262_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v_a_1260_);
v___x_1265_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
lean_object* v___x_1266_; 
v___x_1266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1265_);
return v___x_1266_;
}
}
}
else
{
lean_object* v_a_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1291_; 
v_a_1269_ = lean_ctor_get(v_x_1258_, 0);
v_isSharedCheck_1291_ = !lean_is_exclusive(v_x_1258_);
if (v_isSharedCheck_1291_ == 0)
{
v___x_1271_ = v_x_1258_;
v_isShared_1272_ = v_isSharedCheck_1291_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_a_1269_);
lean_dec(v_x_1258_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1291_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v_responseBody_1273_; lean_object* v_handlerTask_1274_; lean_object* v_continueAnswer_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1288_; 
v_responseBody_1273_ = lean_ctor_get(v_live_1256_, 2);
v_handlerTask_1274_ = lean_ctor_get(v_live_1256_, 3);
v_continueAnswer_1275_ = lean_ctor_get(v_live_1256_, 4);
v_isSharedCheck_1288_ = !lean_is_exclusive(v_live_1256_);
if (v_isSharedCheck_1288_ == 0)
{
lean_object* v_unused_1289_; lean_object* v_unused_1290_; 
v_unused_1289_ = lean_ctor_get(v_live_1256_, 1);
lean_dec(v_unused_1289_);
v_unused_1290_ = lean_ctor_get(v_live_1256_, 0);
lean_dec(v_unused_1290_);
v___x_1277_ = v_live_1256_;
v_isShared_1278_ = v_isSharedCheck_1288_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_continueAnswer_1275_);
lean_inc(v_handlerTask_1274_);
lean_inc(v_responseBody_1273_);
lean_dec(v_live_1256_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1288_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
lean_object* v___x_1280_; 
if (v_isShared_1278_ == 0)
{
lean_ctor_set(v___x_1277_, 1, v_a_1269_);
lean_ctor_set(v___x_1277_, 0, v_a_1257_);
v___x_1280_ = v___x_1277_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v_a_1257_);
lean_ctor_set(v_reuseFailAlloc_1287_, 1, v_a_1269_);
lean_ctor_set(v_reuseFailAlloc_1287_, 2, v_responseBody_1273_);
lean_ctor_set(v_reuseFailAlloc_1287_, 3, v_handlerTask_1274_);
lean_ctor_set(v_reuseFailAlloc_1287_, 4, v_continueAnswer_1275_);
v___x_1280_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1284_; 
v___x_1281_ = lean_box(0);
v___x_1282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1280_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 0, v___x_1282_);
v___x_1284_ = v___x_1271_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v___x_1282_);
v___x_1284_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
lean_object* v___x_1285_; 
v___x_1285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
return v___x_1285_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14___boxed(lean_object* v_live_1292_, lean_object* v_a_1293_, lean_object* v_x_1294_, lean_object* v___y_1295_){
_start:
{
lean_object* v_res_1296_; 
v_res_1296_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14(v_live_1292_, v_a_1293_, v_x_1294_);
return v_res_1296_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12(lean_object* v_live_1297_, lean_object* v_x_1298_){
_start:
{
if (lean_obj_tag(v_x_1298_) == 0)
{
lean_object* v_a_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1308_; 
lean_dec_ref(v_live_1297_);
v_a_1300_ = lean_ctor_get(v_x_1298_, 0);
v_isSharedCheck_1308_ = !lean_is_exclusive(v_x_1298_);
if (v_isSharedCheck_1308_ == 0)
{
v___x_1302_ = v_x_1298_;
v_isShared_1303_ = v_isSharedCheck_1308_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_a_1300_);
lean_dec(v_x_1298_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1308_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1305_; 
if (v_isShared_1303_ == 0)
{
v___x_1305_ = v___x_1302_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_a_1300_);
v___x_1305_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
lean_object* v___x_1306_; 
v___x_1306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1306_, 0, v___x_1305_);
return v___x_1306_;
}
}
}
else
{
lean_object* v_a_1309_; lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1323_; 
v_a_1309_ = lean_ctor_get(v_x_1298_, 0);
v_isSharedCheck_1323_ = !lean_is_exclusive(v_x_1298_);
if (v_isSharedCheck_1323_ == 0)
{
v___x_1311_ = v_x_1298_;
v_isShared_1312_ = v_isSharedCheck_1323_;
goto v_resetjp_1310_;
}
else
{
lean_inc(v_a_1309_);
lean_dec(v_x_1298_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1323_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
lean_object* v___f_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; uint8_t v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1319_; 
v___f_1313_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__14___boxed), 4, 2);
lean_closure_set(v___f_1313_, 0, v_live_1297_);
lean_closure_set(v___f_1313_, 1, v_a_1309_);
v___x_1314_ = lean_box(0);
v___x_1315_ = lean_unsigned_to_nat(0u);
v___x_1316_ = 0;
v___x_1317_ = l_Std_CloseableChannel_new___redArg(v___x_1314_);
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 0, v___x_1317_);
v___x_1319_ = v___x_1311_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v___x_1317_);
v___x_1319_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1319_);
v___x_1321_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1315_, v___x_1316_, v___x_1320_, v___f_1313_);
return v___x_1321_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12___boxed(lean_object* v_live_1324_, lean_object* v_x_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12(v_live_1324_, v_x_1325_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(lean_object* v_requestStream_1328_, lean_object* v_response_1329_, lean_object* v_handlerTask_1330_, lean_object* v_continueAnswer_1331_, lean_object* v_____r_1332_){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; 
v___x_1334_ = lean_box(0);
v___x_1335_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1335_, 0, v_requestStream_1328_);
lean_ctor_set(v___x_1335_, 1, v_response_1329_);
lean_ctor_set(v___x_1335_, 2, v___x_1334_);
lean_ctor_set(v___x_1335_, 3, v_handlerTask_1330_);
lean_ctor_set(v___x_1335_, 4, v_continueAnswer_1331_);
v___x_1336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1336_, 0, v___x_1335_);
lean_ctor_set(v___x_1336_, 1, v___x_1334_);
v___x_1337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1336_);
v___x_1338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1337_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15___boxed(lean_object* v_requestStream_1339_, lean_object* v_response_1340_, lean_object* v_handlerTask_1341_, lean_object* v_continueAnswer_1342_, lean_object* v_____r_1343_, lean_object* v___y_1344_){
_start:
{
lean_object* v_res_1345_; 
v_res_1345_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(v_requestStream_1339_, v_response_1340_, v_handlerTask_1341_, v_continueAnswer_1342_, v_____r_1343_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17(lean_object* v_close_1346_, lean_object* v_val_1347_, lean_object* v___f_1348_, lean_object* v___f_1349_, lean_object* v_x_1350_){
_start:
{
if (lean_obj_tag(v_x_1350_) == 0)
{
lean_object* v_a_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1360_; 
lean_dec_ref(v___f_1349_);
lean_dec_ref(v___f_1348_);
lean_dec(v_val_1347_);
lean_dec_ref(v_close_1346_);
v_a_1352_ = lean_ctor_get(v_x_1350_, 0);
v_isSharedCheck_1360_ = !lean_is_exclusive(v_x_1350_);
if (v_isSharedCheck_1360_ == 0)
{
v___x_1354_ = v_x_1350_;
v_isShared_1355_ = v_isSharedCheck_1360_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_a_1352_);
lean_dec(v_x_1350_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1360_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___x_1357_; 
if (v_isShared_1355_ == 0)
{
v___x_1357_ = v___x_1354_;
goto v_reusejp_1356_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v_a_1352_);
v___x_1357_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1356_;
}
v_reusejp_1356_:
{
lean_object* v___x_1358_; 
v___x_1358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1357_);
return v___x_1358_;
}
}
}
else
{
lean_object* v_a_1361_; uint8_t v___x_1362_; 
v_a_1361_ = lean_ctor_get(v_x_1350_, 0);
lean_inc(v_a_1361_);
lean_dec_ref_known(v_x_1350_, 1);
v___x_1362_ = lean_unbox(v_a_1361_);
if (v___x_1362_ == 0)
{
lean_object* v___x_1363_; lean_object* v___x_1364_; uint8_t v___x_1365_; lean_object* v___x_1366_; 
lean_dec_ref(v___f_1349_);
v___x_1363_ = lean_unsigned_to_nat(0u);
v___x_1364_ = lean_apply_2(v_close_1346_, v_val_1347_, lean_box(0));
v___x_1365_ = lean_unbox(v_a_1361_);
lean_dec(v_a_1361_);
v___x_1366_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1363_, v___x_1365_, v___x_1364_, v___f_1348_);
return v___x_1366_;
}
else
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
lean_dec(v_a_1361_);
lean_dec_ref(v___f_1348_);
lean_dec(v_val_1347_);
lean_dec_ref(v_close_1346_);
v___x_1367_ = lean_box(0);
v___x_1368_ = lean_apply_2(v___f_1349_, v___x_1367_, lean_box(0));
return v___x_1368_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17___boxed(lean_object* v_close_1369_, lean_object* v_val_1370_, lean_object* v___f_1371_, lean_object* v___f_1372_, lean_object* v_x_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_res_1375_; 
v_res_1375_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17(v_close_1369_, v_val_1370_, v___f_1371_, v___f_1372_, v_x_1373_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(lean_object* v_live_1376_, lean_object* v_____r_1377_){
_start:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v___x_1379_ = lean_box(0);
v___x_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1380_, 0, v_live_1376_);
lean_ctor_set(v___x_1380_, 1, v___x_1379_);
v___x_1381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1380_);
v___x_1382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
return v___x_1382_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed(lean_object* v_live_1383_, lean_object* v_____r_1384_, lean_object* v___y_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(v_live_1383_, v_____r_1384_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18(lean_object* v_inst_1387_, lean_object* v_____do__lift_1388_){
_start:
{
if (lean_obj_tag(v_____do__lift_1388_) == 1)
{
lean_object* v_a_1390_; lean_object* v_close_1391_; lean_object* v_body_1392_; lean_object* v___x_1393_; 
v_a_1390_ = lean_ctor_get(v_____do__lift_1388_, 0);
lean_inc(v_a_1390_);
lean_dec_ref_known(v_____do__lift_1388_, 1);
v_close_1391_ = lean_ctor_get(v_inst_1387_, 1);
lean_inc_ref(v_close_1391_);
lean_dec_ref(v_inst_1387_);
v_body_1392_ = lean_ctor_get(v_a_1390_, 1);
lean_inc(v_body_1392_);
lean_dec(v_a_1390_);
v___x_1393_ = lean_apply_2(v_close_1391_, v_body_1392_, lean_box(0));
return v___x_1393_;
}
else
{
lean_object* v___x_1394_; 
lean_dec_ref(v_____do__lift_1388_);
lean_dec_ref(v_inst_1387_);
v___x_1394_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
return v___x_1394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18___boxed(lean_object* v_inst_1395_, lean_object* v_____do__lift_1396_, lean_object* v___y_1397_){
_start:
{
lean_object* v_res_1398_; 
v_res_1398_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18(v_inst_1395_, v_____do__lift_1396_);
return v_res_1398_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3(void){
_start:
{
lean_object* v___x_1402_; 
v___x_1402_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_1402_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4(void){
_start:
{
lean_object* v___x_1403_; 
v___x_1403_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v___x_1403_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8(void){
_start:
{
lean_object* v___x_1409_; lean_object* v___f_1410_; lean_object* v___f_1411_; 
v___x_1409_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4);
v___f_1410_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__7));
v___f_1411_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1411_, 0, v___f_1410_);
lean_closure_set(v___f_1411_, 1, v___x_1409_);
return v___f_1411_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(lean_object* v_inst_1413_, lean_object* v_inst_1414_, lean_object* v_inst_1415_, lean_object* v_env_1416_, lean_object* v_live_1417_, lean_object* v_x_1418_){
_start:
{
lean_object* v___x_1420_; 
v___x_1420_ = l_instMonadBaseIO;
switch(lean_obj_tag(v_x_1418_))
{
case 0:
{
lean_object* v_data_1421_; lean_object* v_outbox_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
lean_dec_ref(v_inst_1415_);
v_data_1421_ = lean_ctor_get(v_x_1418_, 0);
lean_inc_ref(v_data_1421_);
lean_dec_ref_known(v_x_1418_, 1);
v_outbox_1422_ = lean_ctor_get(v_env_1416_, 4);
v___x_1423_ = lean_unsigned_to_nat(65536u);
lean_inc_ref(v_outbox_1422_);
v___x_1424_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_push___boxed), 6, 5);
lean_closure_set(v___x_1424_, 0, lean_box(0));
lean_closure_set(v___x_1424_, 1, v_inst_1413_);
lean_closure_set(v___x_1424_, 2, v_outbox_1422_);
lean_closure_set(v___x_1424_, 3, v_data_1421_);
lean_closure_set(v___x_1424_, 4, v___x_1423_);
v___x_1425_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_1414_, v_env_1416_, v_live_1417_, v___x_1424_);
return v___x_1425_;
}
case 1:
{
lean_object* v_outbox_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1413_);
v_outbox_1426_ = lean_ctor_get(v_env_1416_, 4);
lean_inc_ref(v_outbox_1426_);
v___x_1427_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitWritten___boxed), 3, 2);
lean_closure_set(v___x_1427_, 0, lean_box(0));
lean_closure_set(v___x_1427_, 1, v_outbox_1426_);
v___x_1428_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_1414_, v_env_1416_, v_live_1417_, v___x_1427_);
return v___x_1428_;
}
case 2:
{
lean_object* v_outbox_1429_; lean_object* v___f_1430_; lean_object* v___f_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; 
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1413_);
v_outbox_1429_ = lean_ctor_get(v_env_1416_, 4);
v___f_1430_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__0));
lean_inc_ref_n(v_outbox_1429_, 2);
v___f_1431_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1431_, 0, v_outbox_1429_);
lean_closure_set(v___f_1431_, 1, v___f_1430_);
v___x_1432_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___boxed), 3, 2);
lean_closure_set(v___x_1432_, 0, lean_box(0));
lean_closure_set(v___x_1432_, 1, v_outbox_1429_);
v___x_1433_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_1433_, 0, lean_box(0));
lean_closure_set(v___x_1433_, 1, lean_box(0));
lean_closure_set(v___x_1433_, 2, lean_box(0));
lean_closure_set(v___x_1433_, 3, v___x_1432_);
lean_closure_set(v___x_1433_, 4, v___f_1431_);
v___x_1434_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg(v_inst_1414_, v_env_1416_, v_live_1417_, v___x_1433_);
return v___x_1434_;
}
case 3:
{
lean_object* v_toApplicative_1435_; lean_object* v_toFunctor_1436_; lean_object* v_head_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1464_; 
v_toApplicative_1435_ = lean_ctor_get(v___x_1420_, 0);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1413_);
v_toFunctor_1436_ = lean_ctor_get(v_toApplicative_1435_, 0);
v_head_1437_ = lean_ctor_get(v_x_1418_, 0);
v_isSharedCheck_1464_ = !lean_is_exclusive(v_x_1418_);
if (v_isSharedCheck_1464_ == 0)
{
v___x_1439_ = v_x_1418_;
v_isShared_1440_ = v_isSharedCheck_1464_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_head_1437_);
lean_dec(v_x_1418_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1464_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v_onRequest_1441_; lean_object* v_handler_1442_; lean_object* v_extensions_1443_; lean_object* v_connectionContext_1444_; lean_object* v_requestStream_1445_; lean_object* v_response_1446_; lean_object* v_responseBody_1447_; lean_object* v_continueAnswer_1448_; lean_object* v___f_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___f_1453_; uint8_t v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; uint8_t v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1460_; 
v_onRequest_1441_ = lean_ctor_get(v_inst_1414_, 1);
lean_inc_ref(v_onRequest_1441_);
lean_dec_ref(v_inst_1414_);
v_handler_1442_ = lean_ctor_get(v_env_1416_, 0);
lean_inc(v_handler_1442_);
v_extensions_1443_ = lean_ctor_get(v_env_1416_, 2);
lean_inc(v_extensions_1443_);
v_connectionContext_1444_ = lean_ctor_get(v_env_1416_, 6);
lean_inc_ref(v_connectionContext_1444_);
lean_dec_ref(v_env_1416_);
v_requestStream_1445_ = lean_ctor_get(v_live_1417_, 0);
lean_inc_ref_n(v_requestStream_1445_, 2);
v_response_1446_ = lean_ctor_get(v_live_1417_, 1);
lean_inc_ref(v_response_1446_);
v_responseBody_1447_ = lean_ctor_get(v_live_1417_, 2);
lean_inc(v_responseBody_1447_);
v_continueAnswer_1448_ = lean_ctor_get(v_live_1417_, 4);
lean_inc(v_continueAnswer_1448_);
lean_dec_ref(v_live_1417_);
v___f_1449_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__1));
v___x_1450_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1450_, 0, v_head_1437_);
lean_ctor_set(v___x_1450_, 1, v_requestStream_1445_);
lean_ctor_set(v___x_1450_, 2, v_extensions_1443_);
v___x_1451_ = lean_apply_3(v_onRequest_1441_, v_handler_1442_, v___x_1450_, v_connectionContext_1444_);
v___x_1452_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_toFunctor_1436_);
v___f_1453_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__4___boxed), 8, 6);
lean_closure_set(v___f_1453_, 0, v_requestStream_1445_);
lean_closure_set(v___f_1453_, 1, v_response_1446_);
lean_closure_set(v___f_1453_, 2, v_responseBody_1447_);
lean_closure_set(v___f_1453_, 3, v_continueAnswer_1448_);
lean_closure_set(v___f_1453_, 4, v_toFunctor_1436_);
lean_closure_set(v___f_1453_, 5, v___x_1452_);
v___x_1454_ = 0;
v___x_1455_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1455_, 0, lean_box(0));
lean_closure_set(v___x_1455_, 1, v___x_1451_);
v___x_1456_ = lean_io_as_task(v___x_1455_, v___x_1452_);
v___x_1457_ = 1;
v___x_1458_ = lean_task_bind(v___x_1456_, v___f_1449_, v___x_1452_, v___x_1457_);
if (v_isShared_1440_ == 0)
{
lean_ctor_set_tag(v___x_1439_, 1);
lean_ctor_set(v___x_1439_, 0, v___x_1458_);
v___x_1460_ = v___x_1439_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v___x_1458_);
v___x_1460_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
lean_object* v___x_1461_; lean_object* v___x_1462_; 
v___x_1461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1460_);
v___x_1462_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1452_, v___x_1454_, v___x_1461_, v___f_1453_);
return v___x_1462_;
}
}
}
case 4:
{
lean_object* v_head_1465_; lean_object* v___x_1467_; uint8_t v_isShared_1468_; uint8_t v_isSharedCheck_1480_; 
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1413_);
v_head_1465_ = lean_ctor_get(v_x_1418_, 0);
v_isSharedCheck_1480_ = !lean_is_exclusive(v_x_1418_);
if (v_isSharedCheck_1480_ == 0)
{
v___x_1467_ = v_x_1418_;
v_isShared_1468_ = v_isSharedCheck_1480_;
goto v_resetjp_1466_;
}
else
{
lean_inc(v_head_1465_);
lean_dec(v_x_1418_);
v___x_1467_ = lean_box(0);
v_isShared_1468_ = v_isSharedCheck_1480_;
goto v_resetjp_1466_;
}
v_resetjp_1466_:
{
lean_object* v___f_1469_; lean_object* v___f_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1476_; 
v___f_1469_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__2));
v___f_1470_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__9___boxed), 7, 5);
lean_closure_set(v___f_1470_, 0, v_inst_1414_);
lean_closure_set(v___f_1470_, 1, v_env_1416_);
lean_closure_set(v___f_1470_, 2, v_live_1417_);
lean_closure_set(v___f_1470_, 3, v_head_1465_);
lean_closure_set(v___f_1470_, 4, v___f_1469_);
v___x_1471_ = lean_box(0);
v___x_1472_ = lean_unsigned_to_nat(0u);
v___x_1473_ = 0;
v___x_1474_ = l_Std_CloseableChannel_new___redArg(v___x_1471_);
if (v_isShared_1468_ == 0)
{
lean_ctor_set_tag(v___x_1467_, 1);
lean_ctor_set(v___x_1467_, 0, v___x_1474_);
v___x_1476_ = v___x_1467_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v___x_1474_);
v___x_1476_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1476_);
v___x_1478_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1472_, v___x_1473_, v___x_1477_, v___f_1470_);
return v___x_1478_;
}
}
}
case 5:
{
lean_object* v_size_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1499_; 
lean_dec_ref(v_env_1416_);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
lean_dec_ref(v_inst_1413_);
v_size_1481_ = lean_ctor_get(v_x_1418_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v_x_1418_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1483_ = v_x_1418_;
v_isShared_1484_ = v_isSharedCheck_1499_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_size_1481_);
lean_dec(v_x_1418_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1499_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v_requestStream_1485_; lean_object* v___f_1486_; lean_object* v___x_1488_; 
v_requestStream_1485_ = lean_ctor_get(v_live_1417_, 0);
lean_inc_ref(v_requestStream_1485_);
v___f_1486_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1486_, 0, v_live_1417_);
if (v_isShared_1484_ == 0)
{
lean_ctor_set_tag(v___x_1483_, 1);
v___x_1488_ = v___x_1483_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_size_1481_);
v___x_1488_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
lean_object* v___f_1489_; lean_object* v___x_1490_; uint8_t v___x_1491_; lean_object* v___x_1492_; lean_object* v___f_1493_; lean_object* v___f_1494_; lean_object* v___x_5606__overap_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___f_1489_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__11___boxed), 3, 1);
lean_closure_set(v___f_1489_, 0, v___x_1488_);
v___x_1490_ = lean_unsigned_to_nat(0u);
v___x_1491_ = 0;
v___x_1492_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3);
v___f_1493_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8);
v___f_1494_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__9));
v___x_5606__overap_1495_ = l_Std_Mutex_atomically___redArg(v___x_1492_, v___f_1493_, v___f_1494_, v_requestStream_1485_, v___f_1489_);
v___x_1496_ = lean_apply_1(v___x_5606__overap_1495_, lean_box(0));
v___x_1497_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1490_, v___x_1491_, v___x_1496_, v___f_1486_);
return v___x_1497_;
}
}
}
case 6:
{
lean_object* v_chunk_1500_; uint8_t v_incomplete_1501_; uint8_t v_final_1502_; lean_object* v_requestStream_1503_; lean_object* v___f_1504_; lean_object* v___f_1505_; lean_object* v___x_1506_; uint8_t v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; 
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1413_);
v_chunk_1500_ = lean_ctor_get(v_x_1418_, 0);
lean_inc_ref(v_chunk_1500_);
v_incomplete_1501_ = lean_ctor_get_uint8(v_x_1418_, sizeof(void*)*1);
v_final_1502_ = lean_ctor_get_uint8(v_x_1418_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_x_1418_, 1);
v_requestStream_1503_ = lean_ctor_get(v_live_1417_, 0);
lean_inc_ref(v_requestStream_1503_);
v___f_1504_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1504_, 0, v_live_1417_);
v___f_1505_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__13___boxed), 4, 2);
lean_closure_set(v___f_1505_, 0, v_env_1416_);
lean_closure_set(v___f_1505_, 1, v_inst_1414_);
v___x_1506_ = lean_unsigned_to_nat(0u);
v___x_1507_ = 0;
v___x_1508_ = l_Std_Http_Body_Stream_offer(v_requestStream_1503_, v_chunk_1500_, v_incomplete_1501_, v_final_1502_);
v___x_1509_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1506_, v___x_1507_, v___x_1508_, v___f_1505_);
v___x_1510_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1506_, v___x_1507_, v___x_1509_, v___f_1504_);
return v___x_1510_;
}
case 7:
{
lean_object* v_reason_1511_; lean_object* v_requestStream_1512_; lean_object* v___f_1513_; lean_object* v___x_1514_; uint8_t v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; 
lean_dec_ref(v_env_1416_);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
lean_dec_ref(v_inst_1413_);
v_reason_1511_ = lean_ctor_get(v_x_1418_, 0);
lean_inc_ref(v_reason_1511_);
lean_dec_ref_known(v_x_1418_, 1);
v_requestStream_1512_ = lean_ctor_get(v_live_1417_, 0);
lean_inc_ref(v_requestStream_1512_);
v___f_1513_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1513_, 0, v_live_1417_);
v___x_1514_ = lean_unsigned_to_nat(0u);
v___x_1515_ = 0;
v___x_1516_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_endRequestStream(v_requestStream_1512_, v_reason_1511_);
v___x_1517_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1514_, v___x_1515_, v___x_1516_, v___f_1513_);
return v___x_1517_;
}
case 8:
{
lean_object* v___f_1518_; lean_object* v___x_1519_; uint8_t v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
lean_dec_ref(v_env_1416_);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
lean_dec_ref(v_inst_1413_);
v___f_1518_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__12___boxed), 3, 1);
lean_closure_set(v___f_1518_, 0, v_live_1417_);
v___x_1519_ = lean_unsigned_to_nat(0u);
v___x_1520_ = 0;
v___x_1521_ = l_Std_Http_Body_mkStream();
v___x_1522_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1519_, v___x_1520_, v___x_1521_, v___f_1518_);
return v___x_1522_;
}
case 9:
{
lean_object* v_requestStream_1523_; lean_object* v_response_1524_; lean_object* v_responseBody_1525_; lean_object* v_handlerTask_1526_; lean_object* v_continueAnswer_1527_; lean_object* v___f_1528_; 
lean_dec_ref(v_env_1416_);
lean_dec_ref(v_inst_1414_);
lean_dec_ref(v_inst_1413_);
v_requestStream_1523_ = lean_ctor_get(v_live_1417_, 0);
lean_inc_ref_n(v_requestStream_1523_, 2);
v_response_1524_ = lean_ctor_get(v_live_1417_, 1);
lean_inc_ref_n(v_response_1524_, 2);
v_responseBody_1525_ = lean_ctor_get(v_live_1417_, 2);
lean_inc(v_responseBody_1525_);
v_handlerTask_1526_ = lean_ctor_get(v_live_1417_, 3);
lean_inc_n(v_handlerTask_1526_, 2);
v_continueAnswer_1527_ = lean_ctor_get(v_live_1417_, 4);
lean_inc_n(v_continueAnswer_1527_, 2);
lean_dec_ref(v_live_1417_);
v___f_1528_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15___boxed), 6, 4);
lean_closure_set(v___f_1528_, 0, v_requestStream_1523_);
lean_closure_set(v___f_1528_, 1, v_response_1524_);
lean_closure_set(v___f_1528_, 2, v_handlerTask_1526_);
lean_closure_set(v___f_1528_, 3, v_continueAnswer_1527_);
if (lean_obj_tag(v_responseBody_1525_) == 1)
{
lean_object* v_val_1529_; lean_object* v_close_1530_; lean_object* v_isClosed_1531_; lean_object* v___f_1532_; lean_object* v___f_1533_; lean_object* v___x_1534_; uint8_t v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
lean_dec(v_continueAnswer_1527_);
lean_dec(v_handlerTask_1526_);
lean_dec_ref(v_response_1524_);
lean_dec_ref(v_requestStream_1523_);
v_val_1529_ = lean_ctor_get(v_responseBody_1525_, 0);
lean_inc_n(v_val_1529_, 2);
lean_dec_ref_known(v_responseBody_1525_, 1);
v_close_1530_ = lean_ctor_get(v_inst_1415_, 1);
lean_inc_ref(v_close_1530_);
v_isClosed_1531_ = lean_ctor_get(v_inst_1415_, 2);
lean_inc_ref(v_isClosed_1531_);
lean_dec_ref(v_inst_1415_);
lean_inc_ref(v___f_1528_);
v___f_1532_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1532_, 0, v___f_1528_);
v___f_1533_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__17___boxed), 6, 4);
lean_closure_set(v___f_1533_, 0, v_close_1530_);
lean_closure_set(v___f_1533_, 1, v_val_1529_);
lean_closure_set(v___f_1533_, 2, v___f_1532_);
lean_closure_set(v___f_1533_, 3, v___f_1528_);
v___x_1534_ = lean_unsigned_to_nat(0u);
v___x_1535_ = 0;
v___x_1536_ = lean_apply_2(v_isClosed_1531_, v_val_1529_, lean_box(0));
v___x_1537_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1534_, v___x_1535_, v___x_1536_, v___f_1533_);
return v___x_1537_;
}
else
{
lean_object* v___x_1538_; lean_object* v___x_1539_; 
lean_dec_ref(v___f_1528_);
lean_dec(v_responseBody_1525_);
lean_dec_ref(v_inst_1415_);
v___x_1538_ = lean_box(0);
v___x_1539_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__15(v_requestStream_1523_, v_response_1524_, v_handlerTask_1526_, v_continueAnswer_1527_, v___x_1538_);
return v___x_1539_;
}
}
case 10:
{
lean_object* v_handlerTask_1540_; lean_object* v___f_1541_; 
lean_dec_ref(v_env_1416_);
lean_dec_ref(v_inst_1414_);
lean_dec_ref(v_inst_1413_);
v_handlerTask_1540_ = lean_ctor_get(v_live_1417_, 3);
lean_inc_ref(v_live_1417_);
v___f_1541_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_1541_, 0, v_live_1417_);
if (lean_obj_tag(v_handlerTask_1540_) == 1)
{
lean_object* v_val_1542_; lean_object* v___f_1543_; lean_object* v___f_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; uint8_t v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
lean_inc_ref(v_handlerTask_1540_);
lean_dec_ref(v_live_1417_);
v_val_1542_ = lean_ctor_get(v_handlerTask_1540_, 0);
lean_inc(v_val_1542_);
lean_dec_ref_known(v_handlerTask_1540_, 1);
v___f_1543_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__18___boxed), 3, 1);
lean_closure_set(v___f_1543_, 0, v_inst_1415_);
v___f_1544_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1544_, 0, v___f_1541_);
v___x_1545_ = lean_alloc_closure((void*)(l_Std_Async_Async_ofTask___boxed), 3, 2);
lean_closure_set(v___x_1545_, 0, lean_box(0));
lean_closure_set(v___x_1545_, 1, v_val_1542_);
v___x_1546_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_1546_, 0, lean_box(0));
lean_closure_set(v___x_1546_, 1, lean_box(0));
lean_closure_set(v___x_1546_, 2, lean_box(0));
lean_closure_set(v___x_1546_, 3, v___x_1545_);
lean_closure_set(v___x_1546_, 4, v___f_1543_);
v___x_1547_ = lean_unsigned_to_nat(0u);
v___x_1548_ = 0;
v___x_1549_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1549_, 0, lean_box(0));
lean_closure_set(v___x_1549_, 1, v___x_1546_);
v___x_1550_ = lean_io_as_task(v___x_1549_, v___x_1547_);
lean_dec_ref(v___x_1550_);
v___x_1551_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__1));
v___x_1552_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1547_, v___x_1548_, v___x_1551_, v___f_1544_);
return v___x_1552_;
}
else
{
lean_object* v___x_1553_; lean_object* v___x_1554_; 
lean_dec_ref(v___f_1541_);
lean_dec_ref(v_inst_1415_);
v___x_1553_ = lean_box(0);
v___x_1554_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(v_live_1417_, v___x_1553_);
return v___x_1554_;
}
}
case 11:
{
lean_object* v_err_1555_; lean_object* v_handler_1556_; lean_object* v___f_1557_; lean_object* v___x_1558_; uint8_t v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; 
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1413_);
v_err_1555_ = lean_ctor_get(v_x_1418_, 0);
lean_inc(v_err_1555_);
lean_dec_ref_known(v_x_1418_, 1);
v_handler_1556_ = lean_ctor_get(v_env_1416_, 0);
lean_inc(v_handler_1556_);
lean_dec_ref(v_env_1416_);
v___f_1557_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__10___boxed), 3, 1);
lean_closure_set(v___f_1557_, 0, v_live_1417_);
v___x_1558_ = lean_unsigned_to_nat(0u);
v___x_1559_ = 0;
v___x_1560_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_1414_, v_handler_1556_, v_err_1555_);
v___x_1561_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1558_, v___x_1559_, v___x_1560_, v___f_1557_);
return v___x_1561_;
}
default: 
{
uint8_t v_linger_1562_; lean_object* v___f_1563_; 
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
v_linger_1562_ = lean_ctor_get_uint8(v_x_1418_, 0);
lean_dec_ref_known(v_x_1418_, 0);
lean_inc_ref(v_live_1417_);
v___f_1563_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16___boxed), 3, 1);
lean_closure_set(v___f_1563_, 0, v_live_1417_);
if (v_linger_1562_ == 0)
{
lean_object* v___x_1564_; lean_object* v___x_1565_; 
lean_dec_ref(v___f_1563_);
lean_dec_ref(v_env_1416_);
lean_dec_ref(v_inst_1413_);
v___x_1564_ = lean_box(0);
v___x_1565_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___lam__16(v_live_1417_, v___x_1564_);
return v___x_1565_;
}
else
{
lean_object* v_config_1566_; lean_object* v_socket_1567_; lean_object* v_serverContext_1568_; lean_object* v_lingeringTimeout_1569_; lean_object* v_maximumRecvSize_1570_; lean_object* v___f_1571_; uint64_t v___x_1572_; lean_object* v___x_1573_; uint8_t v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; 
lean_dec_ref(v_live_1417_);
v_config_1566_ = lean_ctor_get(v_env_1416_, 1);
lean_inc_ref(v_config_1566_);
v_socket_1567_ = lean_ctor_get(v_env_1416_, 3);
lean_inc(v_socket_1567_);
v_serverContext_1568_ = lean_ctor_get(v_env_1416_, 5);
lean_inc_ref(v_serverContext_1568_);
lean_dec_ref(v_env_1416_);
v_lingeringTimeout_1569_ = lean_ctor_get(v_config_1566_, 4);
lean_inc(v_lingeringTimeout_1569_);
v_maximumRecvSize_1570_ = lean_ctor_get(v_config_1566_, 8);
lean_inc(v_maximumRecvSize_1570_);
lean_dec_ref(v_config_1566_);
v___f_1571_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform_written___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1571_, 0, v___f_1563_);
v___x_1572_ = lean_uint64_of_nat(v_maximumRecvSize_1570_);
lean_dec(v_maximumRecvSize_1570_);
v___x_1573_ = lean_unsigned_to_nat(0u);
v___x_1574_ = 0;
v___x_1575_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg(v_inst_1413_, v_socket_1567_, v_lingeringTimeout_1569_, v___x_1572_, v_serverContext_1568_);
v___x_1576_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1573_, v___x_1574_, v___x_1575_, v___f_1571_);
return v___x_1576_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___boxed(lean_object* v_inst_1577_, lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_env_1580_, lean_object* v_live_1581_, lean_object* v_x_1582_, lean_object* v_a_1583_){
_start:
{
lean_object* v_res_1584_; 
v_res_1584_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(v_inst_1577_, v_inst_1578_, v_inst_1579_, v_env_1580_, v_live_1581_, v_x_1582_);
return v_res_1584_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform(lean_object* v_00_u03b1_1585_, lean_object* v_00_u03c3_1586_, lean_object* v_inst_1587_, lean_object* v_inst_1588_, lean_object* v_inst_1589_, lean_object* v_env_1590_, lean_object* v_live_1591_, lean_object* v_x_1592_){
_start:
{
lean_object* v___x_1594_; 
v___x_1594_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(v_inst_1587_, v_inst_1588_, v_inst_1589_, v_env_1590_, v_live_1591_, v_x_1592_);
return v___x_1594_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___boxed(lean_object* v_00_u03b1_1595_, lean_object* v_00_u03c3_1596_, lean_object* v_inst_1597_, lean_object* v_inst_1598_, lean_object* v_inst_1599_, lean_object* v_env_1600_, lean_object* v_live_1601_, lean_object* v_x_1602_, lean_object* v_a_1603_){
_start:
{
lean_object* v_res_1604_; 
v_res_1604_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform(v_00_u03b1_1595_, v_00_u03c3_1596_, v_inst_1597_, v_inst_1598_, v_inst_1599_, v_env_1600_, v_live_1601_, v_x_1602_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0(lean_object* v_snd_1605_, lean_object* v_x_1606_){
_start:
{
if (lean_obj_tag(v_x_1606_) == 0)
{
lean_object* v_a_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1616_; 
lean_dec(v_snd_1605_);
v_a_1608_ = lean_ctor_get(v_x_1606_, 0);
v_isSharedCheck_1616_ = !lean_is_exclusive(v_x_1606_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1610_ = v_x_1606_;
v_isShared_1611_ = v_isSharedCheck_1616_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_a_1608_);
lean_dec(v_x_1606_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1616_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1613_; 
if (v_isShared_1611_ == 0)
{
v___x_1613_ = v___x_1610_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_a_1608_);
v___x_1613_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1614_; 
v___x_1614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1613_);
return v___x_1614_;
}
}
}
else
{
lean_object* v_a_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1656_; 
v_a_1617_ = lean_ctor_get(v_x_1606_, 0);
v_isSharedCheck_1656_ = !lean_is_exclusive(v_x_1606_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1619_ = v_x_1606_;
v_isShared_1620_ = v_isSharedCheck_1656_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_a_1617_);
lean_dec(v_x_1606_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1656_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v_snd_1621_; 
v_snd_1621_ = lean_ctor_get(v_a_1617_, 1);
lean_inc(v_snd_1621_);
if (lean_obj_tag(v_snd_1621_) == 1)
{
lean_object* v_val_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1641_; 
lean_dec(v_snd_1605_);
v_val_1622_ = lean_ctor_get(v_snd_1621_, 0);
v_isSharedCheck_1641_ = !lean_is_exclusive(v_snd_1621_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1624_ = v_snd_1621_;
v_isShared_1625_ = v_isSharedCheck_1641_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_val_1622_);
lean_dec(v_snd_1621_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1641_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
uint8_t v___x_1626_; 
v___x_1626_ = lean_unbox(v_val_1622_);
lean_dec(v_val_1622_);
if (v___x_1626_ == 0)
{
lean_object* v___x_1628_; 
if (v_isShared_1625_ == 0)
{
lean_ctor_set_tag(v___x_1624_, 0);
lean_ctor_set(v___x_1624_, 0, v_a_1617_);
v___x_1628_ = v___x_1624_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_a_1617_);
v___x_1628_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
lean_object* v___x_1630_; 
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1628_);
v___x_1630_ = v___x_1619_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v___x_1628_);
v___x_1630_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
lean_object* v___x_1631_; 
v___x_1631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
return v___x_1631_;
}
}
}
else
{
lean_object* v___x_1635_; 
if (v_isShared_1625_ == 0)
{
lean_ctor_set(v___x_1624_, 0, v_a_1617_);
v___x_1635_ = v___x_1624_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v_a_1617_);
v___x_1635_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
lean_object* v___x_1637_; 
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1635_);
v___x_1637_ = v___x_1619_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___x_1635_);
v___x_1637_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1637_);
return v___x_1638_;
}
}
}
}
}
else
{
lean_object* v_fst_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1654_; 
lean_dec(v_snd_1621_);
v_fst_1642_ = lean_ctor_get(v_a_1617_, 0);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_a_1617_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; 
v_unused_1655_ = lean_ctor_get(v_a_1617_, 1);
lean_dec(v_unused_1655_);
v___x_1644_ = v_a_1617_;
v_isShared_1645_ = v_isSharedCheck_1654_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_fst_1642_);
lean_dec(v_a_1617_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1654_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1647_; 
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 1, v_snd_1605_);
v___x_1647_ = v___x_1644_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v_fst_1642_);
lean_ctor_set(v_reuseFailAlloc_1653_, 1, v_snd_1605_);
v___x_1647_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
lean_object* v___x_1648_; lean_object* v___x_1650_; 
v___x_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1647_);
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1648_);
v___x_1650_ = v___x_1619_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1648_);
v___x_1650_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1651_, 0, v___x_1650_);
return v___x_1651_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0___boxed(lean_object* v_snd_1657_, lean_object* v_x_1658_, lean_object* v___y_1659_){
_start:
{
lean_object* v_res_1660_; 
v_res_1660_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0(v_snd_1657_, v_x_1658_);
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1(lean_object* v_inst_1661_, lean_object* v_inst_1662_, lean_object* v_inst_1663_, lean_object* v_env_1664_, lean_object* v_cmd_1665_, lean_object* v_____s_1666_){
_start:
{
lean_object* v_fst_1668_; lean_object* v_snd_1669_; lean_object* v___f_1670_; lean_object* v___x_1671_; uint8_t v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v_fst_1668_ = lean_ctor_get(v_____s_1666_, 0);
lean_inc(v_fst_1668_);
v_snd_1669_ = lean_ctor_get(v_____s_1666_, 1);
lean_inc(v_snd_1669_);
lean_dec_ref(v_____s_1666_);
v___f_1670_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1670_, 0, v_snd_1669_);
v___x_1671_ = lean_unsigned_to_nat(0u);
v___x_1672_ = 0;
v___x_1673_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg(v_inst_1661_, v_inst_1662_, v_inst_1663_, v_env_1664_, v_fst_1668_, v_cmd_1665_);
v___x_1674_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1671_, v___x_1672_, v___x_1673_, v___f_1670_);
return v___x_1674_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1___boxed(lean_object* v_inst_1675_, lean_object* v_inst_1676_, lean_object* v_inst_1677_, lean_object* v_env_1678_, lean_object* v_cmd_1679_, lean_object* v_____s_1680_, lean_object* v___y_1681_){
_start:
{
lean_object* v_res_1682_; 
v_res_1682_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1(v_inst_1675_, v_inst_1676_, v_inst_1677_, v_env_1678_, v_cmd_1679_, v_____s_1680_);
return v_res_1682_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2(lean_object* v_x_1683_){
_start:
{
if (lean_obj_tag(v_x_1683_) == 0)
{
lean_object* v___x_1685_; 
v___x_1685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1685_, 0, v_x_1683_);
return v___x_1685_;
}
else
{
lean_object* v_a_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1703_; 
v_a_1686_ = lean_ctor_get(v_x_1683_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_x_1683_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1688_ = v_x_1683_;
v_isShared_1689_ = v_isSharedCheck_1703_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_a_1686_);
lean_dec(v_x_1683_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1703_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v_fst_1690_; lean_object* v_snd_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1702_; 
v_fst_1690_ = lean_ctor_get(v_a_1686_, 0);
v_snd_1691_ = lean_ctor_get(v_a_1686_, 1);
v_isSharedCheck_1702_ = !lean_is_exclusive(v_a_1686_);
if (v_isSharedCheck_1702_ == 0)
{
v___x_1693_ = v_a_1686_;
v_isShared_1694_ = v_isSharedCheck_1702_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_snd_1691_);
lean_inc(v_fst_1690_);
lean_dec(v_a_1686_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1702_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v___x_1696_; 
if (v_isShared_1694_ == 0)
{
v___x_1696_ = v___x_1693_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_fst_1690_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_snd_1691_);
v___x_1696_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
lean_object* v___x_1698_; 
if (v_isShared_1689_ == 0)
{
lean_ctor_set(v___x_1688_, 0, v___x_1696_);
v___x_1698_ = v___x_1688_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v___x_1696_);
v___x_1698_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
lean_object* v___x_1699_; 
v___x_1699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1699_, 0, v___x_1698_);
return v___x_1699_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2___boxed(lean_object* v_x_1704_, lean_object* v___y_1705_){
_start:
{
lean_object* v_res_1706_; 
v_res_1706_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__2(v_x_1704_);
return v_res_1706_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3(lean_object* v_cmds_1707_, lean_object* v_i_1708_){
_start:
{
lean_object* v___x_1709_; uint8_t v___x_1710_; 
v___x_1709_ = lean_array_get_size(v_cmds_1707_);
v___x_1710_ = lean_nat_dec_lt(v_i_1708_, v___x_1709_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; 
v___x_1711_ = lean_box(0);
return v___x_1711_;
}
else
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1712_ = lean_array_fget_borrowed(v_cmds_1707_, v_i_1708_);
v___x_1713_ = lean_unsigned_to_nat(1u);
v___x_1714_ = lean_nat_add(v_i_1708_, v___x_1713_);
lean_inc(v___x_1712_);
v___x_1715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1712_);
lean_ctor_set(v___x_1715_, 1, v___x_1714_);
v___x_1716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1716_, 0, v___x_1715_);
return v___x_1716_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3___boxed(lean_object* v_cmds_1717_, lean_object* v_i_1718_){
_start:
{
lean_object* v_res_1719_; 
v_res_1719_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3(v_cmds_1717_, v_i_1718_);
lean_dec(v_i_1718_);
lean_dec_ref(v_cmds_1717_);
return v_res_1719_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(lean_object* v_inst_1721_, lean_object* v_inst_1722_, lean_object* v_inst_1723_, lean_object* v_env_1724_, lean_object* v_live_1725_, lean_object* v_cmds_1726_){
_start:
{
lean_object* v___f_1728_; lean_object* v___f_1729_; lean_object* v___f_1730_; lean_object* v_written_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; uint8_t v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___f_1728_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__1___boxed), 7, 4);
lean_closure_set(v___f_1728_, 0, v_inst_1721_);
lean_closure_set(v___f_1728_, 1, v_inst_1722_);
lean_closure_set(v___f_1728_, 2, v_inst_1723_);
lean_closure_set(v___f_1728_, 3, v_env_1724_);
v___f_1729_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___closed__0));
v___f_1730_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___lam__3___boxed), 2, 1);
lean_closure_set(v___f_1730_, 0, v_cmds_1726_);
v_written_1731_ = lean_box(0);
v___x_1732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1732_, 0, v_live_1725_);
lean_ctor_set(v___x_1732_, 1, v_written_1731_);
v___x_1733_ = lean_unsigned_to_nat(0u);
v___x_1734_ = 0;
v___x_1735_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_1730_, v___f_1728_, v___x_1733_, v___x_1733_, v___x_1732_);
v___x_1736_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1733_, v___x_1734_, v___x_1735_, v___f_1729_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg___boxed(lean_object* v_inst_1737_, lean_object* v_inst_1738_, lean_object* v_inst_1739_, lean_object* v_env_1740_, lean_object* v_live_1741_, lean_object* v_cmds_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(v_inst_1737_, v_inst_1738_, v_inst_1739_, v_env_1740_, v_live_1741_, v_cmds_1742_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll(lean_object* v_00_u03b1_1745_, lean_object* v_00_u03c3_1746_, lean_object* v_inst_1747_, lean_object* v_inst_1748_, lean_object* v_inst_1749_, lean_object* v_env_1750_, lean_object* v_live_1751_, lean_object* v_cmds_1752_){
_start:
{
lean_object* v___x_1754_; 
v___x_1754_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(v_inst_1747_, v_inst_1748_, v_inst_1749_, v_env_1750_, v_live_1751_, v_cmds_1752_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___boxed(lean_object* v_00_u03b1_1755_, lean_object* v_00_u03c3_1756_, lean_object* v_inst_1757_, lean_object* v_inst_1758_, lean_object* v_inst_1759_, lean_object* v_env_1760_, lean_object* v_live_1761_, lean_object* v_cmds_1762_, lean_object* v_a_1763_){
_start:
{
lean_object* v_res_1764_; 
v_res_1764_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll(v_00_u03b1_1755_, v_00_u03c3_1756_, v_inst_1757_, v_inst_1758_, v_inst_1759_, v_env_1760_, v_live_1761_, v_cmds_1762_);
return v_res_1764_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(lean_object* v_wd_1765_, lean_object* v_outbox_1766_, lean_object* v_x_1767_){
_start:
{
switch(lean_obj_tag(v_x_1767_))
{
case 0:
{
lean_object* v_deadline_1769_; lean_object* v___x_1770_; uint8_t v___x_1771_; 
v_deadline_1769_ = lean_ctor_get(v_x_1767_, 0);
lean_inc(v_deadline_1769_);
lean_dec_ref_known(v_x_1767_, 1);
v___x_1770_ = l_Std_Async_Watchdog_armUntil(v_wd_1765_, v_deadline_1769_);
lean_dec_ref(v_wd_1765_);
v___x_1771_ = 0;
return v___x_1771_;
}
case 1:
{
lean_object* v_timeout_1772_; lean_object* v___x_1773_; uint8_t v___x_1774_; 
v_timeout_1772_ = lean_ctor_get(v_x_1767_, 0);
lean_inc(v_timeout_1772_);
lean_dec_ref_known(v_x_1767_, 1);
v___x_1773_ = l_Std_Async_Watchdog_arm(v_wd_1765_, v_timeout_1772_);
lean_dec(v_timeout_1772_);
lean_dec_ref(v_wd_1765_);
v___x_1774_ = 0;
return v___x_1774_;
}
default: 
{
lean_object* v_timeout_1775_; lean_object* v___x_1776_; 
v_timeout_1775_ = lean_ctor_get(v_x_1767_, 0);
lean_inc(v_timeout_1775_);
lean_dec_ref_known(v_x_1767_, 1);
v___x_1776_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_1766_);
if (lean_obj_tag(v___x_1776_) == 1)
{
lean_object* v_val_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v_val_1777_ = lean_ctor_get(v___x_1776_, 0);
lean_inc(v_val_1777_);
lean_dec_ref_known(v___x_1776_, 1);
v___x_1778_ = l_Std_Async_Watchdog_armAfter___redArg(v_wd_1765_, v_val_1777_, v_timeout_1775_);
v___x_1779_ = 1;
return v___x_1779_;
}
else
{
lean_object* v___x_1780_; uint8_t v___x_1781_; 
lean_dec(v___x_1776_);
v___x_1780_ = l_Std_Async_Watchdog_arm(v_wd_1765_, v_timeout_1775_);
lean_dec(v_timeout_1775_);
lean_dec_ref(v_wd_1765_);
v___x_1781_ = 0;
return v___x_1781_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg___boxed(lean_object* v_wd_1782_, lean_object* v_outbox_1783_, lean_object* v_x_1784_, lean_object* v_a_1785_){
_start:
{
uint8_t v_res_1786_; lean_object* v_r_1787_; 
v_res_1786_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(v_wd_1782_, v_outbox_1783_, v_x_1784_);
lean_dec_ref(v_outbox_1783_);
v_r_1787_ = lean_box(v_res_1786_);
return v_r_1787_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm(lean_object* v_00_u03b1_1788_, lean_object* v_wd_1789_, lean_object* v_outbox_1790_, lean_object* v_x_1791_){
_start:
{
uint8_t v___x_1793_; 
v___x_1793_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(v_wd_1789_, v_outbox_1790_, v_x_1791_);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___boxed(lean_object* v_00_u03b1_1794_, lean_object* v_wd_1795_, lean_object* v_outbox_1796_, lean_object* v_x_1797_, lean_object* v_a_1798_){
_start:
{
uint8_t v_res_1799_; lean_object* v_r_1800_; 
v_res_1799_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm(v_00_u03b1_1794_, v_wd_1795_, v_outbox_1796_, v_x_1797_);
lean_dec_ref(v_outbox_1796_);
v_r_1800_ = lean_box(v_res_1799_);
return v_r_1800_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0(lean_object* v_x_1805_){
_start:
{
lean_object* v___x_1807_; 
v___x_1807_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___closed__1));
return v___x_1807_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0___boxed(lean_object* v_x_1808_, lean_object* v___y_1809_){
_start:
{
lean_object* v_res_1810_; 
v_res_1810_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__0(v_x_1808_);
return v_res_1810_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1(lean_object* v_x_1815_){
_start:
{
lean_object* v___x_1817_; 
v___x_1817_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___closed__1));
return v___x_1817_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1___boxed(lean_object* v_x_1818_, lean_object* v___y_1819_){
_start:
{
lean_object* v_res_1820_; 
v_res_1820_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__1(v_x_1818_);
return v_res_1820_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__2(lean_object* v_chunk_1821_){
_start:
{
lean_object* v___x_1822_; 
v___x_1822_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1822_, 0, v_chunk_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__3(lean_object* v_input_1823_){
_start:
{
lean_object* v___x_1824_; 
v___x_1824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1824_, 0, v_input_1823_);
return v___x_1824_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4(lean_object* v___y_1825_){
_start:
{
lean_object* v___x_1827_; lean_object* v___x_1828_; 
v___x_1827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1827_, 0, v___y_1825_);
v___x_1828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4___boxed(lean_object* v___y_1829_, lean_object* v___y_1830_){
_start:
{
lean_object* v_res_1831_; 
v_res_1831_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__4(v___y_1829_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5(uint8_t v_wanted_1832_){
_start:
{
lean_object* v___x_1833_; 
v___x_1833_ = lean_alloc_ctor(7, 0, 1);
lean_ctor_set_uint8(v___x_1833_, 0, v_wanted_1832_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5___boxed(lean_object* v_wanted_1834_){
_start:
{
uint8_t v_wanted_boxed_1835_; lean_object* v_res_1836_; 
v_wanted_boxed_1835_ = lean_unbox(v_wanted_1834_);
v_res_1836_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__5(v_wanted_boxed_1835_);
return v_res_1836_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__8(lean_object* v_result_1837_){
_start:
{
lean_object* v___x_1838_; 
v___x_1838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1838_, 0, v_result_1837_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7(lean_object* v_x_1839_){
_start:
{
if (lean_obj_tag(v_x_1839_) == 0)
{
lean_object* v_a_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1849_; 
v_a_1841_ = lean_ctor_get(v_x_1839_, 0);
v_isSharedCheck_1849_ = !lean_is_exclusive(v_x_1839_);
if (v_isSharedCheck_1849_ == 0)
{
v___x_1843_ = v_x_1839_;
v_isShared_1844_ = v_isSharedCheck_1849_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_a_1841_);
lean_dec(v_x_1839_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1849_;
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
lean_object* v_reuseFailAlloc_1848_; 
v_reuseFailAlloc_1848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1848_, 0, v_a_1841_);
v___x_1846_ = v_reuseFailAlloc_1848_;
goto v_reusejp_1845_;
}
v_reusejp_1845_:
{
lean_object* v___x_1847_; 
v___x_1847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1846_);
return v___x_1847_;
}
}
}
else
{
lean_object* v_a_1850_; lean_object* v___x_1852_; uint8_t v_isShared_1853_; uint8_t v_isSharedCheck_1859_; 
v_a_1850_ = lean_ctor_get(v_x_1839_, 0);
v_isSharedCheck_1859_ = !lean_is_exclusive(v_x_1839_);
if (v_isSharedCheck_1859_ == 0)
{
v___x_1852_ = v_x_1839_;
v_isShared_1853_ = v_isSharedCheck_1859_;
goto v_resetjp_1851_;
}
else
{
lean_inc(v_a_1850_);
lean_dec(v_x_1839_);
v___x_1852_ = lean_box(0);
v_isShared_1853_ = v_isSharedCheck_1859_;
goto v_resetjp_1851_;
}
v_resetjp_1851_:
{
lean_object* v___x_1855_; 
if (v_isShared_1853_ == 0)
{
v___x_1855_ = v___x_1852_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v_a_1850_);
v___x_1855_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1855_);
v___x_1857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1856_);
return v___x_1857_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7___boxed(lean_object* v_x_1860_, lean_object* v___y_1861_){
_start:
{
lean_object* v_res_1862_; 
v_res_1862_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__7(v_x_1860_);
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(lean_object* v_x_1863_){
_start:
{
if (lean_obj_tag(v_x_1863_) == 0)
{
lean_object* v_a_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1873_; 
v_a_1865_ = lean_ctor_get(v_x_1863_, 0);
v_isSharedCheck_1873_ = !lean_is_exclusive(v_x_1863_);
if (v_isSharedCheck_1873_ == 0)
{
v___x_1867_ = v_x_1863_;
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_a_1865_);
lean_dec(v_x_1863_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1873_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1870_; 
if (v_isShared_1868_ == 0)
{
v___x_1870_ = v___x_1867_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1872_; 
v_reuseFailAlloc_1872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1872_, 0, v_a_1865_);
v___x_1870_ = v_reuseFailAlloc_1872_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
lean_object* v___x_1871_; 
v___x_1871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1870_);
return v___x_1871_;
}
}
}
else
{
lean_object* v___x_1874_; 
lean_dec_ref_known(v_x_1863_, 1);
v___x_1874_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1));
return v___x_1874_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6___boxed(lean_object* v_x_1875_, lean_object* v___y_1876_){
_start:
{
lean_object* v_res_1877_; 
v_res_1877_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__6(v_x_1875_);
return v_res_1877_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10(lean_object* v___f_1884_, lean_object* v_x_1885_){
_start:
{
if (lean_obj_tag(v_x_1885_) == 0)
{
lean_object* v_a_1887_; lean_object* v___x_1889_; uint8_t v_isShared_1890_; uint8_t v_isSharedCheck_1895_; 
lean_dec_ref(v___f_1884_);
v_a_1887_ = lean_ctor_get(v_x_1885_, 0);
v_isSharedCheck_1895_ = !lean_is_exclusive(v_x_1885_);
if (v_isSharedCheck_1895_ == 0)
{
v___x_1889_ = v_x_1885_;
v_isShared_1890_ = v_isSharedCheck_1895_;
goto v_resetjp_1888_;
}
else
{
lean_inc(v_a_1887_);
lean_dec(v_x_1885_);
v___x_1889_ = lean_box(0);
v_isShared_1890_ = v_isSharedCheck_1895_;
goto v_resetjp_1888_;
}
v_resetjp_1888_:
{
lean_object* v___x_1892_; 
if (v_isShared_1890_ == 0)
{
v___x_1892_ = v___x_1889_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v_a_1887_);
v___x_1892_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
lean_object* v___x_1893_; 
v___x_1893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1892_);
return v___x_1893_;
}
}
}
else
{
lean_object* v___x_1896_; uint8_t v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; 
lean_dec_ref_known(v_x_1885_, 1);
v___x_1896_ = lean_unsigned_to_nat(0u);
v___x_1897_ = 0;
v___x_1898_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___closed__2));
v___x_1899_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1896_, v___x_1897_, v___x_1898_, v___f_1884_);
return v___x_1899_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10___boxed(lean_object* v___f_1900_, lean_object* v_x_1901_, lean_object* v___y_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__10(v___f_1900_, v_x_1901_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(lean_object* v_inst_1904_, lean_object* v_handler_1905_, lean_object* v_a_1906_, lean_object* v___f_1907_, lean_object* v_____r_1908_){
_start:
{
lean_object* v___x_1910_; uint8_t v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1910_ = lean_unsigned_to_nat(0u);
v___x_1911_ = 0;
v___x_1912_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg(v_inst_1904_, v_handler_1905_, v_a_1906_);
v___x_1913_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1910_, v___x_1911_, v___x_1912_, v___f_1907_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___boxed(lean_object* v_inst_1914_, lean_object* v_handler_1915_, lean_object* v_a_1916_, lean_object* v___f_1917_, lean_object* v_____r_1918_, lean_object* v___y_1919_){
_start:
{
lean_object* v_res_1920_; 
v_res_1920_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(v_inst_1914_, v_handler_1915_, v_a_1916_, v___f_1917_, v_____r_1918_);
return v_res_1920_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11(lean_object* v___f_1921_, lean_object* v_a_1922_, lean_object* v_x_1923_){
_start:
{
if (lean_obj_tag(v_x_1923_) == 0)
{
lean_object* v_a_1925_; lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_1933_; 
lean_dec(v_a_1922_);
lean_dec_ref(v___f_1921_);
v_a_1925_ = lean_ctor_get(v_x_1923_, 0);
v_isSharedCheck_1933_ = !lean_is_exclusive(v_x_1923_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1927_ = v_x_1923_;
v_isShared_1928_ = v_isSharedCheck_1933_;
goto v_resetjp_1926_;
}
else
{
lean_inc(v_a_1925_);
lean_dec(v_x_1923_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_1933_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
lean_object* v___x_1930_; 
if (v_isShared_1928_ == 0)
{
v___x_1930_ = v___x_1927_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v_a_1925_);
v___x_1930_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
lean_object* v___x_1931_; 
v___x_1931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1930_);
return v___x_1931_;
}
}
}
else
{
lean_object* v_a_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1948_; 
v_a_1934_ = lean_ctor_get(v_x_1923_, 0);
v_isSharedCheck_1948_ = !lean_is_exclusive(v_x_1923_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1936_ = v_x_1923_;
v_isShared_1937_ = v_isSharedCheck_1948_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_a_1934_);
lean_dec(v_x_1923_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1948_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
uint8_t v___x_1938_; 
v___x_1938_ = lean_unbox(v_a_1934_);
lean_dec(v_a_1934_);
if (v___x_1938_ == 0)
{
lean_object* v___x_1939_; lean_object* v___x_1940_; 
lean_del_object(v___x_1936_);
lean_dec(v_a_1922_);
v___x_1939_ = lean_box(0);
v___x_1940_ = lean_apply_2(v___f_1921_, v___x_1939_, lean_box(0));
return v___x_1940_;
}
else
{
lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1944_; 
lean_dec_ref(v___f_1921_);
v___x_1941_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1941_, 0, v_a_1922_);
v___x_1942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1942_, 0, v___x_1941_);
if (v_isShared_1937_ == 0)
{
lean_ctor_set_tag(v___x_1936_, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1942_);
v___x_1944_ = v___x_1936_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v___x_1942_);
v___x_1944_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
lean_object* v___x_1945_; lean_object* v___x_1946_; 
v___x_1945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1945_, 0, v___x_1944_);
v___x_1946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1946_, 0, v___x_1945_);
return v___x_1946_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11___boxed(lean_object* v___f_1949_, lean_object* v_a_1950_, lean_object* v_x_1951_, lean_object* v___y_1952_){
_start:
{
lean_object* v_res_1953_; 
v_res_1953_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11(v___f_1949_, v_a_1950_, v_x_1951_);
return v_res_1953_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12(uint8_t v_responseBody_1954_, lean_object* v_x_1955_){
_start:
{
if (lean_obj_tag(v_x_1955_) == 0)
{
lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1965_; 
v_isSharedCheck_1965_ = !lean_is_exclusive(v_x_1955_);
if (v_isSharedCheck_1965_ == 0)
{
lean_object* v_unused_1966_; 
v_unused_1966_ = lean_ctor_get(v_x_1955_, 0);
lean_dec(v_unused_1966_);
v___x_1958_ = v_x_1955_;
v_isShared_1959_ = v_isSharedCheck_1965_;
goto v_resetjp_1957_;
}
else
{
lean_dec(v_x_1955_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1965_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1960_; lean_object* v___x_1962_; 
v___x_1960_ = lean_box(v_responseBody_1954_);
if (v_isShared_1959_ == 0)
{
lean_ctor_set_tag(v___x_1958_, 1);
lean_ctor_set(v___x_1958_, 0, v___x_1960_);
v___x_1962_ = v___x_1958_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v___x_1960_);
v___x_1962_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
lean_object* v___x_1963_; 
v___x_1963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1962_);
return v___x_1963_;
}
}
}
else
{
lean_object* v___x_1967_; 
v___x_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1967_, 0, v_x_1955_);
return v___x_1967_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12___boxed(lean_object* v_responseBody_1968_, lean_object* v_x_1969_, lean_object* v___y_1970_){
_start:
{
uint8_t v_responseBody_boxed_1971_; lean_object* v_res_1972_; 
v_responseBody_boxed_1971_ = lean_unbox(v_responseBody_1968_);
v_res_1972_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12(v_responseBody_boxed_1971_, v_x_1969_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13(lean_object* v_inst_1977_, lean_object* v_handler_1978_, lean_object* v___f_1979_, uint8_t v_responseBody_1980_, lean_object* v_live_1981_, lean_object* v_inst_1982_, lean_object* v___f_1983_, lean_object* v_x_1984_){
_start:
{
if (lean_obj_tag(v_x_1984_) == 0)
{
lean_object* v_a_1986_; lean_object* v___f_1987_; 
v_a_1986_ = lean_ctor_get(v_x_1984_, 0);
lean_inc_n(v_a_1986_, 2);
lean_dec_ref_known(v_x_1984_, 1);
lean_inc_ref(v___f_1979_);
lean_inc(v_handler_1978_);
lean_inc_ref(v_inst_1977_);
v___f_1987_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9___boxed), 6, 4);
lean_closure_set(v___f_1987_, 0, v_inst_1977_);
lean_closure_set(v___f_1987_, 1, v_handler_1978_);
lean_closure_set(v___f_1987_, 2, v_a_1986_);
lean_closure_set(v___f_1987_, 3, v___f_1979_);
if (v_responseBody_1980_ == 0)
{
lean_object* v___x_1988_; lean_object* v___x_1989_; 
lean_dec_ref(v___f_1987_);
lean_dec_ref(v___f_1983_);
lean_dec_ref(v_inst_1982_);
lean_dec_ref(v_live_1981_);
v___x_1988_ = lean_box(0);
v___x_1989_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(v_inst_1977_, v_handler_1978_, v_a_1986_, v___f_1979_, v___x_1988_);
return v___x_1989_;
}
else
{
lean_object* v_responseBody_1990_; 
v_responseBody_1990_ = lean_ctor_get(v_live_1981_, 2);
lean_inc(v_responseBody_1990_);
lean_dec_ref(v_live_1981_);
if (lean_obj_tag(v_responseBody_1990_) == 1)
{
lean_object* v_val_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_2032_; 
lean_dec_ref(v___f_1979_);
lean_dec(v_handler_1978_);
lean_dec_ref(v_inst_1977_);
v_val_1991_ = lean_ctor_get(v_responseBody_1990_, 0);
v_isSharedCheck_2032_ = !lean_is_exclusive(v_responseBody_1990_);
if (v_isSharedCheck_2032_ == 0)
{
v___x_1993_ = v_responseBody_1990_;
v_isShared_1994_ = v_isSharedCheck_2032_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_val_1991_);
lean_dec(v_responseBody_1990_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_2032_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
lean_object* v_tryRecv_1995_; lean_object* v___f_1996_; lean_object* v___x_1997_; lean_object* v___f_1998_; lean_object* v___x_1999_; uint8_t v___x_2000_; lean_object* v_val_2002_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___y_2009_; 
v_tryRecv_1995_ = lean_ctor_get(v_inst_1982_, 4);
lean_inc_ref(v_tryRecv_1995_);
lean_dec_ref(v_inst_1982_);
v___f_1996_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__11___boxed), 4, 2);
lean_closure_set(v___f_1996_, 0, v___f_1987_);
lean_closure_set(v___f_1996_, 1, v_a_1986_);
v___x_1997_ = lean_box(v_responseBody_1980_);
v___f_1998_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__12___boxed), 3, 1);
lean_closure_set(v___f_1998_, 0, v___x_1997_);
v___x_1999_ = lean_unsigned_to_nat(0u);
v___x_2000_ = 0;
v___x_2006_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___closed__1));
v___x_2007_ = lean_apply_2(v_tryRecv_1995_, v_val_1991_, lean_box(0));
if (lean_obj_tag(v___x_2007_) == 0)
{
lean_object* v_a_2013_; 
v_a_2013_ = lean_ctor_get(v___x_2007_, 0);
lean_inc(v_a_2013_);
lean_dec_ref_known(v___x_2007_, 1);
if (lean_obj_tag(v_a_2013_) == 0)
{
lean_object* v_a_2014_; lean_object* v___x_2016_; uint8_t v_isShared_2017_; uint8_t v_isSharedCheck_2021_; 
v_a_2014_ = lean_ctor_get(v_a_2013_, 0);
v_isSharedCheck_2021_ = !lean_is_exclusive(v_a_2013_);
if (v_isSharedCheck_2021_ == 0)
{
v___x_2016_ = v_a_2013_;
v_isShared_2017_ = v_isSharedCheck_2021_;
goto v_resetjp_2015_;
}
else
{
lean_inc(v_a_2014_);
lean_dec(v_a_2013_);
v___x_2016_ = lean_box(0);
v_isShared_2017_ = v_isSharedCheck_2021_;
goto v_resetjp_2015_;
}
v_resetjp_2015_:
{
lean_object* v___x_2019_; 
if (v_isShared_2017_ == 0)
{
v___x_2019_ = v___x_2016_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v_a_2014_);
v___x_2019_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
v___y_2009_ = v___x_2019_;
goto v___jp_2008_;
}
}
}
else
{
lean_object* v___x_2022_; 
lean_dec_ref_known(v_a_2013_, 1);
v___x_2022_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_reportFailure___redArg___lam__0___closed__0));
v___y_2009_ = v___x_2022_;
goto v___jp_2008_;
}
}
else
{
lean_object* v_a_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2031_; 
lean_del_object(v___x_1993_);
v_a_2023_ = lean_ctor_get(v___x_2007_, 0);
v_isSharedCheck_2031_ = !lean_is_exclusive(v___x_2007_);
if (v_isSharedCheck_2031_ == 0)
{
v___x_2025_ = v___x_2007_;
v_isShared_2026_ = v_isSharedCheck_2031_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_a_2023_);
lean_dec(v___x_2007_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2031_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v___x_2027_; lean_object* v___x_2029_; 
v___x_2027_ = lean_task_map(v___x_2006_, v_a_2023_, v___x_1999_, v___x_2000_);
if (v_isShared_2026_ == 0)
{
lean_ctor_set(v___x_2025_, 0, v___x_2027_);
v___x_2029_ = v___x_2025_;
goto v_reusejp_2028_;
}
else
{
lean_object* v_reuseFailAlloc_2030_; 
v_reuseFailAlloc_2030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2030_, 0, v___x_2027_);
v___x_2029_ = v_reuseFailAlloc_2030_;
goto v_reusejp_2028_;
}
v_reusejp_2028_:
{
v_val_2002_ = v___x_2029_;
goto v___jp_2001_;
}
}
}
v___jp_2001_:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2003_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1999_, v___x_2000_, v_val_2002_, v___f_1983_);
v___x_2004_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1999_, v___x_2000_, v___x_2003_, v___f_1998_);
v___x_2005_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1999_, v___x_2000_, v___x_2004_, v___f_1996_);
return v___x_2005_;
}
v___jp_2008_:
{
lean_object* v___x_2011_; 
if (v_isShared_1994_ == 0)
{
lean_ctor_set_tag(v___x_1993_, 0);
lean_ctor_set(v___x_1993_, 0, v___y_2009_);
v___x_2011_ = v___x_1993_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v___y_2009_);
v___x_2011_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
v_val_2002_ = v___x_2011_;
goto v___jp_2001_;
}
}
}
}
else
{
lean_object* v___x_2033_; lean_object* v___x_2034_; 
lean_dec(v_responseBody_1990_);
lean_dec_ref(v___f_1987_);
lean_dec_ref(v___f_1983_);
lean_dec_ref(v_inst_1982_);
v___x_2033_ = lean_box(0);
v___x_2034_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__9(v_inst_1977_, v_handler_1978_, v_a_1986_, v___f_1979_, v___x_2033_);
return v___x_2034_;
}
}
}
else
{
lean_object* v___x_2035_; 
lean_dec_ref(v___f_1983_);
lean_dec_ref(v_inst_1982_);
lean_dec_ref(v_live_1981_);
lean_dec_ref(v___f_1979_);
lean_dec(v_handler_1978_);
lean_dec_ref(v_inst_1977_);
v___x_2035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2035_, 0, v_x_1984_);
return v___x_2035_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___boxed(lean_object* v_inst_2036_, lean_object* v_handler_2037_, lean_object* v___f_2038_, lean_object* v_responseBody_2039_, lean_object* v_live_2040_, lean_object* v_inst_2041_, lean_object* v___f_2042_, lean_object* v_x_2043_, lean_object* v___y_2044_){
_start:
{
uint8_t v_responseBody_boxed_2045_; lean_object* v_res_2046_; 
v_responseBody_boxed_2045_ = lean_unbox(v_responseBody_2039_);
v_res_2046_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13(v_inst_2036_, v_handler_2037_, v___f_2038_, v_responseBody_boxed_2045_, v_live_2040_, v_inst_2041_, v___f_2042_, v_x_2043_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14(lean_object* v_x_2047_){
_start:
{
lean_object* v_r_2050_; 
if (lean_obj_tag(v_x_2047_) == 0)
{
lean_object* v_a_2053_; lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2061_; 
v_a_2053_ = lean_ctor_get(v_x_2047_, 0);
v_isSharedCheck_2061_ = !lean_is_exclusive(v_x_2047_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2055_ = v_x_2047_;
v_isShared_2056_ = v_isSharedCheck_2061_;
goto v_resetjp_2054_;
}
else
{
lean_inc(v_a_2053_);
lean_dec(v_x_2047_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2061_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v___x_2058_; 
if (v_isShared_2056_ == 0)
{
v___x_2058_ = v___x_2055_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v_a_2053_);
v___x_2058_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
lean_object* v___x_2059_; 
v___x_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2058_);
return v___x_2059_;
}
}
}
else
{
lean_object* v_a_2062_; lean_object* v_a_2063_; 
v_a_2062_ = lean_ctor_get(v_x_2047_, 0);
lean_inc(v_a_2062_);
lean_dec_ref_known(v_x_2047_, 1);
v_a_2063_ = lean_ctor_get(v_a_2062_, 0);
lean_inc(v_a_2063_);
lean_dec(v_a_2062_);
v_r_2050_ = v_a_2063_;
goto v___jp_2049_;
}
v___jp_2049_:
{
lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2051_, 0, v_r_2050_);
v___x_2052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2051_);
return v___x_2052_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14___boxed(lean_object* v_x_2064_, lean_object* v___y_2065_){
_start:
{
lean_object* v_res_2066_; 
v_res_2066_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__14(v_x_2064_);
return v_res_2066_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(lean_object* v___f_2067_, lean_object* v___f_2068_, lean_object* v___f_2069_, uint8_t v_response_2070_, lean_object* v_live_2071_, lean_object* v___x_2072_, lean_object* v___f_2073_, lean_object* v___f_2074_, uint8_t v_requestBody_2075_, lean_object* v___f_2076_, lean_object* v___f_2077_, lean_object* v___f_2078_, uint8_t v_responseBody_2079_, lean_object* v_inst_2080_, lean_object* v___f_2081_, lean_object* v___f_2082_, lean_object* v___f_2083_, lean_object* v_____r_2084_, lean_object* v_selectables_2085_){
_start:
{
lean_object* v_selectables_2088_; lean_object* v_selectables_2096_; lean_object* v_selectables_2103_; 
if (v_responseBody_2079_ == 0)
{
lean_dec_ref(v___f_2083_);
lean_dec_ref(v___f_2082_);
lean_dec_ref(v___f_2081_);
lean_dec_ref(v_inst_2080_);
v_selectables_2103_ = v_selectables_2085_;
goto v___jp_2102_;
}
else
{
lean_object* v_responseBody_2110_; 
v_responseBody_2110_ = lean_ctor_get(v_live_2071_, 2);
if (lean_obj_tag(v_responseBody_2110_) == 1)
{
lean_object* v_val_2111_; lean_object* v_recvSelector_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v_selectables_2117_; 
v_val_2111_ = lean_ctor_get(v_responseBody_2110_, 0);
v_recvSelector_2112_ = lean_ctor_get(v_inst_2080_, 3);
lean_inc_ref(v_recvSelector_2112_);
lean_dec_ref(v_inst_2080_);
lean_inc(v_val_2111_);
v___x_2113_ = lean_apply_1(v_recvSelector_2112_, v_val_2111_);
v___x_2114_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2114_, 0, lean_box(0));
lean_closure_set(v___x_2114_, 1, lean_box(0));
lean_closure_set(v___x_2114_, 2, lean_box(0));
lean_closure_set(v___x_2114_, 3, v___f_2081_);
lean_closure_set(v___x_2114_, 4, v___f_2082_);
v___x_2115_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2115_, 0, lean_box(0));
lean_closure_set(v___x_2115_, 1, lean_box(0));
lean_closure_set(v___x_2115_, 2, lean_box(0));
lean_closure_set(v___x_2115_, 3, v___f_2083_);
lean_closure_set(v___x_2115_, 4, v___x_2114_);
v___x_2116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2116_, 0, v___x_2113_);
lean_ctor_set(v___x_2116_, 1, v___x_2115_);
v_selectables_2117_ = lean_array_push(v_selectables_2085_, v___x_2116_);
v_selectables_2103_ = v_selectables_2117_;
goto v___jp_2102_;
}
else
{
lean_dec_ref(v___f_2083_);
lean_dec_ref(v___f_2082_);
lean_dec_ref(v___f_2081_);
lean_dec_ref(v_inst_2080_);
v_selectables_2103_ = v_selectables_2085_;
goto v___jp_2102_;
}
}
v___jp_2087_:
{
lean_object* v___x_2089_; uint8_t v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v___x_2089_ = lean_unsigned_to_nat(0u);
v___x_2090_ = 0;
v___x_2091_ = l_Std_Async_Selectable_one___redArg(v_selectables_2088_);
v___x_2092_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2089_, v___x_2090_, v___x_2091_, v___f_2067_);
v___x_2093_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2089_, v___x_2090_, v___x_2092_, v___f_2068_);
v___x_2094_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2089_, v___x_2090_, v___x_2093_, v___f_2069_);
return v___x_2094_;
}
v___jp_2095_:
{
if (v_response_2070_ == 0)
{
lean_dec_ref(v___f_2074_);
lean_dec_ref(v___f_2073_);
lean_dec_ref(v___x_2072_);
lean_dec_ref(v_live_2071_);
v_selectables_2088_ = v_selectables_2096_;
goto v___jp_2087_;
}
else
{
lean_object* v_response_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v_selectables_2101_; 
v_response_2097_ = lean_ctor_get(v_live_2071_, 1);
lean_inc_ref(v_response_2097_);
lean_dec_ref(v_live_2071_);
v___x_2098_ = l_Std_Channel_recvSelector___redArg(v___x_2072_, v_response_2097_);
v___x_2099_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2099_, 0, lean_box(0));
lean_closure_set(v___x_2099_, 1, lean_box(0));
lean_closure_set(v___x_2099_, 2, lean_box(0));
lean_closure_set(v___x_2099_, 3, v___f_2073_);
lean_closure_set(v___x_2099_, 4, v___f_2074_);
v___x_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2100_, 0, v___x_2098_);
lean_ctor_set(v___x_2100_, 1, v___x_2099_);
v_selectables_2101_ = lean_array_push(v_selectables_2096_, v___x_2100_);
v_selectables_2088_ = v_selectables_2101_;
goto v___jp_2087_;
}
}
v___jp_2102_:
{
if (v_requestBody_2075_ == 0)
{
lean_dec_ref(v___f_2078_);
lean_dec_ref(v___f_2077_);
lean_dec_ref(v___f_2076_);
v_selectables_2096_ = v_selectables_2103_;
goto v___jp_2095_;
}
else
{
lean_object* v_requestStream_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v_selectables_2109_; 
v_requestStream_2104_ = lean_ctor_get(v_live_2071_, 0);
lean_inc_ref(v_requestStream_2104_);
v___x_2105_ = l_Std_Http_Body_Stream_interestSelector(v_requestStream_2104_);
v___x_2106_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2106_, 0, lean_box(0));
lean_closure_set(v___x_2106_, 1, lean_box(0));
lean_closure_set(v___x_2106_, 2, lean_box(0));
lean_closure_set(v___x_2106_, 3, v___f_2076_);
lean_closure_set(v___x_2106_, 4, v___f_2077_);
v___x_2107_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2107_, 0, lean_box(0));
lean_closure_set(v___x_2107_, 1, lean_box(0));
lean_closure_set(v___x_2107_, 2, lean_box(0));
lean_closure_set(v___x_2107_, 3, v___f_2078_);
lean_closure_set(v___x_2107_, 4, v___x_2106_);
v___x_2108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2105_);
lean_ctor_set(v___x_2108_, 1, v___x_2107_);
v_selectables_2109_ = lean_array_push(v_selectables_2103_, v___x_2108_);
v_selectables_2096_ = v_selectables_2109_;
goto v___jp_2095_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15___boxed(lean_object** _args){
lean_object* v___f_2118_ = _args[0];
lean_object* v___f_2119_ = _args[1];
lean_object* v___f_2120_ = _args[2];
lean_object* v_response_2121_ = _args[3];
lean_object* v_live_2122_ = _args[4];
lean_object* v___x_2123_ = _args[5];
lean_object* v___f_2124_ = _args[6];
lean_object* v___f_2125_ = _args[7];
lean_object* v_requestBody_2126_ = _args[8];
lean_object* v___f_2127_ = _args[9];
lean_object* v___f_2128_ = _args[10];
lean_object* v___f_2129_ = _args[11];
lean_object* v_responseBody_2130_ = _args[12];
lean_object* v_inst_2131_ = _args[13];
lean_object* v___f_2132_ = _args[14];
lean_object* v___f_2133_ = _args[15];
lean_object* v___f_2134_ = _args[16];
lean_object* v_____r_2135_ = _args[17];
lean_object* v_selectables_2136_ = _args[18];
lean_object* v___y_2137_ = _args[19];
_start:
{
uint8_t v_response_boxed_2138_; uint8_t v_requestBody_boxed_2139_; uint8_t v_responseBody_boxed_2140_; lean_object* v_res_2141_; 
v_response_boxed_2138_ = lean_unbox(v_response_2121_);
v_requestBody_boxed_2139_ = lean_unbox(v_requestBody_2126_);
v_responseBody_boxed_2140_ = lean_unbox(v_responseBody_2130_);
v_res_2141_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(v___f_2118_, v___f_2119_, v___f_2120_, v_response_boxed_2138_, v_live_2122_, v___x_2123_, v___f_2124_, v___f_2125_, v_requestBody_boxed_2139_, v___f_2127_, v___f_2128_, v___f_2129_, v_responseBody_boxed_2140_, v_inst_2131_, v___f_2132_, v___f_2133_, v___f_2134_, v_____r_2135_, v_selectables_2136_);
return v_res_2141_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16(lean_object* v___f_2142_, lean_object* v_selectables_2143_, lean_object* v___f_2144_, lean_object* v_x_2145_){
_start:
{
if (lean_obj_tag(v_x_2145_) == 0)
{
lean_object* v_a_2147_; lean_object* v___x_2149_; uint8_t v_isShared_2150_; uint8_t v_isSharedCheck_2155_; 
lean_dec_ref(v___f_2144_);
lean_dec_ref(v_selectables_2143_);
lean_dec_ref(v___f_2142_);
v_a_2147_ = lean_ctor_get(v_x_2145_, 0);
v_isSharedCheck_2155_ = !lean_is_exclusive(v_x_2145_);
if (v_isSharedCheck_2155_ == 0)
{
v___x_2149_ = v_x_2145_;
v_isShared_2150_ = v_isSharedCheck_2155_;
goto v_resetjp_2148_;
}
else
{
lean_inc(v_a_2147_);
lean_dec(v_x_2145_);
v___x_2149_ = lean_box(0);
v_isShared_2150_ = v_isSharedCheck_2155_;
goto v_resetjp_2148_;
}
v_resetjp_2148_:
{
lean_object* v___x_2152_; 
if (v_isShared_2150_ == 0)
{
v___x_2152_ = v___x_2149_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2154_; 
v_reuseFailAlloc_2154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2154_, 0, v_a_2147_);
v___x_2152_ = v_reuseFailAlloc_2154_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
lean_object* v___x_2153_; 
v___x_2153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2153_, 0, v___x_2152_);
return v___x_2153_;
}
}
}
else
{
lean_object* v_a_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
v_a_2156_ = lean_ctor_get(v_x_2145_, 0);
lean_inc(v_a_2156_);
lean_dec_ref_known(v_x_2145_, 1);
v___x_2157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2157_, 0, v_a_2156_);
lean_ctor_set(v___x_2157_, 1, v___f_2142_);
v___x_2158_ = lean_array_push(v_selectables_2143_, v___x_2157_);
v___x_2159_ = lean_box(0);
v___x_2160_ = lean_apply_3(v___f_2144_, v___x_2159_, v___x_2158_, lean_box(0));
return v___x_2160_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16___boxed(lean_object* v___f_2161_, lean_object* v_selectables_2162_, lean_object* v___f_2163_, lean_object* v_x_2164_, lean_object* v___y_2165_){
_start:
{
lean_object* v_res_2166_; 
v_res_2166_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16(v___f_2161_, v_selectables_2162_, v___f_2163_, v_x_2164_);
return v_res_2166_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__19(lean_object* v_data_2167_){
_start:
{
lean_object* v___x_2168_; 
v___x_2168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2168_, 0, v_data_2167_);
return v___x_2168_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11(void){
_start:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2181_ = l_instInhabitedError;
v___x_2182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2182_, 0, v___x_2181_);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(lean_object* v_inst_2190_, lean_object* v_inst_2191_, lean_object* v_inst_2192_, lean_object* v_env_2193_, lean_object* v_live_2194_, lean_object* v_sources_2195_, uint8_t v_watchWrites_2196_){
_start:
{
lean_object* v_connectionContext_2198_; lean_object* v_handler_2199_; lean_object* v_socket_2200_; lean_object* v_outbox_2201_; lean_object* v_token_2202_; lean_object* v_recv_2203_; uint8_t v_response_2204_; uint8_t v_responseBody_2205_; uint8_t v_requestBody_2206_; lean_object* v___f_2207_; lean_object* v___f_2208_; lean_object* v___f_2209_; lean_object* v___f_2210_; lean_object* v___f_2211_; lean_object* v___f_2212_; lean_object* v___f_2213_; lean_object* v___f_2214_; lean_object* v___f_2215_; lean_object* v___f_2216_; lean_object* v___x_2217_; lean_object* v___f_2218_; lean_object* v___f_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___f_2225_; lean_object* v_selectables_2227_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v_selectables_2240_; 
v_connectionContext_2198_ = lean_ctor_get(v_env_2193_, 6);
lean_inc_ref(v_connectionContext_2198_);
v_handler_2199_ = lean_ctor_get(v_env_2193_, 0);
lean_inc(v_handler_2199_);
v_socket_2200_ = lean_ctor_get(v_env_2193_, 3);
lean_inc(v_socket_2200_);
v_outbox_2201_ = lean_ctor_get(v_env_2193_, 4);
lean_inc_ref(v_outbox_2201_);
lean_dec_ref(v_env_2193_);
v_token_2202_ = lean_ctor_get(v_connectionContext_2198_, 1);
lean_inc_ref(v_token_2202_);
lean_dec_ref(v_connectionContext_2198_);
v_recv_2203_ = lean_ctor_get(v_sources_2195_, 0);
v_response_2204_ = lean_ctor_get_uint8(v_sources_2195_, sizeof(void*)*2);
v_responseBody_2205_ = lean_ctor_get_uint8(v_sources_2195_, sizeof(void*)*2 + 1);
v_requestBody_2206_ = lean_ctor_get_uint8(v_sources_2195_, sizeof(void*)*2 + 2);
v___f_2207_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__0));
v___f_2208_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__1));
v___f_2209_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__2));
v___f_2210_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__3));
v___f_2211_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__4));
v___f_2212_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__5));
v___f_2213_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__6));
v___f_2214_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__7));
v___f_2215_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__8));
v___f_2216_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__9));
v___x_2217_ = lean_box(v_responseBody_2205_);
lean_inc_ref_n(v_inst_2192_, 2);
lean_inc_ref_n(v_live_2194_, 2);
v___f_2218_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__13___boxed), 9, 7);
lean_closure_set(v___f_2218_, 0, v_inst_2191_);
lean_closure_set(v___f_2218_, 1, v_handler_2199_);
lean_closure_set(v___f_2218_, 2, v___f_2216_);
lean_closure_set(v___f_2218_, 3, v___x_2217_);
lean_closure_set(v___f_2218_, 4, v_live_2194_);
lean_closure_set(v___f_2218_, 5, v_inst_2192_);
lean_closure_set(v___f_2218_, 6, v___f_2215_);
v___f_2219_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__10));
v___x_2220_ = l_Std_CancellationToken_selector(v_token_2202_);
v___x_2221_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__11);
v___x_2222_ = lean_box(v_response_2204_);
v___x_2223_ = lean_box(v_requestBody_2206_);
v___x_2224_ = lean_box(v_responseBody_2205_);
lean_inc_ref(v___f_2218_);
v___f_2225_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15___boxed), 20, 17);
lean_closure_set(v___f_2225_, 0, v___f_2214_);
lean_closure_set(v___f_2225_, 1, v___f_2218_);
lean_closure_set(v___f_2225_, 2, v___f_2219_);
lean_closure_set(v___f_2225_, 3, v___x_2222_);
lean_closure_set(v___f_2225_, 4, v_live_2194_);
lean_closure_set(v___f_2225_, 5, v___x_2221_);
lean_closure_set(v___f_2225_, 6, v___f_2211_);
lean_closure_set(v___f_2225_, 7, v___f_2213_);
lean_closure_set(v___f_2225_, 8, v___x_2223_);
lean_closure_set(v___f_2225_, 9, v___f_2210_);
lean_closure_set(v___f_2225_, 10, v___f_2212_);
lean_closure_set(v___f_2225_, 11, v___f_2211_);
lean_closure_set(v___f_2225_, 12, v___x_2224_);
lean_closure_set(v___f_2225_, 13, v_inst_2192_);
lean_closure_set(v___f_2225_, 14, v___f_2210_);
lean_closure_set(v___f_2225_, 15, v___f_2209_);
lean_closure_set(v___f_2225_, 16, v___f_2211_);
v___x_2237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2237_, 0, v___x_2220_);
lean_ctor_set(v___x_2237_, 1, v___f_2207_);
v___x_2238_ = lean_unsigned_to_nat(1u);
v___x_2239_ = lean_mk_empty_array_with_capacity(v___x_2238_);
v_selectables_2240_ = lean_array_push(v___x_2239_, v___x_2237_);
if (lean_obj_tag(v_recv_2203_) == 1)
{
lean_object* v_val_2241_; lean_object* v_recvSelector_2242_; uint64_t v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v_selectables_2248_; 
v_val_2241_ = lean_ctor_get(v_recv_2203_, 0);
v_recvSelector_2242_ = lean_ctor_get(v_inst_2190_, 2);
lean_inc_ref(v_recvSelector_2242_);
lean_dec_ref(v_inst_2190_);
v___x_2243_ = lean_uint64_of_nat(v_val_2241_);
v___x_2244_ = lean_box_uint64(v___x_2243_);
v___x_2245_ = lean_apply_2(v_recvSelector_2242_, v_socket_2200_, v___x_2244_);
v___x_2246_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___closed__14));
v___x_2247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2245_);
lean_ctor_set(v___x_2247_, 1, v___x_2246_);
v_selectables_2248_ = lean_array_push(v_selectables_2240_, v___x_2247_);
v_selectables_2227_ = v_selectables_2248_;
goto v___jp_2226_;
}
else
{
lean_dec(v_socket_2200_);
lean_dec_ref(v_inst_2190_);
v_selectables_2227_ = v_selectables_2240_;
goto v___jp_2226_;
}
v___jp_2226_:
{
if (v_watchWrites_2196_ == 0)
{
lean_object* v___x_2228_; lean_object* v___x_2229_; 
lean_dec_ref(v___f_2225_);
lean_dec_ref(v_outbox_2201_);
v___x_2228_ = lean_box(0);
v___x_2229_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__15(v___f_2214_, v___f_2218_, v___f_2219_, v_response_2204_, v_live_2194_, v___x_2221_, v___f_2211_, v___f_2213_, v_requestBody_2206_, v___f_2210_, v___f_2212_, v___f_2211_, v_responseBody_2205_, v_inst_2192_, v___f_2210_, v___f_2209_, v___f_2211_, v___x_2228_, v_selectables_2227_);
return v___x_2229_;
}
else
{
lean_object* v___f_2230_; lean_object* v___x_2231_; uint8_t v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
lean_dec_ref(v___f_2218_);
lean_dec_ref(v_live_2194_);
lean_dec_ref(v_inst_2192_);
v___f_2230_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___lam__16___boxed), 5, 3);
lean_closure_set(v___f_2230_, 0, v___f_2208_);
lean_closure_set(v___f_2230_, 1, v_selectables_2227_);
lean_closure_set(v___f_2230_, 2, v___f_2225_);
v___x_2231_ = lean_unsigned_to_nat(0u);
v___x_2232_ = 0;
v___x_2233_ = l_Std_Http_Internal_Outbox_lateSelector___redArg(v_outbox_2201_);
lean_dec_ref(v_outbox_2201_);
v___x_2234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2233_);
v___x_2235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2235_, 0, v___x_2234_);
v___x_2236_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2231_, v___x_2232_, v___x_2235_, v___f_2230_);
return v___x_2236_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg___boxed(lean_object* v_inst_2249_, lean_object* v_inst_2250_, lean_object* v_inst_2251_, lean_object* v_env_2252_, lean_object* v_live_2253_, lean_object* v_sources_2254_, lean_object* v_watchWrites_2255_, lean_object* v_a_2256_){
_start:
{
uint8_t v_watchWrites_boxed_2257_; lean_object* v_res_2258_; 
v_watchWrites_boxed_2257_ = lean_unbox(v_watchWrites_2255_);
v_res_2258_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(v_inst_2249_, v_inst_2250_, v_inst_2251_, v_env_2252_, v_live_2253_, v_sources_2254_, v_watchWrites_boxed_2257_);
lean_dec_ref(v_sources_2254_);
return v_res_2258_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll(lean_object* v_00_u03b1_2259_, lean_object* v_00_u03c3_2260_, lean_object* v_00_u03b2_2261_, lean_object* v_inst_2262_, lean_object* v_inst_2263_, lean_object* v_inst_2264_, lean_object* v_env_2265_, lean_object* v_live_2266_, lean_object* v_sources_2267_, uint8_t v_watchWrites_2268_){
_start:
{
lean_object* v___x_2270_; 
v___x_2270_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(v_inst_2262_, v_inst_2263_, v_inst_2264_, v_env_2265_, v_live_2266_, v_sources_2267_, v_watchWrites_2268_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___boxed(lean_object* v_00_u03b1_2271_, lean_object* v_00_u03c3_2272_, lean_object* v_00_u03b2_2273_, lean_object* v_inst_2274_, lean_object* v_inst_2275_, lean_object* v_inst_2276_, lean_object* v_env_2277_, lean_object* v_live_2278_, lean_object* v_sources_2279_, lean_object* v_watchWrites_2280_, lean_object* v_a_2281_){
_start:
{
uint8_t v_watchWrites_boxed_2282_; lean_object* v_res_2283_; 
v_watchWrites_boxed_2282_ = lean_unbox(v_watchWrites_2280_);
v_res_2283_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll(v_00_u03b1_2271_, v_00_u03c3_2272_, v_00_u03b2_2273_, v_inst_2274_, v_inst_2275_, v_inst_2276_, v_env_2277_, v_live_2278_, v_sources_2279_, v_watchWrites_boxed_2282_);
lean_dec_ref(v_sources_2279_);
return v_res_2283_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0(lean_object* v_x_2284_){
_start:
{
lean_object* v_r_2287_; 
if (lean_obj_tag(v_x_2284_) == 0)
{
lean_object* v_a_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2298_; 
v_a_2290_ = lean_ctor_get(v_x_2284_, 0);
v_isSharedCheck_2298_ = !lean_is_exclusive(v_x_2284_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2292_ = v_x_2284_;
v_isShared_2293_ = v_isSharedCheck_2298_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_a_2290_);
lean_dec(v_x_2284_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2298_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2295_; 
if (v_isShared_2293_ == 0)
{
v___x_2295_ = v___x_2292_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v_a_2290_);
v___x_2295_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
lean_object* v___x_2296_; 
v___x_2296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2296_, 0, v___x_2295_);
return v___x_2296_;
}
}
}
else
{
lean_object* v_a_2299_; lean_object* v_a_2300_; 
v_a_2299_ = lean_ctor_get(v_x_2284_, 0);
lean_inc(v_a_2299_);
lean_dec_ref_known(v_x_2284_, 1);
v_a_2300_ = lean_ctor_get(v_a_2299_, 0);
lean_inc(v_a_2300_);
lean_dec(v_a_2299_);
v_r_2287_ = v_a_2300_;
goto v___jp_2286_;
}
v___jp_2286_:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; 
v___x_2288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2288_, 0, v_r_2287_);
v___x_2289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2288_);
return v___x_2289_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0___boxed(lean_object* v_x_2301_, lean_object* v___y_2302_){
_start:
{
lean_object* v_res_2303_; 
v_res_2303_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__0(v_x_2301_);
return v_res_2303_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1(lean_object* v_line_2304_, lean_object* v_a_2305_, lean_object* v_live_2306_, lean_object* v_x_2307_){
_start:
{
if (lean_obj_tag(v_x_2307_) == 0)
{
lean_object* v_a_2309_; lean_object* v___x_2311_; uint8_t v_isShared_2312_; uint8_t v_isSharedCheck_2321_; 
v_a_2309_ = lean_ctor_get(v_x_2307_, 0);
v_isSharedCheck_2321_ = !lean_is_exclusive(v_x_2307_);
if (v_isSharedCheck_2321_ == 0)
{
v___x_2311_ = v_x_2307_;
v_isShared_2312_ = v_isSharedCheck_2321_;
goto v_resetjp_2310_;
}
else
{
lean_inc(v_a_2309_);
lean_dec(v_x_2307_);
v___x_2311_ = lean_box(0);
v_isShared_2312_ = v_isSharedCheck_2321_;
goto v_resetjp_2310_;
}
v_resetjp_2310_:
{
lean_object* v___x_2314_; 
if (v_isShared_2312_ == 0)
{
v___x_2314_ = v___x_2311_;
goto v_reusejp_2313_;
}
else
{
lean_object* v_reuseFailAlloc_2320_; 
v_reuseFailAlloc_2320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2320_, 0, v_a_2309_);
v___x_2314_ = v_reuseFailAlloc_2320_;
goto v_reusejp_2313_;
}
v_reusejp_2313_:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; 
v___x_2315_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2315_, 0, v_line_2304_);
lean_ctor_set(v___x_2315_, 1, v_a_2305_);
lean_ctor_set(v___x_2315_, 2, v___x_2314_);
v___x_2316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2316_, 0, v___x_2315_);
lean_ctor_set(v___x_2316_, 1, v_live_2306_);
v___x_2317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2317_, 0, v___x_2316_);
v___x_2318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2317_);
v___x_2319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2319_, 0, v___x_2318_);
return v___x_2319_;
}
}
}
else
{
lean_object* v___x_2322_; 
lean_dec_ref(v_live_2306_);
lean_dec(v_a_2305_);
lean_dec_ref(v_line_2304_);
v___x_2322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2322_, 0, v_x_2307_);
return v___x_2322_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1___boxed(lean_object* v_line_2323_, lean_object* v_a_2324_, lean_object* v_live_2325_, lean_object* v_x_2326_, lean_object* v___y_2327_){
_start:
{
lean_object* v_res_2328_; 
v_res_2328_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1(v_line_2323_, v_a_2324_, v_live_2325_, v_x_2326_);
return v_res_2328_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2(lean_object* v_line_2329_, lean_object* v_a_2330_, lean_object* v_x_2331_, lean_object* v_requestStream_2332_, lean_object* v_response_2333_, lean_object* v___x_2334_, lean_object* v_continueAnswer_2335_, lean_object* v_____r_2336_){
_start:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; 
v___x_2338_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2338_, 0, v_line_2329_);
lean_ctor_set(v___x_2338_, 1, v_a_2330_);
lean_ctor_set(v___x_2338_, 2, v_x_2331_);
v___x_2339_ = lean_box(0);
v___x_2340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2340_, 0, v_requestStream_2332_);
lean_ctor_set(v___x_2340_, 1, v_response_2333_);
lean_ctor_set(v___x_2340_, 2, v___x_2339_);
lean_ctor_set(v___x_2340_, 3, v___x_2334_);
lean_ctor_set(v___x_2340_, 4, v_continueAnswer_2335_);
v___x_2341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2341_, 0, v___x_2338_);
lean_ctor_set(v___x_2341_, 1, v___x_2340_);
v___x_2342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2341_);
v___x_2343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2343_, 0, v___x_2342_);
v___x_2344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2343_);
return v___x_2344_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2___boxed(lean_object* v_line_2345_, lean_object* v_a_2346_, lean_object* v_x_2347_, lean_object* v_requestStream_2348_, lean_object* v_response_2349_, lean_object* v___x_2350_, lean_object* v_continueAnswer_2351_, lean_object* v_____r_2352_, lean_object* v___y_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2(v_line_2345_, v_a_2346_, v_x_2347_, v_requestStream_2348_, v_response_2349_, v___x_2350_, v_continueAnswer_2351_, v_____r_2352_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3(lean_object* v___f_2355_, lean_object* v_x_2356_){
_start:
{
if (lean_obj_tag(v_x_2356_) == 0)
{
lean_object* v_a_2358_; lean_object* v___x_2360_; uint8_t v_isShared_2361_; uint8_t v_isSharedCheck_2366_; 
lean_dec_ref(v___f_2355_);
v_a_2358_ = lean_ctor_get(v_x_2356_, 0);
v_isSharedCheck_2366_ = !lean_is_exclusive(v_x_2356_);
if (v_isSharedCheck_2366_ == 0)
{
v___x_2360_ = v_x_2356_;
v_isShared_2361_ = v_isSharedCheck_2366_;
goto v_resetjp_2359_;
}
else
{
lean_inc(v_a_2358_);
lean_dec(v_x_2356_);
v___x_2360_ = lean_box(0);
v_isShared_2361_ = v_isSharedCheck_2366_;
goto v_resetjp_2359_;
}
v_resetjp_2359_:
{
lean_object* v___x_2363_; 
if (v_isShared_2361_ == 0)
{
v___x_2363_ = v___x_2360_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v_a_2358_);
v___x_2363_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
lean_object* v___x_2364_; 
v___x_2364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2364_, 0, v___x_2363_);
return v___x_2364_;
}
}
}
else
{
lean_object* v_a_2367_; lean_object* v___x_2368_; 
v_a_2367_ = lean_ctor_get(v_x_2356_, 0);
lean_inc(v_a_2367_);
lean_dec_ref_known(v_x_2356_, 1);
v___x_2368_ = lean_apply_2(v___f_2355_, v_a_2367_, lean_box(0));
return v___x_2368_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3___boxed(lean_object* v___f_2369_, lean_object* v_x_2370_, lean_object* v___y_2371_){
_start:
{
lean_object* v_res_2372_; 
v_res_2372_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3(v___f_2369_, v_x_2370_);
return v_res_2372_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4(lean_object* v_close_2373_, lean_object* v_body_2374_, uint8_t v___x_2375_, lean_object* v___f_2376_, lean_object* v___f_2377_, lean_object* v_x_2378_){
_start:
{
if (lean_obj_tag(v_x_2378_) == 0)
{
lean_object* v_a_2380_; lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2388_; 
lean_dec_ref(v___f_2377_);
lean_dec_ref(v___f_2376_);
lean_dec(v_body_2374_);
lean_dec_ref(v_close_2373_);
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
lean_object* v_a_2389_; uint8_t v___x_2390_; 
v_a_2389_ = lean_ctor_get(v_x_2378_, 0);
lean_inc(v_a_2389_);
lean_dec_ref_known(v_x_2378_, 1);
v___x_2390_ = lean_unbox(v_a_2389_);
lean_dec(v_a_2389_);
if (v___x_2390_ == 0)
{
lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; 
lean_dec_ref(v___f_2377_);
v___x_2391_ = lean_unsigned_to_nat(0u);
v___x_2392_ = lean_apply_2(v_close_2373_, v_body_2374_, lean_box(0));
v___x_2393_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2391_, v___x_2375_, v___x_2392_, v___f_2376_);
return v___x_2393_;
}
else
{
lean_object* v___x_2394_; lean_object* v___x_2395_; 
lean_dec_ref(v___f_2376_);
lean_dec(v_body_2374_);
lean_dec_ref(v_close_2373_);
v___x_2394_ = lean_box(0);
v___x_2395_ = lean_apply_2(v___f_2377_, v___x_2394_, lean_box(0));
return v___x_2395_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4___boxed(lean_object* v_close_2396_, lean_object* v_body_2397_, lean_object* v___x_2398_, lean_object* v___f_2399_, lean_object* v___f_2400_, lean_object* v_x_2401_, lean_object* v___y_2402_){
_start:
{
uint8_t v___x_1987__boxed_2403_; lean_object* v_res_2404_; 
v___x_1987__boxed_2403_ = lean_unbox(v___x_2398_);
v_res_2404_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4(v_close_2396_, v_body_2397_, v___x_1987__boxed_2403_, v___f_2399_, v___f_2400_, v_x_2401_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5(lean_object* v_line_2405_, lean_object* v_a_2406_, lean_object* v_live_2407_, lean_object* v_requestStream_2408_, lean_object* v_response_2409_, lean_object* v___x_2410_, lean_object* v_continueAnswer_2411_, lean_object* v_close_2412_, lean_object* v_body_2413_, uint8_t v___x_2414_, lean_object* v_isClosed_2415_, lean_object* v_x_2416_){
_start:
{
if (lean_obj_tag(v_x_2416_) == 0)
{
lean_object* v_a_2424_; lean_object* v___x_2426_; uint8_t v_isShared_2427_; uint8_t v_isSharedCheck_2432_; 
lean_dec_ref(v_isClosed_2415_);
lean_dec(v_body_2413_);
lean_dec_ref(v_close_2412_);
lean_dec(v_continueAnswer_2411_);
lean_dec(v___x_2410_);
lean_dec_ref(v_response_2409_);
lean_dec_ref(v_requestStream_2408_);
lean_dec_ref(v_live_2407_);
lean_dec(v_a_2406_);
lean_dec_ref(v_line_2405_);
v_a_2424_ = lean_ctor_get(v_x_2416_, 0);
v_isSharedCheck_2432_ = !lean_is_exclusive(v_x_2416_);
if (v_isSharedCheck_2432_ == 0)
{
v___x_2426_ = v_x_2416_;
v_isShared_2427_ = v_isSharedCheck_2432_;
goto v_resetjp_2425_;
}
else
{
lean_inc(v_a_2424_);
lean_dec(v_x_2416_);
v___x_2426_ = lean_box(0);
v_isShared_2427_ = v_isSharedCheck_2432_;
goto v_resetjp_2425_;
}
v_resetjp_2425_:
{
lean_object* v___x_2429_; 
if (v_isShared_2427_ == 0)
{
v___x_2429_ = v___x_2426_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v_a_2424_);
v___x_2429_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
lean_object* v___x_2430_; 
v___x_2430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2429_);
return v___x_2430_;
}
}
}
else
{
lean_object* v_a_2433_; 
v_a_2433_ = lean_ctor_get(v_x_2416_, 0);
if (lean_obj_tag(v_a_2433_) == 1)
{
lean_object* v_val_2434_; 
v_val_2434_ = lean_ctor_get(v_a_2433_, 0);
if (lean_obj_tag(v_val_2434_) == 0)
{
lean_object* v___f_2435_; lean_object* v___f_2436_; lean_object* v___x_2437_; lean_object* v___f_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; 
lean_dec_ref(v_live_2407_);
v___f_2435_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__2___boxed), 9, 7);
lean_closure_set(v___f_2435_, 0, v_line_2405_);
lean_closure_set(v___f_2435_, 1, v_a_2406_);
lean_closure_set(v___f_2435_, 2, v_x_2416_);
lean_closure_set(v___f_2435_, 3, v_requestStream_2408_);
lean_closure_set(v___f_2435_, 4, v_response_2409_);
lean_closure_set(v___f_2435_, 5, v___x_2410_);
lean_closure_set(v___f_2435_, 6, v_continueAnswer_2411_);
lean_inc_ref(v___f_2435_);
v___f_2436_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2436_, 0, v___f_2435_);
v___x_2437_ = lean_box(v___x_2414_);
lean_inc(v_body_2413_);
v___f_2438_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_2438_, 0, v_close_2412_);
lean_closure_set(v___f_2438_, 1, v_body_2413_);
lean_closure_set(v___f_2438_, 2, v___x_2437_);
lean_closure_set(v___f_2438_, 3, v___f_2436_);
lean_closure_set(v___f_2438_, 4, v___f_2435_);
v___x_2439_ = lean_unsigned_to_nat(0u);
v___x_2440_ = lean_apply_2(v_isClosed_2415_, v_body_2413_, lean_box(0));
v___x_2441_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2439_, v___x_2414_, v___x_2440_, v___f_2438_);
return v___x_2441_;
}
else
{
lean_dec_ref(v_isClosed_2415_);
lean_dec(v_body_2413_);
lean_dec_ref(v_close_2412_);
lean_dec(v_continueAnswer_2411_);
lean_dec(v___x_2410_);
lean_dec_ref(v_response_2409_);
lean_dec_ref(v_requestStream_2408_);
goto v___jp_2418_;
}
}
else
{
lean_dec_ref(v_isClosed_2415_);
lean_dec(v_body_2413_);
lean_dec_ref(v_close_2412_);
lean_dec(v_continueAnswer_2411_);
lean_dec(v___x_2410_);
lean_dec_ref(v_response_2409_);
lean_dec_ref(v_requestStream_2408_);
goto v___jp_2418_;
}
}
v___jp_2418_:
{
lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; 
v___x_2419_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2419_, 0, v_line_2405_);
lean_ctor_set(v___x_2419_, 1, v_a_2406_);
lean_ctor_set(v___x_2419_, 2, v_x_2416_);
v___x_2420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
lean_ctor_set(v___x_2420_, 1, v_live_2407_);
v___x_2421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2421_, 0, v___x_2420_);
v___x_2422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2422_, 0, v___x_2421_);
v___x_2423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2423_, 0, v___x_2422_);
return v___x_2423_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5___boxed(lean_object* v_line_2442_, lean_object* v_a_2443_, lean_object* v_live_2444_, lean_object* v_requestStream_2445_, lean_object* v_response_2446_, lean_object* v___x_2447_, lean_object* v_continueAnswer_2448_, lean_object* v_close_2449_, lean_object* v_body_2450_, lean_object* v___x_2451_, lean_object* v_isClosed_2452_, lean_object* v_x_2453_, lean_object* v___y_2454_){
_start:
{
uint8_t v___x_2036__boxed_2455_; lean_object* v_res_2456_; 
v___x_2036__boxed_2455_ = lean_unbox(v___x_2451_);
v_res_2456_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5(v_line_2442_, v_a_2443_, v_live_2444_, v_requestStream_2445_, v_response_2446_, v___x_2447_, v_continueAnswer_2448_, v_close_2449_, v_body_2450_, v___x_2036__boxed_2455_, v_isClosed_2452_, v_x_2453_);
return v_res_2456_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6(lean_object* v_s_2459_, lean_object* v_line_2460_, lean_object* v_live_2461_, lean_object* v_requestStream_2462_, lean_object* v_response_2463_, lean_object* v___x_2464_, lean_object* v_continueAnswer_2465_, lean_object* v_close_2466_, lean_object* v_body_2467_, lean_object* v_isClosed_2468_, lean_object* v_tryRecv_2469_, lean_object* v___f_2470_, lean_object* v_x_2471_){
_start:
{
if (lean_obj_tag(v_x_2471_) == 0)
{
lean_object* v_a_2473_; lean_object* v___x_2475_; uint8_t v_isShared_2476_; uint8_t v_isSharedCheck_2481_; 
lean_dec_ref(v___f_2470_);
lean_dec_ref(v_tryRecv_2469_);
lean_dec_ref(v_isClosed_2468_);
lean_dec(v_body_2467_);
lean_dec_ref(v_close_2466_);
lean_dec(v_continueAnswer_2465_);
lean_dec(v___x_2464_);
lean_dec_ref(v_response_2463_);
lean_dec_ref(v_requestStream_2462_);
lean_dec_ref(v_live_2461_);
lean_dec_ref(v_line_2460_);
lean_dec_ref(v_s_2459_);
v_a_2473_ = lean_ctor_get(v_x_2471_, 0);
v_isSharedCheck_2481_ = !lean_is_exclusive(v_x_2471_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2475_ = v_x_2471_;
v_isShared_2476_ = v_isSharedCheck_2481_;
goto v_resetjp_2474_;
}
else
{
lean_inc(v_a_2473_);
lean_dec(v_x_2471_);
v___x_2475_ = lean_box(0);
v_isShared_2476_ = v_isSharedCheck_2481_;
goto v_resetjp_2474_;
}
v_resetjp_2474_:
{
lean_object* v___x_2478_; 
if (v_isShared_2476_ == 0)
{
v___x_2478_ = v___x_2475_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v_a_2473_);
v___x_2478_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
lean_object* v___x_2479_; 
v___x_2479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2479_, 0, v___x_2478_);
return v___x_2479_;
}
}
}
else
{
lean_object* v_a_2482_; lean_object* v___x_2484_; uint8_t v_isShared_2485_; uint8_t v_isSharedCheck_2503_; 
v_a_2482_ = lean_ctor_get(v_x_2471_, 0);
v_isSharedCheck_2503_ = !lean_is_exclusive(v_x_2471_);
if (v_isSharedCheck_2503_ == 0)
{
v___x_2484_ = v_x_2471_;
v_isShared_2485_ = v_isSharedCheck_2503_;
goto v_resetjp_2483_;
}
else
{
lean_inc(v_a_2482_);
lean_dec(v_x_2471_);
v___x_2484_ = lean_box(0);
v_isShared_2485_ = v_isSharedCheck_2503_;
goto v_resetjp_2483_;
}
v_resetjp_2483_:
{
uint8_t v___x_2486_; 
lean_inc(v_a_2482_);
lean_inc_ref(v_line_2460_);
v___x_2486_ = l_Std_Http_Server_Driver_writesBody(v_s_2459_, v_line_2460_, v_a_2482_);
if (v___x_2486_ == 0)
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2491_; 
lean_dec_ref(v___f_2470_);
lean_dec_ref(v_tryRecv_2469_);
lean_dec_ref(v_isClosed_2468_);
lean_dec(v_body_2467_);
lean_dec_ref(v_close_2466_);
lean_dec(v_continueAnswer_2465_);
lean_dec(v___x_2464_);
lean_dec_ref(v_response_2463_);
lean_dec_ref(v_requestStream_2462_);
v___x_2487_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___closed__0));
v___x_2488_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2488_, 0, v_line_2460_);
lean_ctor_set(v___x_2488_, 1, v_a_2482_);
lean_ctor_set(v___x_2488_, 2, v___x_2487_);
v___x_2489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2488_);
lean_ctor_set(v___x_2489_, 1, v_live_2461_);
if (v_isShared_2485_ == 0)
{
lean_ctor_set(v___x_2484_, 0, v___x_2489_);
v___x_2491_ = v___x_2484_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2493_; 
v_reuseFailAlloc_2493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2493_, 0, v___x_2489_);
v___x_2491_ = v_reuseFailAlloc_2493_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
lean_object* v___x_2492_; 
v___x_2492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2492_, 0, v___x_2491_);
return v___x_2492_;
}
}
else
{
lean_object* v___f_2494_; uint8_t v___x_2495_; lean_object* v___x_2496_; lean_object* v___f_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; 
lean_del_object(v___x_2484_);
lean_inc_ref(v_live_2461_);
lean_inc(v_a_2482_);
lean_inc_ref(v_line_2460_);
v___f_2494_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_2494_, 0, v_line_2460_);
lean_closure_set(v___f_2494_, 1, v_a_2482_);
lean_closure_set(v___f_2494_, 2, v_live_2461_);
v___x_2495_ = 0;
v___x_2496_ = lean_box(v___x_2495_);
lean_inc(v_body_2467_);
v___f_2497_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__5___boxed), 13, 11);
lean_closure_set(v___f_2497_, 0, v_line_2460_);
lean_closure_set(v___f_2497_, 1, v_a_2482_);
lean_closure_set(v___f_2497_, 2, v_live_2461_);
lean_closure_set(v___f_2497_, 3, v_requestStream_2462_);
lean_closure_set(v___f_2497_, 4, v_response_2463_);
lean_closure_set(v___f_2497_, 5, v___x_2464_);
lean_closure_set(v___f_2497_, 6, v_continueAnswer_2465_);
lean_closure_set(v___f_2497_, 7, v_close_2466_);
lean_closure_set(v___f_2497_, 8, v_body_2467_);
lean_closure_set(v___f_2497_, 9, v___x_2496_);
lean_closure_set(v___f_2497_, 10, v_isClosed_2468_);
v___x_2498_ = lean_unsigned_to_nat(0u);
v___x_2499_ = lean_apply_2(v_tryRecv_2469_, v_body_2467_, lean_box(0));
v___x_2500_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2498_, v___x_2495_, v___x_2499_, v___f_2497_);
v___x_2501_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2498_, v___x_2495_, v___x_2500_, v___f_2494_);
v___x_2502_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2498_, v___x_2495_, v___x_2501_, v___f_2470_);
return v___x_2502_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___boxed(lean_object* v_s_2504_, lean_object* v_line_2505_, lean_object* v_live_2506_, lean_object* v_requestStream_2507_, lean_object* v_response_2508_, lean_object* v___x_2509_, lean_object* v_continueAnswer_2510_, lean_object* v_close_2511_, lean_object* v_body_2512_, lean_object* v_isClosed_2513_, lean_object* v_tryRecv_2514_, lean_object* v___f_2515_, lean_object* v_x_2516_, lean_object* v___y_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6(v_s_2504_, v_line_2505_, v_live_2506_, v_requestStream_2507_, v_response_2508_, v___x_2509_, v_continueAnswer_2510_, v_close_2511_, v_body_2512_, v_isClosed_2513_, v_tryRecv_2514_, v___f_2515_, v_x_2516_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(lean_object* v_inst_2520_, lean_object* v_s_2521_, lean_object* v_live_2522_, lean_object* v_res_2523_){
_start:
{
lean_object* v_requestStream_2525_; lean_object* v_response_2526_; lean_object* v_continueAnswer_2527_; lean_object* v___x_2529_; uint8_t v_isShared_2530_; uint8_t v_isSharedCheck_2548_; 
v_requestStream_2525_ = lean_ctor_get(v_live_2522_, 0);
v_response_2526_ = lean_ctor_get(v_live_2522_, 1);
v_continueAnswer_2527_ = lean_ctor_get(v_live_2522_, 4);
v_isSharedCheck_2548_ = !lean_is_exclusive(v_live_2522_);
if (v_isSharedCheck_2548_ == 0)
{
lean_object* v_unused_2549_; lean_object* v_unused_2550_; 
v_unused_2549_ = lean_ctor_get(v_live_2522_, 3);
lean_dec(v_unused_2549_);
v_unused_2550_ = lean_ctor_get(v_live_2522_, 2);
lean_dec(v_unused_2550_);
v___x_2529_ = v_live_2522_;
v_isShared_2530_ = v_isSharedCheck_2548_;
goto v_resetjp_2528_;
}
else
{
lean_inc(v_continueAnswer_2527_);
lean_inc(v_response_2526_);
lean_inc(v_requestStream_2525_);
lean_dec(v_live_2522_);
v___x_2529_ = lean_box(0);
v_isShared_2530_ = v_isSharedCheck_2548_;
goto v_resetjp_2528_;
}
v_resetjp_2528_:
{
lean_object* v_line_2531_; lean_object* v_body_2532_; lean_object* v_close_2533_; lean_object* v_isClosed_2534_; lean_object* v_tryRecv_2535_; lean_object* v_getKnownSize_2536_; lean_object* v___f_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v_live_2541_; 
v_line_2531_ = lean_ctor_get(v_res_2523_, 0);
lean_inc_ref(v_line_2531_);
v_body_2532_ = lean_ctor_get(v_res_2523_, 1);
lean_inc_n(v_body_2532_, 2);
lean_dec_ref(v_res_2523_);
v_close_2533_ = lean_ctor_get(v_inst_2520_, 1);
lean_inc_ref(v_close_2533_);
v_isClosed_2534_ = lean_ctor_get(v_inst_2520_, 2);
lean_inc_ref(v_isClosed_2534_);
v_tryRecv_2535_ = lean_ctor_get(v_inst_2520_, 4);
lean_inc_ref(v_tryRecv_2535_);
v_getKnownSize_2536_ = lean_ctor_get(v_inst_2520_, 5);
lean_inc_ref(v_getKnownSize_2536_);
lean_dec_ref(v_inst_2520_);
v___f_2537_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___closed__0));
v___x_2538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2538_, 0, v_body_2532_);
v___x_2539_ = lean_box(0);
lean_inc(v_continueAnswer_2527_);
lean_inc_ref(v_response_2526_);
lean_inc_ref(v_requestStream_2525_);
if (v_isShared_2530_ == 0)
{
lean_ctor_set(v___x_2529_, 3, v___x_2539_);
lean_ctor_set(v___x_2529_, 2, v___x_2538_);
v_live_2541_ = v___x_2529_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2547_, 0, v_requestStream_2525_);
lean_ctor_set(v_reuseFailAlloc_2547_, 1, v_response_2526_);
lean_ctor_set(v_reuseFailAlloc_2547_, 2, v___x_2538_);
lean_ctor_set(v_reuseFailAlloc_2547_, 3, v___x_2539_);
lean_ctor_set(v_reuseFailAlloc_2547_, 4, v_continueAnswer_2527_);
v_live_2541_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
lean_object* v___f_2542_; lean_object* v___x_2543_; uint8_t v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; 
lean_inc(v_body_2532_);
v___f_2542_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___lam__6___boxed), 14, 12);
lean_closure_set(v___f_2542_, 0, v_s_2521_);
lean_closure_set(v___f_2542_, 1, v_line_2531_);
lean_closure_set(v___f_2542_, 2, v_live_2541_);
lean_closure_set(v___f_2542_, 3, v_requestStream_2525_);
lean_closure_set(v___f_2542_, 4, v_response_2526_);
lean_closure_set(v___f_2542_, 5, v___x_2539_);
lean_closure_set(v___f_2542_, 6, v_continueAnswer_2527_);
lean_closure_set(v___f_2542_, 7, v_close_2533_);
lean_closure_set(v___f_2542_, 8, v_body_2532_);
lean_closure_set(v___f_2542_, 9, v_isClosed_2534_);
lean_closure_set(v___f_2542_, 10, v_tryRecv_2535_);
lean_closure_set(v___f_2542_, 11, v___f_2537_);
v___x_2543_ = lean_unsigned_to_nat(0u);
v___x_2544_ = 0;
v___x_2545_ = lean_apply_2(v_getKnownSize_2536_, v_body_2532_, lean_box(0));
v___x_2546_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2543_, v___x_2544_, v___x_2545_, v___f_2542_);
return v___x_2546_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg___boxed(lean_object* v_inst_2551_, lean_object* v_s_2552_, lean_object* v_live_2553_, lean_object* v_res_2554_, lean_object* v_a_2555_){
_start:
{
lean_object* v_res_2556_; 
v_res_2556_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(v_inst_2551_, v_s_2552_, v_live_2553_, v_res_2554_);
return v_res_2556_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded(lean_object* v_00_u03b2_2557_, lean_object* v_inst_2558_, lean_object* v_s_2559_, lean_object* v_live_2560_, lean_object* v_res_2561_){
_start:
{
lean_object* v___x_2563_; 
v___x_2563_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(v_inst_2558_, v_s_2559_, v_live_2560_, v_res_2561_);
return v___x_2563_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___boxed(lean_object* v_00_u03b2_2564_, lean_object* v_inst_2565_, lean_object* v_s_2566_, lean_object* v_live_2567_, lean_object* v_res_2568_, lean_object* v_a_2569_){
_start:
{
lean_object* v_res_2570_; 
v_res_2570_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded(v_00_u03b2_2564_, v_inst_2565_, v_s_2566_, v_live_2567_, v_res_2568_);
return v_res_2570_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0(lean_object* v_live_2571_, lean_object* v_x_2572_){
_start:
{
if (lean_obj_tag(v_x_2572_) == 0)
{
lean_object* v_a_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2582_; 
lean_dec_ref(v_live_2571_);
v_a_2574_ = lean_ctor_get(v_x_2572_, 0);
v_isSharedCheck_2582_ = !lean_is_exclusive(v_x_2572_);
if (v_isSharedCheck_2582_ == 0)
{
v___x_2576_ = v_x_2572_;
v_isShared_2577_ = v_isSharedCheck_2582_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_a_2574_);
lean_dec(v_x_2572_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2582_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2579_; 
if (v_isShared_2577_ == 0)
{
v___x_2579_ = v___x_2576_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2581_; 
v_reuseFailAlloc_2581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2581_, 0, v_a_2574_);
v___x_2579_ = v_reuseFailAlloc_2581_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
lean_object* v___x_2580_; 
v___x_2580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2580_, 0, v___x_2579_);
return v___x_2580_;
}
}
}
else
{
lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2592_; 
v_isSharedCheck_2592_ = !lean_is_exclusive(v_x_2572_);
if (v_isSharedCheck_2592_ == 0)
{
lean_object* v_unused_2593_; 
v_unused_2593_ = lean_ctor_get(v_x_2572_, 0);
lean_dec(v_unused_2593_);
v___x_2584_ = v_x_2572_;
v_isShared_2585_ = v_isSharedCheck_2592_;
goto v_resetjp_2583_;
}
else
{
lean_dec(v_x_2572_);
v___x_2584_ = lean_box(0);
v_isShared_2585_ = v_isSharedCheck_2592_;
goto v_resetjp_2583_;
}
v_resetjp_2583_:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2589_; 
v___x_2586_ = lean_box(0);
v___x_2587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2586_);
lean_ctor_set(v___x_2587_, 1, v_live_2571_);
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 0, v___x_2587_);
v___x_2589_ = v___x_2584_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v___x_2587_);
v___x_2589_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
lean_object* v___x_2590_; 
v___x_2590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2590_, 0, v___x_2589_);
return v___x_2590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0___boxed(lean_object* v_live_2594_, lean_object* v_x_2595_, lean_object* v___y_2596_){
_start:
{
lean_object* v_res_2597_; 
v_res_2597_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0(v_live_2594_, v_x_2595_);
return v_res_2597_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1(uint8_t v___y_2598_, lean_object* v_live_2599_, lean_object* v_x_2600_){
_start:
{
if (lean_obj_tag(v_x_2600_) == 0)
{
lean_object* v_a_2602_; lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2610_; 
lean_dec_ref(v_live_2599_);
v_a_2602_ = lean_ctor_get(v_x_2600_, 0);
v_isSharedCheck_2610_ = !lean_is_exclusive(v_x_2600_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2604_ = v_x_2600_;
v_isShared_2605_ = v_isSharedCheck_2610_;
goto v_resetjp_2603_;
}
else
{
lean_inc(v_a_2602_);
lean_dec(v_x_2600_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2610_;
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
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v_a_2602_);
v___x_2607_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2606_;
}
v_reusejp_2606_:
{
lean_object* v___x_2608_; 
v___x_2608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2608_, 0, v___x_2607_);
return v___x_2608_;
}
}
}
else
{
lean_object* v_a_2611_; lean_object* v___x_2613_; uint8_t v_isShared_2614_; uint8_t v_isSharedCheck_2622_; 
v_a_2611_ = lean_ctor_get(v_x_2600_, 0);
v_isSharedCheck_2622_ = !lean_is_exclusive(v_x_2600_);
if (v_isSharedCheck_2622_ == 0)
{
v___x_2613_ = v_x_2600_;
v_isShared_2614_ = v_isSharedCheck_2622_;
goto v_resetjp_2612_;
}
else
{
lean_inc(v_a_2611_);
lean_dec(v_x_2600_);
v___x_2613_ = lean_box(0);
v_isShared_2614_ = v_isSharedCheck_2622_;
goto v_resetjp_2612_;
}
v_resetjp_2612_:
{
lean_object* v___x_2615_; uint8_t v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2619_; 
v___x_2615_ = lean_alloc_ctor(9, 0, 2);
v___x_2616_ = lean_unbox(v_a_2611_);
lean_dec(v_a_2611_);
lean_ctor_set_uint8(v___x_2615_, 0, v___x_2616_);
lean_ctor_set_uint8(v___x_2615_, 1, v___y_2598_);
v___x_2617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2615_);
lean_ctor_set(v___x_2617_, 1, v_live_2599_);
if (v_isShared_2614_ == 0)
{
lean_ctor_set(v___x_2613_, 0, v___x_2617_);
v___x_2619_ = v___x_2613_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2621_; 
v_reuseFailAlloc_2621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2621_, 0, v___x_2617_);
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
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1___boxed(lean_object* v___y_2623_, lean_object* v_live_2624_, lean_object* v_x_2625_, lean_object* v___y_2626_){
_start:
{
uint8_t v___y_1310__boxed_2627_; lean_object* v_res_2628_; 
v___y_1310__boxed_2627_ = lean_unbox(v___y_2623_);
v_res_2628_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1(v___y_1310__boxed_2627_, v_live_2624_, v_x_2625_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2(lean_object* v_live_2629_, lean_object* v_wd_2630_, lean_object* v_x_2631_){
_start:
{
uint8_t v___y_2634_; 
if (lean_obj_tag(v_x_2631_) == 0)
{
lean_object* v_a_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2654_; 
lean_dec_ref(v_wd_2630_);
lean_dec_ref(v_live_2629_);
v_a_2646_ = lean_ctor_get(v_x_2631_, 0);
v_isSharedCheck_2654_ = !lean_is_exclusive(v_x_2631_);
if (v_isSharedCheck_2654_ == 0)
{
v___x_2648_ = v_x_2631_;
v_isShared_2649_ = v_isSharedCheck_2654_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_a_2646_);
lean_dec(v_x_2631_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2654_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v___x_2651_; 
if (v_isShared_2649_ == 0)
{
v___x_2651_ = v___x_2648_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2653_; 
v_reuseFailAlloc_2653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2653_, 0, v_a_2646_);
v___x_2651_ = v_reuseFailAlloc_2653_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
lean_object* v___x_2652_; 
v___x_2652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2652_, 0, v___x_2651_);
return v___x_2652_;
}
}
}
else
{
lean_object* v_a_2655_; 
v_a_2655_ = lean_ctor_get(v_x_2631_, 0);
lean_inc(v_a_2655_);
lean_dec_ref_known(v_x_2631_, 1);
if (lean_obj_tag(v_a_2655_) == 1)
{
lean_object* v_val_2656_; 
v_val_2656_ = lean_ctor_get(v_a_2655_, 0);
lean_inc(v_val_2656_);
lean_dec_ref_known(v_a_2655_, 1);
if (lean_obj_tag(v_val_2656_) == 0)
{
uint8_t v___x_2657_; 
v___x_2657_ = 1;
v___y_2634_ = v___x_2657_;
goto v___jp_2633_;
}
else
{
lean_dec(v_val_2656_);
goto v___jp_2644_;
}
}
else
{
lean_dec(v_a_2655_);
goto v___jp_2644_;
}
}
v___jp_2633_:
{
lean_object* v___x_2635_; lean_object* v___f_2636_; lean_object* v___x_2637_; uint8_t v___x_2638_; uint8_t v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; 
v___x_2635_ = lean_box(v___y_2634_);
v___f_2636_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2636_, 0, v___x_2635_);
lean_closure_set(v___f_2636_, 1, v_live_2629_);
v___x_2637_ = lean_unsigned_to_nat(0u);
v___x_2638_ = 0;
v___x_2639_ = l_Std_Async_Watchdog_hasFired(v_wd_2630_);
v___x_2640_ = lean_box(v___x_2639_);
v___x_2641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2641_, 0, v___x_2640_);
v___x_2642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2641_);
v___x_2643_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2637_, v___x_2638_, v___x_2642_, v___f_2636_);
return v___x_2643_;
}
v___jp_2644_:
{
uint8_t v___x_2645_; 
v___x_2645_ = 0;
v___y_2634_ = v___x_2645_;
goto v___jp_2633_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2___boxed(lean_object* v_live_2658_, lean_object* v_wd_2659_, lean_object* v_x_2660_, lean_object* v___y_2661_){
_start:
{
lean_object* v_res_2662_; 
v_res_2662_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2(v_live_2658_, v_wd_2659_, v_x_2660_);
return v_res_2662_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(lean_object* v_inst_2663_, lean_object* v_env_2664_, lean_object* v_s_2665_, lean_object* v_live_2666_, lean_object* v_x_2667_){
_start:
{
switch(lean_obj_tag(v_x_2667_))
{
case 0:
{
lean_object* v_input_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2678_; 
lean_dec_ref(v_s_2665_);
lean_dec_ref(v_env_2664_);
lean_dec_ref(v_inst_2663_);
v_input_2669_ = lean_ctor_get(v_x_2667_, 0);
v_isSharedCheck_2678_ = !lean_is_exclusive(v_x_2667_);
if (v_isSharedCheck_2678_ == 0)
{
v___x_2671_ = v_x_2667_;
v_isShared_2672_ = v_isSharedCheck_2678_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_input_2669_);
lean_dec(v_x_2667_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2678_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v___x_2673_; lean_object* v___x_2675_; 
v___x_2673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2673_, 0, v_input_2669_);
lean_ctor_set(v___x_2673_, 1, v_live_2666_);
if (v_isShared_2672_ == 0)
{
lean_ctor_set_tag(v___x_2671_, 1);
lean_ctor_set(v___x_2671_, 0, v___x_2673_);
v___x_2675_ = v___x_2671_;
goto v_reusejp_2674_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v___x_2673_);
v___x_2675_ = v_reuseFailAlloc_2677_;
goto v_reusejp_2674_;
}
v_reusejp_2674_:
{
lean_object* v___x_2676_; 
v___x_2676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2675_);
return v___x_2676_;
}
}
}
case 1:
{
lean_object* v_result_2679_; lean_object* v___x_2681_; uint8_t v_isShared_2682_; uint8_t v_isSharedCheck_2711_; 
lean_dec_ref(v_env_2664_);
v_result_2679_ = lean_ctor_get(v_x_2667_, 0);
v_isSharedCheck_2711_ = !lean_is_exclusive(v_x_2667_);
if (v_isSharedCheck_2711_ == 0)
{
v___x_2681_ = v_x_2667_;
v_isShared_2682_ = v_isSharedCheck_2711_;
goto v_resetjp_2680_;
}
else
{
lean_inc(v_result_2679_);
lean_dec(v_x_2667_);
v___x_2681_ = lean_box(0);
v_isShared_2682_ = v_isSharedCheck_2711_;
goto v_resetjp_2680_;
}
v_resetjp_2680_:
{
if (lean_obj_tag(v_result_2679_) == 0)
{
lean_object* v_a_2683_; lean_object* v___x_2685_; uint8_t v_isShared_2686_; uint8_t v_isSharedCheck_2708_; 
lean_dec_ref(v_s_2665_);
lean_dec_ref(v_inst_2663_);
v_a_2683_ = lean_ctor_get(v_result_2679_, 0);
v_isSharedCheck_2708_ = !lean_is_exclusive(v_result_2679_);
if (v_isSharedCheck_2708_ == 0)
{
v___x_2685_ = v_result_2679_;
v_isShared_2686_ = v_isSharedCheck_2708_;
goto v_resetjp_2684_;
}
else
{
lean_inc(v_a_2683_);
lean_dec(v_result_2679_);
v___x_2685_ = lean_box(0);
v_isShared_2686_ = v_isSharedCheck_2708_;
goto v_resetjp_2684_;
}
v_resetjp_2684_:
{
lean_object* v_requestStream_2687_; lean_object* v_response_2688_; lean_object* v_responseBody_2689_; lean_object* v_continueAnswer_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2706_; 
v_requestStream_2687_ = lean_ctor_get(v_live_2666_, 0);
v_response_2688_ = lean_ctor_get(v_live_2666_, 1);
v_responseBody_2689_ = lean_ctor_get(v_live_2666_, 2);
v_continueAnswer_2690_ = lean_ctor_get(v_live_2666_, 4);
v_isSharedCheck_2706_ = !lean_is_exclusive(v_live_2666_);
if (v_isSharedCheck_2706_ == 0)
{
lean_object* v_unused_2707_; 
v_unused_2707_ = lean_ctor_get(v_live_2666_, 3);
lean_dec(v_unused_2707_);
v___x_2692_ = v_live_2666_;
v_isShared_2693_ = v_isSharedCheck_2706_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_continueAnswer_2690_);
lean_inc(v_responseBody_2689_);
lean_inc(v_response_2688_);
lean_inc(v_requestStream_2687_);
lean_dec(v_live_2666_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2706_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v___x_2695_; 
if (v_isShared_2682_ == 0)
{
lean_ctor_set_tag(v___x_2681_, 4);
lean_ctor_set(v___x_2681_, 0, v_a_2683_);
v___x_2695_ = v___x_2681_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2705_; 
v_reuseFailAlloc_2705_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2705_, 0, v_a_2683_);
v___x_2695_ = v_reuseFailAlloc_2705_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
lean_object* v___x_2696_; lean_object* v___x_2698_; 
v___x_2696_ = lean_box(0);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 3, v___x_2696_);
v___x_2698_ = v___x_2692_;
goto v_reusejp_2697_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_requestStream_2687_);
lean_ctor_set(v_reuseFailAlloc_2704_, 1, v_response_2688_);
lean_ctor_set(v_reuseFailAlloc_2704_, 2, v_responseBody_2689_);
lean_ctor_set(v_reuseFailAlloc_2704_, 3, v___x_2696_);
lean_ctor_set(v_reuseFailAlloc_2704_, 4, v_continueAnswer_2690_);
v___x_2698_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2697_;
}
v_reusejp_2697_:
{
lean_object* v___x_2699_; lean_object* v___x_2701_; 
v___x_2699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2695_);
lean_ctor_set(v___x_2699_, 1, v___x_2698_);
if (v_isShared_2686_ == 0)
{
lean_ctor_set_tag(v___x_2685_, 1);
lean_ctor_set(v___x_2685_, 0, v___x_2699_);
v___x_2701_ = v___x_2685_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2703_; 
v_reuseFailAlloc_2703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2703_, 0, v___x_2699_);
v___x_2701_ = v_reuseFailAlloc_2703_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
lean_object* v___x_2702_; 
v___x_2702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2702_, 0, v___x_2701_);
return v___x_2702_;
}
}
}
}
}
}
else
{
lean_object* v_a_2709_; lean_object* v___x_2710_; 
lean_del_object(v___x_2681_);
v_a_2709_ = lean_ctor_get(v_result_2679_, 0);
lean_inc(v_a_2709_);
lean_dec_ref_known(v_result_2679_, 1);
v___x_2710_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_responded___redArg(v_inst_2663_, v_s_2665_, v_live_2666_, v_a_2709_);
return v___x_2710_;
}
}
}
case 2:
{
lean_object* v_outbox_2712_; lean_object* v___f_2713_; lean_object* v___x_2714_; uint8_t v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; 
lean_dec_ref(v_s_2665_);
lean_dec_ref(v_inst_2663_);
v_outbox_2712_ = lean_ctor_get(v_env_2664_, 4);
lean_inc_ref(v_outbox_2712_);
lean_dec_ref(v_env_2664_);
v___f_2713_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2713_, 0, v_live_2666_);
v___x_2714_ = lean_unsigned_to_nat(0u);
v___x_2715_ = 0;
v___x_2716_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_2712_);
v___x_2717_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2714_, v___x_2715_, v___x_2716_, v___f_2713_);
return v___x_2717_;
}
default: 
{
lean_object* v_connectionContext_2718_; lean_object* v_wd_2719_; lean_object* v_token_2720_; lean_object* v___f_2721_; lean_object* v___x_2722_; uint8_t v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; 
lean_dec_ref(v_s_2665_);
lean_dec_ref(v_inst_2663_);
v_connectionContext_2718_ = lean_ctor_get(v_env_2664_, 6);
lean_inc_ref(v_connectionContext_2718_);
v_wd_2719_ = lean_ctor_get(v_env_2664_, 7);
lean_inc_ref(v_wd_2719_);
lean_dec_ref(v_env_2664_);
v_token_2720_ = lean_ctor_get(v_connectionContext_2718_, 1);
lean_inc_ref(v_token_2720_);
lean_dec_ref(v_connectionContext_2718_);
v___f_2721_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2721_, 0, v_live_2666_);
lean_closure_set(v___f_2721_, 1, v_wd_2719_);
v___x_2722_ = lean_unsigned_to_nat(0u);
v___x_2723_ = 0;
v___x_2724_ = l_Std_CancellationToken_getCancellationReason(v_token_2720_);
v___x_2725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2725_, 0, v___x_2724_);
v___x_2726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2726_, 0, v___x_2725_);
v___x_2727_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2722_, v___x_2723_, v___x_2726_, v___f_2721_);
return v___x_2727_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg___boxed(lean_object* v_inst_2728_, lean_object* v_env_2729_, lean_object* v_s_2730_, lean_object* v_live_2731_, lean_object* v_x_2732_, lean_object* v_a_2733_){
_start:
{
lean_object* v_res_2734_; 
v_res_2734_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(v_inst_2728_, v_env_2729_, v_s_2730_, v_live_2731_, v_x_2732_);
return v_res_2734_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput(lean_object* v_00_u03b1_2735_, lean_object* v_00_u03c3_2736_, lean_object* v_inst_2737_, lean_object* v_inst_2738_, lean_object* v_env_2739_, lean_object* v_s_2740_, lean_object* v_live_2741_, lean_object* v_x_2742_){
_start:
{
lean_object* v___x_2744_; 
v___x_2744_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(v_inst_2738_, v_env_2739_, v_s_2740_, v_live_2741_, v_x_2742_);
return v___x_2744_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___boxed(lean_object* v_00_u03b1_2745_, lean_object* v_00_u03c3_2746_, lean_object* v_inst_2747_, lean_object* v_inst_2748_, lean_object* v_env_2749_, lean_object* v_s_2750_, lean_object* v_live_2751_, lean_object* v_x_2752_, lean_object* v_a_2753_){
_start:
{
lean_object* v_res_2754_; 
v_res_2754_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput(v_00_u03b1_2745_, v_00_u03c3_2746_, v_inst_2747_, v_inst_2748_, v_env_2749_, v_s_2750_, v_live_2751_, v_x_2752_);
lean_dec_ref(v_inst_2747_);
return v_res_2754_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0(uint8_t v___y_2755_){
_start:
{
lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; 
v___x_2757_ = lean_box(v___y_2755_);
v___x_2758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2758_, 0, v___x_2757_);
v___x_2759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2759_, 0, v___x_2758_);
return v___x_2759_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0___boxed(lean_object* v___y_2760_, lean_object* v___y_2761_){
_start:
{
uint8_t v___y_673__boxed_2762_; lean_object* v_res_2763_; 
v___y_673__boxed_2762_ = lean_unbox(v___y_2760_);
v_res_2763_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__0(v___y_673__boxed_2762_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1(lean_object* v_x_2764_){
_start:
{
lean_object* v___x_2766_; 
v___x_2766_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__11___closed__1));
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1___boxed(lean_object* v_x_2767_, lean_object* v___y_2768_){
_start:
{
lean_object* v_res_2769_; 
v_res_2769_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__1(v_x_2767_);
return v_res_2769_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2(lean_object* v_requestStream_2770_, lean_object* v_response_2771_, lean_object* v_responseBody_2772_, lean_object* v_handlerTask_2773_, lean_object* v_x_2774_){
_start:
{
if (lean_obj_tag(v_x_2774_) == 0)
{
lean_object* v_a_2776_; lean_object* v___x_2778_; uint8_t v_isShared_2779_; uint8_t v_isSharedCheck_2784_; 
lean_dec(v_handlerTask_2773_);
lean_dec(v_responseBody_2772_);
lean_dec_ref(v_response_2771_);
lean_dec_ref(v_requestStream_2770_);
v_a_2776_ = lean_ctor_get(v_x_2774_, 0);
v_isSharedCheck_2784_ = !lean_is_exclusive(v_x_2774_);
if (v_isSharedCheck_2784_ == 0)
{
v___x_2778_ = v_x_2774_;
v_isShared_2779_ = v_isSharedCheck_2784_;
goto v_resetjp_2777_;
}
else
{
lean_inc(v_a_2776_);
lean_dec(v_x_2774_);
v___x_2778_ = lean_box(0);
v_isShared_2779_ = v_isSharedCheck_2784_;
goto v_resetjp_2777_;
}
v_resetjp_2777_:
{
lean_object* v___x_2781_; 
if (v_isShared_2779_ == 0)
{
v___x_2781_ = v___x_2778_;
goto v_reusejp_2780_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v_a_2776_);
v___x_2781_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2780_;
}
v_reusejp_2780_:
{
lean_object* v___x_2782_; 
v___x_2782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2782_, 0, v___x_2781_);
return v___x_2782_;
}
}
}
else
{
lean_object* v_a_2785_; lean_object* v___x_2787_; uint8_t v_isShared_2788_; uint8_t v_isSharedCheck_2798_; 
v_a_2785_ = lean_ctor_get(v_x_2774_, 0);
v_isSharedCheck_2798_ = !lean_is_exclusive(v_x_2774_);
if (v_isSharedCheck_2798_ == 0)
{
v___x_2787_ = v_x_2774_;
v_isShared_2788_ = v_isSharedCheck_2798_;
goto v_resetjp_2786_;
}
else
{
lean_inc(v_a_2785_);
lean_dec(v_x_2774_);
v___x_2787_ = lean_box(0);
v_isShared_2788_ = v_isSharedCheck_2798_;
goto v_resetjp_2786_;
}
v_resetjp_2786_:
{
lean_object* v___x_2789_; uint8_t v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2795_; 
v___x_2789_ = lean_alloc_ctor(8, 0, 1);
v___x_2790_ = lean_unbox(v_a_2785_);
lean_dec(v_a_2785_);
lean_ctor_set_uint8(v___x_2789_, 0, v___x_2790_);
v___x_2791_ = lean_box(0);
v___x_2792_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2792_, 0, v_requestStream_2770_);
lean_ctor_set(v___x_2792_, 1, v_response_2771_);
lean_ctor_set(v___x_2792_, 2, v_responseBody_2772_);
lean_ctor_set(v___x_2792_, 3, v_handlerTask_2773_);
lean_ctor_set(v___x_2792_, 4, v___x_2791_);
v___x_2793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2793_, 0, v___x_2789_);
lean_ctor_set(v___x_2793_, 1, v___x_2792_);
if (v_isShared_2788_ == 0)
{
lean_ctor_set(v___x_2787_, 0, v___x_2793_);
v___x_2795_ = v___x_2787_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2797_; 
v_reuseFailAlloc_2797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2797_, 0, v___x_2793_);
v___x_2795_ = v_reuseFailAlloc_2797_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
lean_object* v___x_2796_; 
v___x_2796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2795_);
return v___x_2796_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2___boxed(lean_object* v_requestStream_2799_, lean_object* v_response_2800_, lean_object* v_responseBody_2801_, lean_object* v_handlerTask_2802_, lean_object* v_x_2803_, lean_object* v___y_2804_){
_start:
{
lean_object* v_res_2805_; 
v_res_2805_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2(v_requestStream_2799_, v_response_2800_, v_responseBody_2801_, v_handlerTask_2802_, v_x_2803_);
return v_res_2805_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3(lean_object* v_connectionContext_2806_, uint8_t v___x_2807_, lean_object* v_val_2808_, lean_object* v___f_2809_, lean_object* v___f_2810_, lean_object* v___f_2811_, lean_object* v_x_2812_){
_start:
{
if (lean_obj_tag(v_x_2812_) == 0)
{
lean_object* v_a_2814_; lean_object* v___x_2816_; uint8_t v_isShared_2817_; uint8_t v_isSharedCheck_2822_; 
lean_dec_ref(v___f_2811_);
lean_dec_ref(v___f_2810_);
lean_dec_ref(v___f_2809_);
lean_dec_ref(v_val_2808_);
lean_dec_ref(v_connectionContext_2806_);
v_a_2814_ = lean_ctor_get(v_x_2812_, 0);
v_isSharedCheck_2822_ = !lean_is_exclusive(v_x_2812_);
if (v_isSharedCheck_2822_ == 0)
{
v___x_2816_ = v_x_2812_;
v_isShared_2817_ = v_isSharedCheck_2822_;
goto v_resetjp_2815_;
}
else
{
lean_inc(v_a_2814_);
lean_dec(v_x_2812_);
v___x_2816_ = lean_box(0);
v_isShared_2817_ = v_isSharedCheck_2822_;
goto v_resetjp_2815_;
}
v_resetjp_2815_:
{
lean_object* v___x_2819_; 
if (v_isShared_2817_ == 0)
{
v___x_2819_ = v___x_2816_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v_a_2814_);
v___x_2819_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
lean_object* v___x_2820_; 
v___x_2820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2820_, 0, v___x_2819_);
return v___x_2820_;
}
}
}
else
{
lean_object* v_a_2823_; lean_object* v_token_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; uint8_t v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; 
v_a_2823_ = lean_ctor_get(v_x_2812_, 0);
lean_inc(v_a_2823_);
lean_dec_ref_known(v_x_2812_, 1);
v_token_2824_ = lean_ctor_get(v_connectionContext_2806_, 1);
lean_inc_ref(v_token_2824_);
lean_dec_ref(v_connectionContext_2806_);
v___x_2825_ = lean_box(v___x_2807_);
v___x_2826_ = l_Std_Channel_recvSelector___redArg(v___x_2825_, v_val_2808_);
v___x_2827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2827_, 0, v___x_2826_);
lean_ctor_set(v___x_2827_, 1, v___f_2809_);
v___x_2828_ = l_Std_CancellationToken_selector(v_token_2824_);
lean_inc_ref(v___f_2810_);
v___x_2829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2829_, 0, v___x_2828_);
lean_ctor_set(v___x_2829_, 1, v___f_2810_);
v___x_2830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2830_, 0, v_a_2823_);
lean_ctor_set(v___x_2830_, 1, v___f_2810_);
v___x_2831_ = lean_unsigned_to_nat(3u);
v___x_2832_ = lean_mk_empty_array_with_capacity(v___x_2831_);
v___x_2833_ = lean_array_push(v___x_2832_, v___x_2827_);
v___x_2834_ = lean_array_push(v___x_2833_, v___x_2829_);
v___x_2835_ = lean_array_push(v___x_2834_, v___x_2830_);
v___x_2836_ = lean_unsigned_to_nat(0u);
v___x_2837_ = 0;
v___x_2838_ = l_Std_Async_Selectable_one___redArg(v___x_2835_);
v___x_2839_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2836_, v___x_2837_, v___x_2838_, v___f_2811_);
return v___x_2839_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3___boxed(lean_object* v_connectionContext_2840_, lean_object* v___x_2841_, lean_object* v_val_2842_, lean_object* v___f_2843_, lean_object* v___f_2844_, lean_object* v___f_2845_, lean_object* v_x_2846_, lean_object* v___y_2847_){
_start:
{
uint8_t v___x_751__boxed_2848_; lean_object* v_res_2849_; 
v___x_751__boxed_2848_ = lean_unbox(v___x_2841_);
v_res_2849_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3(v_connectionContext_2840_, v___x_751__boxed_2848_, v_val_2842_, v___f_2843_, v___f_2844_, v___f_2845_, v_x_2846_);
return v_res_2849_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(lean_object* v_env_2854_, lean_object* v_live_2855_){
_start:
{
lean_object* v_continueAnswer_2857_; 
v_continueAnswer_2857_ = lean_ctor_get(v_live_2855_, 4);
if (lean_obj_tag(v_continueAnswer_2857_) == 1)
{
lean_object* v_config_2858_; lean_object* v_requestStream_2859_; lean_object* v_response_2860_; lean_object* v_responseBody_2861_; lean_object* v_handlerTask_2862_; lean_object* v_val_2863_; lean_object* v_connectionContext_2864_; lean_object* v_lingeringTimeout_2865_; lean_object* v___f_2866_; lean_object* v___f_2867_; lean_object* v___f_2868_; uint8_t v___x_2869_; lean_object* v___x_2870_; lean_object* v___f_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; 
lean_inc_ref(v_continueAnswer_2857_);
v_config_2858_ = lean_ctor_get(v_env_2854_, 1);
lean_inc_ref(v_config_2858_);
v_requestStream_2859_ = lean_ctor_get(v_live_2855_, 0);
lean_inc_ref(v_requestStream_2859_);
v_response_2860_ = lean_ctor_get(v_live_2855_, 1);
lean_inc_ref(v_response_2860_);
v_responseBody_2861_ = lean_ctor_get(v_live_2855_, 2);
lean_inc(v_responseBody_2861_);
v_handlerTask_2862_ = lean_ctor_get(v_live_2855_, 3);
lean_inc(v_handlerTask_2862_);
lean_dec_ref(v_live_2855_);
v_val_2863_ = lean_ctor_get(v_continueAnswer_2857_, 0);
lean_inc(v_val_2863_);
lean_dec_ref_known(v_continueAnswer_2857_, 1);
v_connectionContext_2864_ = lean_ctor_get(v_env_2854_, 6);
lean_inc_ref(v_connectionContext_2864_);
lean_dec_ref(v_env_2854_);
v_lingeringTimeout_2865_ = lean_ctor_get(v_config_2858_, 4);
lean_inc(v_lingeringTimeout_2865_);
lean_dec_ref(v_config_2858_);
v___f_2866_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__0));
v___f_2867_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__1));
v___f_2868_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__2___boxed), 6, 4);
lean_closure_set(v___f_2868_, 0, v_requestStream_2859_);
lean_closure_set(v___f_2868_, 1, v_response_2860_);
lean_closure_set(v___f_2868_, 2, v_responseBody_2861_);
lean_closure_set(v___f_2868_, 3, v_handlerTask_2862_);
v___x_2869_ = 0;
v___x_2870_ = lean_box(v___x_2869_);
v___f_2871_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___lam__3___boxed), 8, 6);
lean_closure_set(v___f_2871_, 0, v_connectionContext_2864_);
lean_closure_set(v___f_2871_, 1, v___x_2870_);
lean_closure_set(v___f_2871_, 2, v_val_2863_);
lean_closure_set(v___f_2871_, 3, v___f_2866_);
lean_closure_set(v___f_2871_, 4, v___f_2867_);
lean_closure_set(v___f_2871_, 5, v___f_2868_);
v___x_2872_ = lean_unsigned_to_nat(0u);
v___x_2873_ = l_Std_Async_Selector_sleep(v_lingeringTimeout_2865_);
lean_dec(v_lingeringTimeout_2865_);
v___x_2874_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2872_, v___x_2869_, v___x_2873_, v___f_2871_);
return v___x_2874_;
}
else
{
lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; 
lean_dec_ref(v_env_2854_);
v___x_2875_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___closed__2));
v___x_2876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2876_, 0, v___x_2875_);
lean_ctor_set(v___x_2876_, 1, v_live_2855_);
v___x_2877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2877_, 0, v___x_2876_);
v___x_2878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2878_, 0, v___x_2877_);
return v___x_2878_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg___boxed(lean_object* v_env_2879_, lean_object* v_live_2880_, lean_object* v_a_2881_){
_start:
{
lean_object* v_res_2882_; 
v_res_2882_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(v_env_2879_, v_live_2880_);
return v_res_2882_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue(lean_object* v_00_u03c3_2883_, lean_object* v_00_u03b1_2884_, lean_object* v_00_u03b2_2885_, lean_object* v_env_2886_, lean_object* v_live_2887_){
_start:
{
lean_object* v___x_2889_; 
v___x_2889_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(v_env_2886_, v_live_2887_);
return v___x_2889_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___boxed(lean_object* v_00_u03c3_2890_, lean_object* v_00_u03b1_2891_, lean_object* v_00_u03b2_2892_, lean_object* v_env_2893_, lean_object* v_live_2894_, lean_object* v_a_2895_){
_start:
{
lean_object* v_res_2896_; 
v_res_2896_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue(v_00_u03c3_2890_, v_00_u03b1_2891_, v_00_u03b2_2892_, v_env_2893_, v_live_2894_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0(uint8_t v___x_2897_, uint8_t v___x_2898_, lean_object* v_live_2899_, lean_object* v_____r_2900_){
_start:
{
lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; 
v___x_2902_ = lean_alloc_ctor(9, 0, 2);
lean_ctor_set_uint8(v___x_2902_, 0, v___x_2897_);
lean_ctor_set_uint8(v___x_2902_, 1, v___x_2898_);
v___x_2903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2903_, 0, v___x_2902_);
lean_ctor_set(v___x_2903_, 1, v_live_2899_);
v___x_2904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2904_, 0, v___x_2903_);
v___x_2905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2905_, 0, v___x_2904_);
return v___x_2905_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0___boxed(lean_object* v___x_2906_, lean_object* v___x_2907_, lean_object* v_live_2908_, lean_object* v_____r_2909_, lean_object* v___y_2910_){
_start:
{
uint8_t v___x_2611__boxed_2911_; uint8_t v___x_2612__boxed_2912_; lean_object* v_res_2913_; 
v___x_2611__boxed_2911_ = lean_unbox(v___x_2906_);
v___x_2612__boxed_2912_ = lean_unbox(v___x_2907_);
v_res_2913_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0(v___x_2611__boxed_2911_, v___x_2612__boxed_2912_, v_live_2908_, v_____r_2909_);
return v_res_2913_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1(lean_object* v___f_2914_, lean_object* v_x_2915_){
_start:
{
if (lean_obj_tag(v_x_2915_) == 0)
{
lean_object* v_a_2917_; lean_object* v___x_2919_; uint8_t v_isShared_2920_; uint8_t v_isSharedCheck_2925_; 
lean_dec_ref(v___f_2914_);
v_a_2917_ = lean_ctor_get(v_x_2915_, 0);
v_isSharedCheck_2925_ = !lean_is_exclusive(v_x_2915_);
if (v_isSharedCheck_2925_ == 0)
{
v___x_2919_ = v_x_2915_;
v_isShared_2920_ = v_isSharedCheck_2925_;
goto v_resetjp_2918_;
}
else
{
lean_inc(v_a_2917_);
lean_dec(v_x_2915_);
v___x_2919_ = lean_box(0);
v_isShared_2920_ = v_isSharedCheck_2925_;
goto v_resetjp_2918_;
}
v_resetjp_2918_:
{
lean_object* v___x_2922_; 
if (v_isShared_2920_ == 0)
{
v___x_2922_ = v___x_2919_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2924_; 
v_reuseFailAlloc_2924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2924_, 0, v_a_2917_);
v___x_2922_ = v_reuseFailAlloc_2924_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
lean_object* v___x_2923_; 
v___x_2923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2923_, 0, v___x_2922_);
return v___x_2923_;
}
}
}
else
{
lean_object* v_a_2926_; lean_object* v___x_2927_; 
v_a_2926_ = lean_ctor_get(v_x_2915_, 0);
lean_inc(v_a_2926_);
lean_dec_ref_known(v_x_2915_, 1);
v___x_2927_ = lean_apply_2(v___f_2914_, v_a_2926_, lean_box(0));
return v___x_2927_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1___boxed(lean_object* v___f_2928_, lean_object* v_x_2929_, lean_object* v___y_2930_){
_start:
{
lean_object* v_res_2931_; 
v_res_2931_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1(v___f_2928_, v_x_2929_);
return v_res_2931_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2(lean_object* v_close_2932_, lean_object* v_body_2933_, uint8_t v___x_2934_, lean_object* v___f_2935_, lean_object* v___f_2936_, lean_object* v_x_2937_){
_start:
{
if (lean_obj_tag(v_x_2937_) == 0)
{
lean_object* v_a_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2947_; 
lean_dec_ref(v___f_2936_);
lean_dec_ref(v___f_2935_);
lean_dec(v_body_2933_);
lean_dec_ref(v_close_2932_);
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
lean_object* v_a_2948_; uint8_t v___x_2949_; 
v_a_2948_ = lean_ctor_get(v_x_2937_, 0);
lean_inc(v_a_2948_);
lean_dec_ref_known(v_x_2937_, 1);
v___x_2949_ = lean_unbox(v_a_2948_);
lean_dec(v_a_2948_);
if (v___x_2949_ == 0)
{
lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; 
lean_dec_ref(v___f_2936_);
v___x_2950_ = lean_unsigned_to_nat(0u);
v___x_2951_ = lean_apply_2(v_close_2932_, v_body_2933_, lean_box(0));
v___x_2952_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2950_, v___x_2934_, v___x_2951_, v___f_2935_);
return v___x_2952_;
}
else
{
lean_object* v___x_2953_; lean_object* v___x_2954_; 
lean_dec_ref(v___f_2935_);
lean_dec(v_body_2933_);
lean_dec_ref(v_close_2932_);
v___x_2953_ = lean_box(0);
v___x_2954_ = lean_apply_2(v___f_2936_, v___x_2953_, lean_box(0));
return v___x_2954_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2___boxed(lean_object* v_close_2955_, lean_object* v_body_2956_, lean_object* v___x_2957_, lean_object* v___f_2958_, lean_object* v___f_2959_, lean_object* v_x_2960_, lean_object* v___y_2961_){
_start:
{
uint8_t v___x_2662__boxed_2962_; lean_object* v_res_2963_; 
v___x_2662__boxed_2962_ = lean_unbox(v___x_2957_);
v_res_2963_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2(v_close_2955_, v_body_2956_, v___x_2662__boxed_2962_, v___f_2958_, v___f_2959_, v_x_2960_);
return v_res_2963_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3(lean_object* v_inst_2964_, lean_object* v_env_2965_, lean_object* v_s_2966_, lean_object* v_live_2967_, lean_object* v_a_2968_, lean_object* v___f_2969_, uint8_t v___x_2970_, lean_object* v___f_2971_, lean_object* v_x_2972_){
_start:
{
if (lean_obj_tag(v_x_2972_) == 0)
{
lean_object* v_a_2977_; lean_object* v___x_2979_; uint8_t v_isShared_2980_; uint8_t v_isSharedCheck_2985_; 
lean_dec_ref(v___f_2971_);
lean_dec_ref(v___f_2969_);
lean_dec(v_a_2968_);
lean_dec_ref(v_live_2967_);
lean_dec_ref(v_s_2966_);
lean_dec_ref(v_env_2965_);
lean_dec_ref(v_inst_2964_);
v_a_2977_ = lean_ctor_get(v_x_2972_, 0);
v_isSharedCheck_2985_ = !lean_is_exclusive(v_x_2972_);
if (v_isSharedCheck_2985_ == 0)
{
v___x_2979_ = v_x_2972_;
v_isShared_2980_ = v_isSharedCheck_2985_;
goto v_resetjp_2978_;
}
else
{
lean_inc(v_a_2977_);
lean_dec(v_x_2972_);
v___x_2979_ = lean_box(0);
v_isShared_2980_ = v_isSharedCheck_2985_;
goto v_resetjp_2978_;
}
v_resetjp_2978_:
{
lean_object* v___x_2982_; 
if (v_isShared_2980_ == 0)
{
v___x_2982_ = v___x_2979_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v_a_2977_);
v___x_2982_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
lean_object* v___x_2983_; 
v___x_2983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2983_, 0, v___x_2982_);
return v___x_2983_;
}
}
}
else
{
lean_object* v_a_2986_; uint8_t v___x_2987_; 
v_a_2986_ = lean_ctor_get(v_x_2972_, 0);
lean_inc(v_a_2986_);
lean_dec_ref_known(v_x_2972_, 1);
v___x_2987_ = lean_unbox(v_a_2986_);
lean_dec(v_a_2986_);
if (v___x_2987_ == 0)
{
lean_object* v___x_2988_; 
lean_dec_ref(v___f_2971_);
lean_dec_ref(v___f_2969_);
v___x_2988_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_toInput___redArg(v_inst_2964_, v_env_2965_, v_s_2966_, v_live_2967_, v_a_2968_);
return v___x_2988_;
}
else
{
lean_dec_ref(v_live_2967_);
lean_dec_ref(v_s_2966_);
lean_dec_ref(v_env_2965_);
if (lean_obj_tag(v_a_2968_) == 1)
{
lean_object* v_result_2989_; 
v_result_2989_ = lean_ctor_get(v_a_2968_, 0);
lean_inc_ref(v_result_2989_);
lean_dec_ref_known(v_a_2968_, 1);
if (lean_obj_tag(v_result_2989_) == 1)
{
lean_object* v_a_2990_; lean_object* v_close_2991_; lean_object* v_isClosed_2992_; lean_object* v_body_2993_; lean_object* v___x_2994_; lean_object* v___f_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; 
v_a_2990_ = lean_ctor_get(v_result_2989_, 0);
lean_inc(v_a_2990_);
lean_dec_ref_known(v_result_2989_, 1);
v_close_2991_ = lean_ctor_get(v_inst_2964_, 1);
lean_inc_ref(v_close_2991_);
v_isClosed_2992_ = lean_ctor_get(v_inst_2964_, 2);
lean_inc_ref(v_isClosed_2992_);
lean_dec_ref(v_inst_2964_);
v_body_2993_ = lean_ctor_get(v_a_2990_, 1);
lean_inc_n(v_body_2993_, 2);
lean_dec(v_a_2990_);
v___x_2994_ = lean_box(v___x_2970_);
v___f_2995_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_2995_, 0, v_close_2991_);
lean_closure_set(v___f_2995_, 1, v_body_2993_);
lean_closure_set(v___f_2995_, 2, v___x_2994_);
lean_closure_set(v___f_2995_, 3, v___f_2971_);
lean_closure_set(v___f_2995_, 4, v___f_2969_);
v___x_2996_ = lean_unsigned_to_nat(0u);
v___x_2997_ = lean_apply_2(v_isClosed_2992_, v_body_2993_, lean_box(0));
v___x_2998_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2996_, v___x_2970_, v___x_2997_, v___f_2995_);
return v___x_2998_;
}
else
{
lean_dec_ref(v_result_2989_);
lean_dec_ref(v___f_2971_);
lean_dec_ref(v_inst_2964_);
goto v___jp_2974_;
}
}
else
{
lean_dec_ref(v___f_2971_);
lean_dec(v_a_2968_);
lean_dec_ref(v_inst_2964_);
goto v___jp_2974_;
}
}
}
v___jp_2974_:
{
lean_object* v___x_2975_; lean_object* v___x_2976_; 
v___x_2975_ = lean_box(0);
v___x_2976_ = lean_apply_2(v___f_2969_, v___x_2975_, lean_box(0));
return v___x_2976_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3___boxed(lean_object* v_inst_2999_, lean_object* v_env_3000_, lean_object* v_s_3001_, lean_object* v_live_3002_, lean_object* v_a_3003_, lean_object* v___f_3004_, lean_object* v___x_3005_, lean_object* v___f_3006_, lean_object* v_x_3007_, lean_object* v___y_3008_){
_start:
{
uint8_t v___x_2712__boxed_3009_; lean_object* v_res_3010_; 
v___x_2712__boxed_3009_ = lean_unbox(v___x_3005_);
v_res_3010_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3(v_inst_2999_, v_env_3000_, v_s_3001_, v_live_3002_, v_a_3003_, v___f_3004_, v___x_2712__boxed_3009_, v___f_3006_, v_x_3007_);
return v_res_3010_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4(lean_object* v_env_3011_, lean_object* v_inst_3012_, lean_object* v_s_3013_, lean_object* v_live_3014_, lean_object* v___f_3015_, uint8_t v___x_3016_, lean_object* v___f_3017_, lean_object* v_x_3018_){
_start:
{
if (lean_obj_tag(v_x_3018_) == 0)
{
lean_object* v_a_3020_; lean_object* v___x_3022_; uint8_t v_isShared_3023_; uint8_t v_isSharedCheck_3028_; 
lean_dec_ref(v___f_3017_);
lean_dec_ref(v___f_3015_);
lean_dec_ref(v_live_3014_);
lean_dec_ref(v_s_3013_);
lean_dec_ref(v_inst_3012_);
lean_dec_ref(v_env_3011_);
v_a_3020_ = lean_ctor_get(v_x_3018_, 0);
v_isSharedCheck_3028_ = !lean_is_exclusive(v_x_3018_);
if (v_isSharedCheck_3028_ == 0)
{
v___x_3022_ = v_x_3018_;
v_isShared_3023_ = v_isSharedCheck_3028_;
goto v_resetjp_3021_;
}
else
{
lean_inc(v_a_3020_);
lean_dec(v_x_3018_);
v___x_3022_ = lean_box(0);
v_isShared_3023_ = v_isSharedCheck_3028_;
goto v_resetjp_3021_;
}
v_resetjp_3021_:
{
lean_object* v___x_3025_; 
if (v_isShared_3023_ == 0)
{
v___x_3025_ = v___x_3022_;
goto v_reusejp_3024_;
}
else
{
lean_object* v_reuseFailAlloc_3027_; 
v_reuseFailAlloc_3027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3027_, 0, v_a_3020_);
v___x_3025_ = v_reuseFailAlloc_3027_;
goto v_reusejp_3024_;
}
v_reusejp_3024_:
{
lean_object* v___x_3026_; 
v___x_3026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3026_, 0, v___x_3025_);
return v___x_3026_;
}
}
}
else
{
lean_object* v_a_3029_; lean_object* v___x_3031_; uint8_t v_isShared_3032_; uint8_t v_isSharedCheck_3044_; 
v_a_3029_ = lean_ctor_get(v_x_3018_, 0);
v_isSharedCheck_3044_ = !lean_is_exclusive(v_x_3018_);
if (v_isSharedCheck_3044_ == 0)
{
v___x_3031_ = v_x_3018_;
v_isShared_3032_ = v_isSharedCheck_3044_;
goto v_resetjp_3030_;
}
else
{
lean_inc(v_a_3029_);
lean_dec(v_x_3018_);
v___x_3031_ = lean_box(0);
v_isShared_3032_ = v_isSharedCheck_3044_;
goto v_resetjp_3030_;
}
v_resetjp_3030_:
{
lean_object* v_wd_3033_; lean_object* v___x_3034_; lean_object* v___f_3035_; lean_object* v___x_3036_; uint8_t v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3040_; 
v_wd_3033_ = lean_ctor_get(v_env_3011_, 7);
lean_inc_ref(v_wd_3033_);
v___x_3034_ = lean_box(v___x_3016_);
v___f_3035_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__3___boxed), 10, 8);
lean_closure_set(v___f_3035_, 0, v_inst_3012_);
lean_closure_set(v___f_3035_, 1, v_env_3011_);
lean_closure_set(v___f_3035_, 2, v_s_3013_);
lean_closure_set(v___f_3035_, 3, v_live_3014_);
lean_closure_set(v___f_3035_, 4, v_a_3029_);
lean_closure_set(v___f_3035_, 5, v___f_3015_);
lean_closure_set(v___f_3035_, 6, v___x_3034_);
lean_closure_set(v___f_3035_, 7, v___f_3017_);
v___x_3036_ = lean_unsigned_to_nat(0u);
v___x_3037_ = l_Std_Async_Watchdog_disarm(v_wd_3033_);
v___x_3038_ = lean_box(v___x_3037_);
if (v_isShared_3032_ == 0)
{
lean_ctor_set(v___x_3031_, 0, v___x_3038_);
v___x_3040_ = v___x_3031_;
goto v_reusejp_3039_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v___x_3038_);
v___x_3040_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3039_;
}
v_reusejp_3039_:
{
lean_object* v___x_3041_; lean_object* v___x_3042_; 
v___x_3041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3041_, 0, v___x_3040_);
v___x_3042_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3036_, v___x_3016_, v___x_3041_, v___f_3035_);
return v___x_3042_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4___boxed(lean_object* v_env_3045_, lean_object* v_inst_3046_, lean_object* v_s_3047_, lean_object* v_live_3048_, lean_object* v___f_3049_, lean_object* v___x_3050_, lean_object* v___f_3051_, lean_object* v_x_3052_, lean_object* v___y_3053_){
_start:
{
uint8_t v___x_2776__boxed_3054_; lean_object* v_res_3055_; 
v___x_2776__boxed_3054_ = lean_unbox(v___x_3050_);
v_res_3055_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4(v_env_3045_, v_inst_3046_, v_s_3047_, v_live_3048_, v___f_3049_, v___x_2776__boxed_3054_, v___f_3051_, v_x_3052_);
return v_res_3055_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5(lean_object* v_inst_3056_, lean_object* v_inst_3057_, lean_object* v_inst_3058_, lean_object* v_env_3059_, lean_object* v_live_3060_, lean_object* v_sources_3061_, uint8_t v___x_3062_, lean_object* v___f_3063_, uint8_t v_watchWrites_3064_){
_start:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; 
v___x_3066_ = lean_unsigned_to_nat(0u);
v___x_3067_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_poll___redArg(v_inst_3056_, v_inst_3057_, v_inst_3058_, v_env_3059_, v_live_3060_, v_sources_3061_, v_watchWrites_3064_);
v___x_3068_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3066_, v___x_3062_, v___x_3067_, v___f_3063_);
return v___x_3068_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5___boxed(lean_object* v_inst_3069_, lean_object* v_inst_3070_, lean_object* v_inst_3071_, lean_object* v_env_3072_, lean_object* v_live_3073_, lean_object* v_sources_3074_, lean_object* v___x_3075_, lean_object* v___f_3076_, lean_object* v_watchWrites_3077_, lean_object* v___y_3078_){
_start:
{
uint8_t v___x_2843__boxed_3079_; uint8_t v_watchWrites_boxed_3080_; lean_object* v_res_3081_; 
v___x_2843__boxed_3079_ = lean_unbox(v___x_3075_);
v_watchWrites_boxed_3080_ = lean_unbox(v_watchWrites_3077_);
v_res_3081_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5(v_inst_3069_, v_inst_3070_, v_inst_3071_, v_env_3072_, v_live_3073_, v_sources_3074_, v___x_2843__boxed_3079_, v___f_3076_, v_watchWrites_boxed_3080_);
lean_dec_ref(v_sources_3074_);
return v_res_3081_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6(lean_object* v___f_3082_, lean_object* v_x_3083_){
_start:
{
if (lean_obj_tag(v_x_3083_) == 0)
{
lean_object* v_a_3085_; lean_object* v___x_3087_; uint8_t v_isShared_3088_; uint8_t v_isSharedCheck_3093_; 
lean_dec_ref(v___f_3082_);
v_a_3085_ = lean_ctor_get(v_x_3083_, 0);
v_isSharedCheck_3093_ = !lean_is_exclusive(v_x_3083_);
if (v_isSharedCheck_3093_ == 0)
{
v___x_3087_ = v_x_3083_;
v_isShared_3088_ = v_isSharedCheck_3093_;
goto v_resetjp_3086_;
}
else
{
lean_inc(v_a_3085_);
lean_dec(v_x_3083_);
v___x_3087_ = lean_box(0);
v_isShared_3088_ = v_isSharedCheck_3093_;
goto v_resetjp_3086_;
}
v_resetjp_3086_:
{
lean_object* v___x_3090_; 
if (v_isShared_3088_ == 0)
{
v___x_3090_ = v___x_3087_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v_a_3085_);
v___x_3090_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
lean_object* v___x_3091_; 
v___x_3091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3091_, 0, v___x_3090_);
return v___x_3091_;
}
}
}
else
{
lean_object* v_a_3094_; lean_object* v___x_3095_; 
v_a_3094_ = lean_ctor_get(v_x_3083_, 0);
lean_inc(v_a_3094_);
lean_dec_ref_known(v_x_3083_, 1);
v___x_3095_ = lean_apply_2(v___f_3082_, v_a_3094_, lean_box(0));
return v___x_3095_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed(lean_object* v___f_3096_, lean_object* v_x_3097_, lean_object* v___y_3098_){
_start:
{
lean_object* v_res_3099_; 
v_res_3099_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6(v___f_3096_, v_x_3097_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8(lean_object* v_env_3100_, lean_object* v_s_3101_, lean_object* v_inst_3102_, lean_object* v_inst_3103_, lean_object* v_inst_3104_, lean_object* v_live_3105_, uint8_t v___x_3106_, lean_object* v___f_3107_, lean_object* v_____x_3108_){
_start:
{
lean_object* v_fst_3110_; lean_object* v_snd_3111_; lean_object* v_config_3112_; lean_object* v_outbox_3113_; lean_object* v_wd_3114_; uint8_t v___x_3115_; uint8_t v___x_3116_; lean_object* v_sources_3117_; lean_object* v_timer_3118_; lean_object* v___x_3119_; lean_object* v___f_3120_; 
v_fst_3110_ = lean_ctor_get(v_____x_3108_, 0);
v_snd_3111_ = lean_ctor_get(v_____x_3108_, 1);
v_config_3112_ = lean_ctor_get(v_env_3100_, 1);
v_outbox_3113_ = lean_ctor_get(v_env_3100_, 4);
lean_inc_ref(v_outbox_3113_);
v_wd_3114_ = lean_ctor_get(v_env_3100_, 7);
lean_inc_ref(v_wd_3114_);
v___x_3115_ = lean_unbox(v_fst_3110_);
v___x_3116_ = lean_unbox(v_snd_3111_);
lean_inc_ref(v_config_3112_);
v_sources_3117_ = l_Std_Http_Server_Driver_sources(v_config_3112_, v_s_3101_, v___x_3115_, v___x_3116_);
v_timer_3118_ = lean_ctor_get(v_sources_3117_, 1);
lean_inc(v_timer_3118_);
v___x_3119_ = lean_box(v___x_3106_);
v___f_3120_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__5___boxed), 10, 8);
lean_closure_set(v___f_3120_, 0, v_inst_3102_);
lean_closure_set(v___f_3120_, 1, v_inst_3103_);
lean_closure_set(v___f_3120_, 2, v_inst_3104_);
lean_closure_set(v___f_3120_, 3, v_env_3100_);
lean_closure_set(v___f_3120_, 4, v_live_3105_);
lean_closure_set(v___f_3120_, 5, v_sources_3117_);
lean_closure_set(v___f_3120_, 6, v___x_3119_);
lean_closure_set(v___f_3120_, 7, v___f_3107_);
if (lean_obj_tag(v_timer_3118_) == 0)
{
lean_object* v___f_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; 
lean_dec_ref(v_wd_3114_);
lean_dec_ref(v_outbox_3113_);
v___f_3121_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3121_, 0, v___f_3120_);
v___x_3122_ = lean_unsigned_to_nat(0u);
v___x_3123_ = lean_box(v___x_3106_);
v___x_3124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3124_, 0, v___x_3123_);
v___x_3125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3125_, 0, v___x_3124_);
v___x_3126_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3122_, v___x_3106_, v___x_3125_, v___f_3121_);
return v___x_3126_;
}
else
{
lean_object* v_val_3127_; lean_object* v___x_3129_; uint8_t v_isShared_3130_; uint8_t v_isSharedCheck_3140_; 
v_val_3127_ = lean_ctor_get(v_timer_3118_, 0);
v_isSharedCheck_3140_ = !lean_is_exclusive(v_timer_3118_);
if (v_isSharedCheck_3140_ == 0)
{
v___x_3129_ = v_timer_3118_;
v_isShared_3130_ = v_isSharedCheck_3140_;
goto v_resetjp_3128_;
}
else
{
lean_inc(v_val_3127_);
lean_dec(v_timer_3118_);
v___x_3129_ = lean_box(0);
v_isShared_3130_ = v_isSharedCheck_3140_;
goto v_resetjp_3128_;
}
v_resetjp_3128_:
{
lean_object* v___f_3131_; lean_object* v___x_3132_; uint8_t v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3136_; 
v___f_3131_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3131_, 0, v___f_3120_);
v___x_3132_ = lean_unsigned_to_nat(0u);
v___x_3133_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_arm___redArg(v_wd_3114_, v_outbox_3113_, v_val_3127_);
lean_dec_ref(v_outbox_3113_);
v___x_3134_ = lean_box(v___x_3133_);
if (v_isShared_3130_ == 0)
{
lean_ctor_set(v___x_3129_, 0, v___x_3134_);
v___x_3136_ = v___x_3129_;
goto v_reusejp_3135_;
}
else
{
lean_object* v_reuseFailAlloc_3139_; 
v_reuseFailAlloc_3139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3139_, 0, v___x_3134_);
v___x_3136_ = v_reuseFailAlloc_3139_;
goto v_reusejp_3135_;
}
v_reusejp_3135_:
{
lean_object* v___x_3137_; lean_object* v___x_3138_; 
v___x_3137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3136_);
v___x_3138_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3132_, v___x_3106_, v___x_3137_, v___f_3131_);
return v___x_3138_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8___boxed(lean_object* v_env_3141_, lean_object* v_s_3142_, lean_object* v_inst_3143_, lean_object* v_inst_3144_, lean_object* v_inst_3145_, lean_object* v_live_3146_, lean_object* v___x_3147_, lean_object* v___f_3148_, lean_object* v_____x_3149_, lean_object* v___y_3150_){
_start:
{
uint8_t v___x_2898__boxed_3151_; lean_object* v_res_3152_; 
v___x_2898__boxed_3151_ = lean_unbox(v___x_3147_);
v_res_3152_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8(v_env_3141_, v_s_3142_, v_inst_3143_, v_inst_3144_, v_inst_3145_, v_live_3146_, v___x_2898__boxed_3151_, v___f_3148_, v_____x_3149_);
lean_dec_ref(v_____x_3149_);
return v_res_3152_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7(lean_object* v___f_3153_, lean_object* v_x_3154_){
_start:
{
if (lean_obj_tag(v_x_3154_) == 0)
{
lean_object* v_a_3156_; lean_object* v___x_3158_; uint8_t v_isShared_3159_; uint8_t v_isSharedCheck_3164_; 
lean_dec_ref(v___f_3153_);
v_a_3156_ = lean_ctor_get(v_x_3154_, 0);
v_isSharedCheck_3164_ = !lean_is_exclusive(v_x_3154_);
if (v_isSharedCheck_3164_ == 0)
{
v___x_3158_ = v_x_3154_;
v_isShared_3159_ = v_isSharedCheck_3164_;
goto v_resetjp_3157_;
}
else
{
lean_inc(v_a_3156_);
lean_dec(v_x_3154_);
v___x_3158_ = lean_box(0);
v_isShared_3159_ = v_isSharedCheck_3164_;
goto v_resetjp_3157_;
}
v_resetjp_3157_:
{
lean_object* v___x_3161_; 
if (v_isShared_3159_ == 0)
{
v___x_3161_ = v___x_3158_;
goto v_reusejp_3160_;
}
else
{
lean_object* v_reuseFailAlloc_3163_; 
v_reuseFailAlloc_3163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3163_, 0, v_a_3156_);
v___x_3161_ = v_reuseFailAlloc_3163_;
goto v_reusejp_3160_;
}
v_reusejp_3160_:
{
lean_object* v___x_3162_; 
v___x_3162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3162_, 0, v___x_3161_);
return v___x_3162_;
}
}
}
else
{
lean_object* v_a_3165_; lean_object* v___x_3166_; 
v_a_3165_ = lean_ctor_get(v_x_3154_, 0);
lean_inc(v_a_3165_);
lean_dec_ref_known(v_x_3154_, 1);
v___x_3166_ = lean_apply_2(v___f_3153_, v_a_3165_, lean_box(0));
return v___x_3166_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed(lean_object* v___f_3167_, lean_object* v_x_3168_, lean_object* v___y_3169_){
_start:
{
lean_object* v_res_3170_; 
v_res_3170_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7(v___f_3167_, v_x_3168_);
return v_res_3170_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10(uint8_t v___x_3171_, uint8_t v___x_3172_, lean_object* v_____do__lift_3173_, lean_object* v___y_3174_){
_start:
{
uint8_t v___y_3177_; lean_object* v_ended_3181_; 
v_ended_3181_ = lean_ctor_get(v_____do__lift_3173_, 4);
if (lean_obj_tag(v_ended_3181_) == 0)
{
v___y_3177_ = v___x_3171_;
goto v___jp_3176_;
}
else
{
v___y_3177_ = v___x_3172_;
goto v___jp_3176_;
}
v___jp_3176_:
{
lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; 
v___x_3178_ = lean_box(v___y_3177_);
v___x_3179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3179_, 0, v___x_3178_);
v___x_3180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3180_, 0, v___x_3179_);
return v___x_3180_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10___boxed(lean_object* v___x_3182_, lean_object* v___x_3183_, lean_object* v_____do__lift_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_){
_start:
{
uint8_t v___x_2999__boxed_3187_; uint8_t v___x_3000__boxed_3188_; lean_object* v_res_3189_; 
v___x_2999__boxed_3187_ = lean_unbox(v___x_3182_);
v___x_3000__boxed_3188_ = lean_unbox(v___x_3183_);
v_res_3189_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10(v___x_2999__boxed_3187_, v___x_3000__boxed_3188_, v_____do__lift_3184_, v___y_3185_);
lean_dec(v___y_3185_);
lean_dec_ref(v_____do__lift_3184_);
return v_res_3189_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9(uint8_t v___y_3190_, uint8_t v___x_3191_, lean_object* v___f_3192_, uint8_t v_____do__lift_3193_){
_start:
{
lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; 
v___x_3195_ = lean_box(v___y_3190_);
v___x_3196_ = lean_box(v_____do__lift_3193_);
v___x_3197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3197_, 0, v___x_3195_);
lean_ctor_set(v___x_3197_, 1, v___x_3196_);
v___x_3198_ = lean_unsigned_to_nat(0u);
v___x_3199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3199_, 0, v___x_3197_);
v___x_3200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3200_, 0, v___x_3199_);
v___x_3201_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3198_, v___x_3191_, v___x_3200_, v___f_3192_);
return v___x_3201_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9___boxed(lean_object* v___y_3202_, lean_object* v___x_3203_, lean_object* v___f_3204_, lean_object* v_____do__lift_3205_, lean_object* v___y_3206_){
_start:
{
uint8_t v___y_3025__boxed_3207_; uint8_t v___x_3026__boxed_3208_; uint8_t v_____do__lift_3028__boxed_3209_; lean_object* v_res_3210_; 
v___y_3025__boxed_3207_ = lean_unbox(v___y_3202_);
v___x_3026__boxed_3208_ = lean_unbox(v___x_3203_);
v_____do__lift_3028__boxed_3209_ = lean_unbox(v_____do__lift_3205_);
v_res_3210_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9(v___y_3025__boxed_3207_, v___x_3026__boxed_3208_, v___f_3204_, v_____do__lift_3028__boxed_3209_);
return v_res_3210_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13(uint8_t v___x_3211_, lean_object* v___f_3212_, lean_object* v_requestStream_3213_, uint8_t v___x_3214_, lean_object* v_x_3215_){
_start:
{
uint8_t v___y_3218_; 
if (lean_obj_tag(v_x_3215_) == 0)
{
lean_object* v_a_3232_; lean_object* v___x_3234_; uint8_t v_isShared_3235_; uint8_t v_isSharedCheck_3240_; 
lean_dec_ref(v_requestStream_3213_);
lean_dec_ref(v___f_3212_);
v_a_3232_ = lean_ctor_get(v_x_3215_, 0);
v_isSharedCheck_3240_ = !lean_is_exclusive(v_x_3215_);
if (v_isSharedCheck_3240_ == 0)
{
v___x_3234_ = v_x_3215_;
v_isShared_3235_ = v_isSharedCheck_3240_;
goto v_resetjp_3233_;
}
else
{
lean_inc(v_a_3232_);
lean_dec(v_x_3215_);
v___x_3234_ = lean_box(0);
v_isShared_3235_ = v_isSharedCheck_3240_;
goto v_resetjp_3233_;
}
v_resetjp_3233_:
{
lean_object* v___x_3237_; 
if (v_isShared_3235_ == 0)
{
v___x_3237_ = v___x_3234_;
goto v_reusejp_3236_;
}
else
{
lean_object* v_reuseFailAlloc_3239_; 
v_reuseFailAlloc_3239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3239_, 0, v_a_3232_);
v___x_3237_ = v_reuseFailAlloc_3239_;
goto v_reusejp_3236_;
}
v_reusejp_3236_:
{
lean_object* v___x_3238_; 
v___x_3238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3238_, 0, v___x_3237_);
return v___x_3238_;
}
}
}
else
{
lean_object* v_a_3241_; uint8_t v___x_3242_; 
v_a_3241_ = lean_ctor_get(v_x_3215_, 0);
lean_inc(v_a_3241_);
lean_dec_ref_known(v_x_3215_, 1);
v___x_3242_ = lean_unbox(v_a_3241_);
lean_dec(v_a_3241_);
if (v___x_3242_ == 0)
{
v___y_3218_ = v___x_3214_;
goto v___jp_3217_;
}
else
{
v___y_3218_ = v___x_3211_;
goto v___jp_3217_;
}
}
v___jp_3217_:
{
lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___f_3221_; 
v___x_3219_ = lean_box(v___y_3218_);
v___x_3220_ = lean_box(v___x_3211_);
v___f_3221_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__9___boxed), 5, 3);
lean_closure_set(v___f_3221_, 0, v___x_3219_);
lean_closure_set(v___f_3221_, 1, v___x_3220_);
lean_closure_set(v___f_3221_, 2, v___f_3212_);
if (v___y_3218_ == 0)
{
lean_object* v___f_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; 
lean_dec_ref(v_requestStream_3213_);
v___f_3222_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3222_, 0, v___f_3221_);
v___x_3223_ = lean_unsigned_to_nat(0u);
v___x_3224_ = lean_box(v___y_3218_);
v___x_3225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3225_, 0, v___x_3224_);
v___x_3226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3226_, 0, v___x_3225_);
v___x_3227_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3223_, v___y_3218_, v___x_3226_, v___f_3222_);
return v___x_3227_;
}
else
{
lean_object* v___f_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; 
v___f_3228_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3228_, 0, v___f_3221_);
v___x_3229_ = lean_unsigned_to_nat(0u);
v___x_3230_ = l_Std_Http_Body_Stream_hasInterest(v_requestStream_3213_);
v___x_3231_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3229_, v___x_3211_, v___x_3230_, v___f_3228_);
return v___x_3231_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13___boxed(lean_object* v___x_3243_, lean_object* v___f_3244_, lean_object* v_requestStream_3245_, lean_object* v___x_3246_, lean_object* v_x_3247_, lean_object* v___y_3248_){
_start:
{
uint8_t v___x_3054__boxed_3249_; uint8_t v___x_3056__boxed_3250_; lean_object* v_res_3251_; 
v___x_3054__boxed_3249_ = lean_unbox(v___x_3243_);
v___x_3056__boxed_3250_ = lean_unbox(v___x_3246_);
v_res_3251_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13(v___x_3054__boxed_3249_, v___f_3244_, v_requestStream_3245_, v___x_3056__boxed_3250_, v_x_3247_);
return v_res_3251_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3(void){
_start:
{
lean_object* v___x_3259_; lean_object* v___f_3260_; lean_object* v___f_3261_; 
v___x_3259_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__4);
v___f_3260_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__2));
v___f_3261_ = lean_alloc_closure((void*)(l_instMonadLiftTOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3261_, 0, v___f_3260_);
lean_closure_set(v___f_3261_, 1, v___x_3259_);
return v___f_3261_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4(void){
_start:
{
lean_object* v___f_3262_; lean_object* v___x_3263_; 
v___f_3262_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__3);
v___x_3263_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_3263_, 0, lean_box(0));
lean_closure_set(v___x_3263_, 1, lean_box(0));
lean_closure_set(v___x_3263_, 2, lean_box(0));
lean_closure_set(v___x_3263_, 3, v___f_3262_);
return v___x_3263_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(lean_object* v_inst_3264_, lean_object* v_inst_3265_, lean_object* v_inst_3266_, lean_object* v_env_3267_, lean_object* v_s_3268_, lean_object* v_live_3269_){
_start:
{
uint8_t v___x_3271_; 
v___x_3271_ = l_Std_Http_Server_Driver_State_asksContinue(v_s_3268_);
if (v___x_3271_ == 0)
{
uint8_t v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___f_3275_; lean_object* v___f_3276_; lean_object* v___x_3277_; lean_object* v___f_3278_; lean_object* v___x_3279_; lean_object* v___f_3280_; uint8_t v___x_3281_; 
v___x_3272_ = 1;
v___x_3273_ = lean_box(v___x_3272_);
v___x_3274_ = lean_box(v___x_3271_);
lean_inc_ref_n(v_live_3269_, 3);
v___f_3275_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3275_, 0, v___x_3273_);
lean_closure_set(v___f_3275_, 1, v___x_3274_);
lean_closure_set(v___f_3275_, 2, v_live_3269_);
lean_inc_ref(v___f_3275_);
v___f_3276_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3276_, 0, v___f_3275_);
v___x_3277_ = lean_box(v___x_3271_);
lean_inc_ref_n(v_s_3268_, 2);
lean_inc_ref(v_inst_3266_);
lean_inc_ref(v_env_3267_);
v___f_3278_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__4___boxed), 9, 7);
lean_closure_set(v___f_3278_, 0, v_env_3267_);
lean_closure_set(v___f_3278_, 1, v_inst_3266_);
lean_closure_set(v___f_3278_, 2, v_s_3268_);
lean_closure_set(v___f_3278_, 3, v_live_3269_);
lean_closure_set(v___f_3278_, 4, v___f_3275_);
lean_closure_set(v___f_3278_, 5, v___x_3277_);
lean_closure_set(v___f_3278_, 6, v___f_3276_);
v___x_3279_ = lean_box(v___x_3271_);
v___f_3280_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_3280_, 0, v_env_3267_);
lean_closure_set(v___f_3280_, 1, v_s_3268_);
lean_closure_set(v___f_3280_, 2, v_inst_3264_);
lean_closure_set(v___f_3280_, 3, v_inst_3265_);
lean_closure_set(v___f_3280_, 4, v_inst_3266_);
lean_closure_set(v___f_3280_, 5, v_live_3269_);
lean_closure_set(v___f_3280_, 6, v___x_3279_);
lean_closure_set(v___f_3280_, 7, v___f_3278_);
v___x_3281_ = l_Std_Http_Server_Driver_State_readsBodyState(v_s_3268_);
lean_dec_ref(v_s_3268_);
if (v___x_3281_ == 0)
{
lean_object* v___f_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; 
lean_dec_ref(v_live_3269_);
v___f_3282_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_3282_, 0, v___f_3280_);
v___x_3283_ = lean_box(v___x_3281_);
v___x_3284_ = lean_box(v___x_3281_);
v___x_3285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3285_, 0, v___x_3283_);
lean_ctor_set(v___x_3285_, 1, v___x_3284_);
v___x_3286_ = lean_unsigned_to_nat(0u);
v___x_3287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3287_, 0, v___x_3285_);
v___x_3288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3288_, 0, v___x_3287_);
v___x_3289_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3286_, v___x_3281_, v___x_3288_, v___f_3282_);
return v___x_3289_;
}
else
{
lean_object* v_requestStream_3290_; lean_object* v___f_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___f_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___f_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___f_3300_; lean_object* v___f_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_2373__overap_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; 
v_requestStream_3290_ = lean_ctor_get(v_live_3269_, 0);
lean_inc_ref_n(v_requestStream_3290_, 2);
lean_dec_ref(v_live_3269_);
v___f_3291_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_3291_, 0, v___f_3280_);
v___x_3292_ = lean_box(v___x_3271_);
v___x_3293_ = lean_box(v___x_3281_);
v___f_3294_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__10___boxed), 5, 2);
lean_closure_set(v___f_3294_, 0, v___x_3292_);
lean_closure_set(v___f_3294_, 1, v___x_3293_);
v___x_3295_ = lean_box(v___x_3271_);
v___x_3296_ = lean_box(v___x_3281_);
v___f_3297_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___lam__13___boxed), 6, 4);
lean_closure_set(v___f_3297_, 0, v___x_3295_);
lean_closure_set(v___f_3297_, 1, v___f_3291_);
lean_closure_set(v___f_3297_, 2, v_requestStream_3290_);
lean_closure_set(v___f_3297_, 3, v___x_3296_);
v___x_3298_ = lean_unsigned_to_nat(0u);
v___x_3299_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__3);
v___f_3300_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__8);
v___f_3301_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_perform___redArg___closed__9));
v___x_3302_ = lean_obj_once(&l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4, &l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4_once, _init_l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___closed__4);
v___x_3303_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_3303_, 0, lean_box(0));
lean_closure_set(v___x_3303_, 1, lean_box(0));
lean_closure_set(v___x_3303_, 2, v___x_3299_);
lean_closure_set(v___x_3303_, 3, lean_box(0));
lean_closure_set(v___x_3303_, 4, lean_box(0));
lean_closure_set(v___x_3303_, 5, v___x_3302_);
lean_closure_set(v___x_3303_, 6, v___f_3294_);
v___x_2373__overap_3304_ = l_Std_Mutex_atomically___redArg(v___x_3299_, v___f_3300_, v___f_3301_, v_requestStream_3290_, v___x_3303_);
v___x_3305_ = lean_apply_1(v___x_2373__overap_3304_, lean_box(0));
v___x_3306_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3298_, v___x_3271_, v___x_3305_, v___f_3297_);
return v___x_3306_;
}
}
else
{
lean_object* v___x_3307_; 
lean_dec_ref(v_s_3268_);
lean_dec_ref(v_inst_3266_);
lean_dec_ref(v_inst_3265_);
lean_dec_ref(v_inst_3264_);
v___x_3307_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_waitContinue___redArg(v_env_3267_, v_live_3269_);
return v___x_3307_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg___boxed(lean_object* v_inst_3308_, lean_object* v_inst_3309_, lean_object* v_inst_3310_, lean_object* v_env_3311_, lean_object* v_s_3312_, lean_object* v_live_3313_, lean_object* v_a_3314_){
_start:
{
lean_object* v_res_3315_; 
v_res_3315_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(v_inst_3308_, v_inst_3309_, v_inst_3310_, v_env_3311_, v_s_3312_, v_live_3313_);
return v_res_3315_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait(lean_object* v_00_u03b1_3316_, lean_object* v_00_u03c3_3317_, lean_object* v_inst_3318_, lean_object* v_inst_3319_, lean_object* v_inst_3320_, lean_object* v_env_3321_, lean_object* v_s_3322_, lean_object* v_live_3323_){
_start:
{
lean_object* v___x_3325_; 
v___x_3325_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(v_inst_3318_, v_inst_3319_, v_inst_3320_, v_env_3321_, v_s_3322_, v_live_3323_);
return v___x_3325_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___boxed(lean_object* v_00_u03b1_3326_, lean_object* v_00_u03c3_3327_, lean_object* v_inst_3328_, lean_object* v_inst_3329_, lean_object* v_inst_3330_, lean_object* v_env_3331_, lean_object* v_s_3332_, lean_object* v_live_3333_, lean_object* v_a_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait(v_00_u03b1_3326_, v_00_u03c3_3327_, v_inst_3328_, v_inst_3329_, v_inst_3330_, v_env_3331_, v_s_3332_, v_live_3333_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0(lean_object* v_x_3336_){
_start:
{
if (lean_obj_tag(v_x_3336_) == 0)
{
lean_object* v_a_3338_; lean_object* v___x_3340_; uint8_t v_isShared_3341_; uint8_t v_isSharedCheck_3346_; 
v_a_3338_ = lean_ctor_get(v_x_3336_, 0);
v_isSharedCheck_3346_ = !lean_is_exclusive(v_x_3336_);
if (v_isSharedCheck_3346_ == 0)
{
v___x_3340_ = v_x_3336_;
v_isShared_3341_ = v_isSharedCheck_3346_;
goto v_resetjp_3339_;
}
else
{
lean_inc(v_a_3338_);
lean_dec(v_x_3336_);
v___x_3340_ = lean_box(0);
v_isShared_3341_ = v_isSharedCheck_3346_;
goto v_resetjp_3339_;
}
v_resetjp_3339_:
{
lean_object* v___x_3343_; 
if (v_isShared_3341_ == 0)
{
v___x_3343_ = v___x_3340_;
goto v_reusejp_3342_;
}
else
{
lean_object* v_reuseFailAlloc_3345_; 
v_reuseFailAlloc_3345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3345_, 0, v_a_3338_);
v___x_3343_ = v_reuseFailAlloc_3345_;
goto v_reusejp_3342_;
}
v_reusejp_3342_:
{
lean_object* v___x_3344_; 
v___x_3344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3344_, 0, v___x_3343_);
return v___x_3344_;
}
}
}
else
{
lean_object* v_a_3347_; lean_object* v___x_3349_; uint8_t v_isShared_3350_; uint8_t v_isSharedCheck_3356_; 
v_a_3347_ = lean_ctor_get(v_x_3336_, 0);
v_isSharedCheck_3356_ = !lean_is_exclusive(v_x_3336_);
if (v_isSharedCheck_3356_ == 0)
{
v___x_3349_ = v_x_3336_;
v_isShared_3350_ = v_isSharedCheck_3356_;
goto v_resetjp_3348_;
}
else
{
lean_inc(v_a_3347_);
lean_dec(v_x_3336_);
v___x_3349_ = lean_box(0);
v_isShared_3350_ = v_isSharedCheck_3356_;
goto v_resetjp_3348_;
}
v_resetjp_3348_:
{
lean_object* v_fst_3351_; lean_object* v___x_3353_; 
v_fst_3351_ = lean_ctor_get(v_a_3347_, 0);
lean_inc(v_fst_3351_);
lean_dec(v_a_3347_);
if (v_isShared_3350_ == 0)
{
lean_ctor_set(v___x_3349_, 0, v_fst_3351_);
v___x_3353_ = v___x_3349_;
goto v_reusejp_3352_;
}
else
{
lean_object* v_reuseFailAlloc_3355_; 
v_reuseFailAlloc_3355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3355_, 0, v_fst_3351_);
v___x_3353_ = v_reuseFailAlloc_3355_;
goto v_reusejp_3352_;
}
v_reusejp_3352_:
{
lean_object* v___x_3354_; 
v___x_3354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3354_, 0, v___x_3353_);
return v___x_3354_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0___boxed(lean_object* v_x_3357_, lean_object* v___y_3358_){
_start:
{
lean_object* v_res_3359_; 
v_res_3359_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__0(v_x_3357_);
return v_res_3359_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1(lean_object* v_x_3360_){
_start:
{
lean_object* v_fst_3361_; 
v_fst_3361_ = lean_ctor_get(v_x_3360_, 0);
lean_inc(v_fst_3361_);
return v_fst_3361_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1___boxed(lean_object* v_x_3362_){
_start:
{
lean_object* v_res_3363_; 
v_res_3363_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__1(v_x_3362_);
lean_dec_ref(v_x_3362_);
return v_res_3363_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2(lean_object* v_____s_3364_){
_start:
{
lean_object* v_snd_3366_; lean_object* v_fst_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3387_; 
v_snd_3366_ = lean_ctor_get(v_____s_3364_, 1);
v_fst_3367_ = lean_ctor_get(v_____s_3364_, 0);
v_isSharedCheck_3387_ = !lean_is_exclusive(v_____s_3364_);
if (v_isSharedCheck_3387_ == 0)
{
v___x_3369_ = v_____s_3364_;
v_isShared_3370_ = v_isSharedCheck_3387_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_snd_3366_);
lean_inc(v_fst_3367_);
lean_dec(v_____s_3364_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3387_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v_fst_3371_; lean_object* v_snd_3372_; lean_object* v___x_3374_; uint8_t v_isShared_3375_; uint8_t v_isSharedCheck_3386_; 
v_fst_3371_ = lean_ctor_get(v_snd_3366_, 0);
v_snd_3372_ = lean_ctor_get(v_snd_3366_, 1);
v_isSharedCheck_3386_ = !lean_is_exclusive(v_snd_3366_);
if (v_isSharedCheck_3386_ == 0)
{
v___x_3374_ = v_snd_3366_;
v_isShared_3375_ = v_isSharedCheck_3386_;
goto v_resetjp_3373_;
}
else
{
lean_inc(v_snd_3372_);
lean_inc(v_fst_3371_);
lean_dec(v_snd_3366_);
v___x_3374_ = lean_box(0);
v_isShared_3375_ = v_isSharedCheck_3386_;
goto v_resetjp_3373_;
}
v_resetjp_3373_:
{
lean_object* v___x_3376_; lean_object* v___x_3378_; 
v___x_3376_ = lean_box(0);
if (v_isShared_3375_ == 0)
{
v___x_3378_ = v___x_3374_;
goto v_reusejp_3377_;
}
else
{
lean_object* v_reuseFailAlloc_3385_; 
v_reuseFailAlloc_3385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3385_, 0, v_fst_3371_);
lean_ctor_set(v_reuseFailAlloc_3385_, 1, v_snd_3372_);
v___x_3378_ = v_reuseFailAlloc_3385_;
goto v_reusejp_3377_;
}
v_reusejp_3377_:
{
lean_object* v___x_3380_; 
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 1, v___x_3378_);
v___x_3380_ = v___x_3369_;
goto v_reusejp_3379_;
}
else
{
lean_object* v_reuseFailAlloc_3384_; 
v_reuseFailAlloc_3384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3384_, 0, v_fst_3367_);
lean_ctor_set(v_reuseFailAlloc_3384_, 1, v___x_3378_);
v___x_3380_ = v_reuseFailAlloc_3384_;
goto v_reusejp_3379_;
}
v_reusejp_3379_:
{
lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; 
v___x_3381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3381_, 0, v___x_3376_);
lean_ctor_set(v___x_3381_, 1, v___x_3380_);
v___x_3382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3381_);
v___x_3383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3383_, 0, v___x_3382_);
return v___x_3383_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2___boxed(lean_object* v_____s_3388_, lean_object* v___y_3389_){
_start:
{
lean_object* v_res_3390_; 
v_res_3390_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__2(v_____s_3388_);
return v_res_3390_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3(lean_object* v_a_3391_, lean_object* v_x_3392_){
_start:
{
if (lean_obj_tag(v_x_3392_) == 0)
{
lean_object* v___x_3394_; 
v___x_3394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3394_, 0, v_x_3392_);
return v___x_3394_;
}
else
{
lean_object* v___x_3396_; uint8_t v_isShared_3397_; uint8_t v_isSharedCheck_3403_; 
v_isSharedCheck_3403_ = !lean_is_exclusive(v_x_3392_);
if (v_isSharedCheck_3403_ == 0)
{
lean_object* v_unused_3404_; 
v_unused_3404_ = lean_ctor_get(v_x_3392_, 0);
lean_dec(v_unused_3404_);
v___x_3396_ = v_x_3392_;
v_isShared_3397_ = v_isSharedCheck_3403_;
goto v_resetjp_3395_;
}
else
{
lean_dec(v_x_3392_);
v___x_3396_ = lean_box(0);
v_isShared_3397_ = v_isSharedCheck_3403_;
goto v_resetjp_3395_;
}
v_resetjp_3395_:
{
lean_object* v___x_3398_; lean_object* v___x_3400_; 
v___x_3398_ = l_Std_Http_Internal_Outbox_stop___redArg(v_a_3391_);
if (v_isShared_3397_ == 0)
{
lean_ctor_set(v___x_3396_, 0, v___x_3398_);
v___x_3400_ = v___x_3396_;
goto v_reusejp_3399_;
}
else
{
lean_object* v_reuseFailAlloc_3402_; 
v_reuseFailAlloc_3402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3402_, 0, v___x_3398_);
v___x_3400_ = v_reuseFailAlloc_3402_;
goto v_reusejp_3399_;
}
v_reusejp_3399_:
{
lean_object* v___x_3401_; 
v___x_3401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3401_, 0, v___x_3400_);
return v___x_3401_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3___boxed(lean_object* v_a_3405_, lean_object* v_x_3406_, lean_object* v___y_3407_){
_start:
{
lean_object* v_res_3408_; 
v_res_3408_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3(v_a_3405_, v_x_3406_);
lean_dec_ref(v_a_3405_);
return v_res_3408_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4(lean_object* v_fst_3409_, lean_object* v_x_3410_){
_start:
{
if (lean_obj_tag(v_x_3410_) == 0)
{
lean_object* v_a_3412_; lean_object* v___x_3414_; uint8_t v_isShared_3415_; uint8_t v_isSharedCheck_3420_; 
lean_dec_ref(v_fst_3409_);
v_a_3412_ = lean_ctor_get(v_x_3410_, 0);
v_isSharedCheck_3420_ = !lean_is_exclusive(v_x_3410_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3414_ = v_x_3410_;
v_isShared_3415_ = v_isSharedCheck_3420_;
goto v_resetjp_3413_;
}
else
{
lean_inc(v_a_3412_);
lean_dec(v_x_3410_);
v___x_3414_ = lean_box(0);
v_isShared_3415_ = v_isSharedCheck_3420_;
goto v_resetjp_3413_;
}
v_resetjp_3413_:
{
lean_object* v___x_3417_; 
if (v_isShared_3415_ == 0)
{
v___x_3417_ = v___x_3414_;
goto v_reusejp_3416_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v_a_3412_);
v___x_3417_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3416_;
}
v_reusejp_3416_:
{
lean_object* v___x_3418_; 
v___x_3418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3418_, 0, v___x_3417_);
return v___x_3418_;
}
}
}
else
{
lean_object* v_a_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3440_; 
v_a_3421_ = lean_ctor_get(v_x_3410_, 0);
v_isSharedCheck_3440_ = !lean_is_exclusive(v_x_3410_);
if (v_isSharedCheck_3440_ == 0)
{
v___x_3423_ = v_x_3410_;
v_isShared_3424_ = v_isSharedCheck_3440_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_a_3421_);
lean_dec(v_x_3410_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3440_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v_fst_3425_; lean_object* v_snd_3426_; lean_object* v___x_3428_; uint8_t v_isShared_3429_; uint8_t v_isSharedCheck_3439_; 
v_fst_3425_ = lean_ctor_get(v_a_3421_, 0);
v_snd_3426_ = lean_ctor_get(v_a_3421_, 1);
v_isSharedCheck_3439_ = !lean_is_exclusive(v_a_3421_);
if (v_isSharedCheck_3439_ == 0)
{
v___x_3428_ = v_a_3421_;
v_isShared_3429_ = v_isSharedCheck_3439_;
goto v_resetjp_3427_;
}
else
{
lean_inc(v_snd_3426_);
lean_inc(v_fst_3425_);
lean_dec(v_a_3421_);
v___x_3428_ = lean_box(0);
v_isShared_3429_ = v_isSharedCheck_3439_;
goto v_resetjp_3427_;
}
v_resetjp_3427_:
{
lean_object* v___x_3431_; 
if (v_isShared_3429_ == 0)
{
lean_ctor_set(v___x_3428_, 1, v_fst_3425_);
lean_ctor_set(v___x_3428_, 0, v_fst_3409_);
v___x_3431_ = v___x_3428_;
goto v_reusejp_3430_;
}
else
{
lean_object* v_reuseFailAlloc_3438_; 
v_reuseFailAlloc_3438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3438_, 0, v_fst_3409_);
lean_ctor_set(v_reuseFailAlloc_3438_, 1, v_fst_3425_);
v___x_3431_ = v_reuseFailAlloc_3438_;
goto v_reusejp_3430_;
}
v_reusejp_3430_:
{
lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3435_; 
v___x_3432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3432_, 0, v_snd_3426_);
lean_ctor_set(v___x_3432_, 1, v___x_3431_);
v___x_3433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3433_, 0, v___x_3432_);
if (v_isShared_3424_ == 0)
{
lean_ctor_set(v___x_3423_, 0, v___x_3433_);
v___x_3435_ = v___x_3423_;
goto v_reusejp_3434_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v___x_3433_);
v___x_3435_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3434_;
}
v_reusejp_3434_:
{
lean_object* v___x_3436_; 
v___x_3436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3436_, 0, v___x_3435_);
return v___x_3436_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4___boxed(lean_object* v_fst_3441_, lean_object* v_x_3442_, lean_object* v___y_3443_){
_start:
{
lean_object* v_res_3444_; 
v_res_3444_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4(v_fst_3441_, v_x_3442_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5(lean_object* v_fst_3445_, lean_object* v___x_3446_, lean_object* v_inst_3447_, lean_object* v_h_3448_, lean_object* v_responseBodyInstance_3449_, lean_object* v___x_3450_, lean_object* v___f_3451_, lean_object* v_snd_3452_, lean_object* v_x_3453_){
_start:
{
if (lean_obj_tag(v_x_3453_) == 0)
{
lean_object* v_a_3455_; lean_object* v___x_3457_; uint8_t v_isShared_3458_; uint8_t v_isSharedCheck_3463_; 
lean_dec(v_snd_3452_);
lean_dec_ref(v___f_3451_);
lean_dec_ref(v___x_3450_);
lean_dec_ref(v_responseBodyInstance_3449_);
lean_dec_ref(v_h_3448_);
lean_dec_ref(v_inst_3447_);
lean_dec(v___x_3446_);
lean_dec_ref(v_fst_3445_);
v_a_3455_ = lean_ctor_get(v_x_3453_, 0);
v_isSharedCheck_3463_ = !lean_is_exclusive(v_x_3453_);
if (v_isSharedCheck_3463_ == 0)
{
v___x_3457_ = v_x_3453_;
v_isShared_3458_ = v_isSharedCheck_3463_;
goto v_resetjp_3456_;
}
else
{
lean_inc(v_a_3455_);
lean_dec(v_x_3453_);
v___x_3457_ = lean_box(0);
v_isShared_3458_ = v_isSharedCheck_3463_;
goto v_resetjp_3456_;
}
v_resetjp_3456_:
{
lean_object* v___x_3460_; 
if (v_isShared_3458_ == 0)
{
v___x_3460_ = v___x_3457_;
goto v_reusejp_3459_;
}
else
{
lean_object* v_reuseFailAlloc_3462_; 
v_reuseFailAlloc_3462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3462_, 0, v_a_3455_);
v___x_3460_ = v_reuseFailAlloc_3462_;
goto v_reusejp_3459_;
}
v_reusejp_3459_:
{
lean_object* v___x_3461_; 
v___x_3461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3461_, 0, v___x_3460_);
return v___x_3461_;
}
}
}
else
{
lean_object* v_a_3464_; lean_object* v___x_3466_; uint8_t v_isShared_3467_; uint8_t v_isSharedCheck_3515_; 
v_a_3464_ = lean_ctor_get(v_x_3453_, 0);
v_isSharedCheck_3515_ = !lean_is_exclusive(v_x_3453_);
if (v_isSharedCheck_3515_ == 0)
{
v___x_3466_ = v_x_3453_;
v_isShared_3467_ = v_isSharedCheck_3515_;
goto v_resetjp_3465_;
}
else
{
lean_inc(v_a_3464_);
lean_dec(v_x_3453_);
v___x_3466_ = lean_box(0);
v_isShared_3467_ = v_isSharedCheck_3515_;
goto v_resetjp_3465_;
}
v_resetjp_3465_:
{
lean_object* v_fst_3468_; lean_object* v_snd_3469_; lean_object* v___x_3471_; uint8_t v_isShared_3472_; uint8_t v_isSharedCheck_3514_; 
v_fst_3468_ = lean_ctor_get(v_a_3464_, 0);
v_snd_3469_ = lean_ctor_get(v_a_3464_, 1);
v_isSharedCheck_3514_ = !lean_is_exclusive(v_a_3464_);
if (v_isSharedCheck_3514_ == 0)
{
v___x_3471_ = v_a_3464_;
v_isShared_3472_ = v_isSharedCheck_3514_;
goto v_resetjp_3470_;
}
else
{
lean_inc(v_snd_3469_);
lean_inc(v_fst_3468_);
lean_dec(v_a_3464_);
v___x_3471_ = lean_box(0);
v_isShared_3472_ = v_isSharedCheck_3514_;
goto v_resetjp_3470_;
}
v_resetjp_3470_:
{
uint8_t v___x_3473_; 
v___x_3473_ = l_Std_Http_Server_Driver_State_isClosed(v_fst_3445_);
if (v___x_3473_ == 0)
{
lean_dec(v_snd_3452_);
if (lean_obj_tag(v_snd_3469_) == 0)
{
uint8_t v___x_3474_; 
v___x_3474_ = l_Std_Http_Server_Driver_State_waits(v_fst_3445_);
if (v___x_3474_ == 0)
{
lean_object* v___x_3476_; 
lean_dec_ref(v___f_3451_);
lean_dec_ref(v___x_3450_);
lean_dec_ref(v_responseBodyInstance_3449_);
lean_dec_ref(v_h_3448_);
lean_dec_ref(v_inst_3447_);
if (v_isShared_3472_ == 0)
{
lean_ctor_set(v___x_3471_, 1, v___x_3446_);
lean_ctor_set(v___x_3471_, 0, v_fst_3445_);
v___x_3476_ = v___x_3471_;
goto v_reusejp_3475_;
}
else
{
lean_object* v_reuseFailAlloc_3483_; 
v_reuseFailAlloc_3483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3483_, 0, v_fst_3445_);
lean_ctor_set(v_reuseFailAlloc_3483_, 1, v___x_3446_);
v___x_3476_ = v_reuseFailAlloc_3483_;
goto v_reusejp_3475_;
}
v_reusejp_3475_:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3480_; 
v___x_3477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3477_, 0, v_fst_3468_);
lean_ctor_set(v___x_3477_, 1, v___x_3476_);
v___x_3478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3478_, 0, v___x_3477_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 0, v___x_3478_);
v___x_3480_ = v___x_3466_;
goto v_reusejp_3479_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v___x_3478_);
v___x_3480_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3479_;
}
v_reusejp_3479_:
{
lean_object* v___x_3481_; 
v___x_3481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3481_, 0, v___x_3480_);
return v___x_3481_;
}
}
}
else
{
lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; 
lean_del_object(v___x_3471_);
lean_del_object(v___x_3466_);
lean_dec(v___x_3446_);
v___x_3484_ = lean_unsigned_to_nat(0u);
v___x_3485_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_wait___redArg(v_inst_3447_, v_h_3448_, v_responseBodyInstance_3449_, v___x_3450_, v_fst_3445_, v_fst_3468_);
v___x_3486_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3484_, v___x_3473_, v___x_3485_, v___f_3451_);
return v___x_3486_;
}
}
else
{
lean_object* v_val_3487_; lean_object* v___x_3489_; uint8_t v_isShared_3490_; uint8_t v_isSharedCheck_3504_; 
lean_dec_ref(v___f_3451_);
lean_dec_ref(v___x_3450_);
lean_dec_ref(v_responseBodyInstance_3449_);
lean_dec_ref(v_h_3448_);
lean_dec_ref(v_inst_3447_);
lean_dec(v___x_3446_);
v_val_3487_ = lean_ctor_get(v_snd_3469_, 0);
v_isSharedCheck_3504_ = !lean_is_exclusive(v_snd_3469_);
if (v_isSharedCheck_3504_ == 0)
{
v___x_3489_ = v_snd_3469_;
v_isShared_3490_ = v_isSharedCheck_3504_;
goto v_resetjp_3488_;
}
else
{
lean_inc(v_val_3487_);
lean_dec(v_snd_3469_);
v___x_3489_ = lean_box(0);
v_isShared_3490_ = v_isSharedCheck_3504_;
goto v_resetjp_3488_;
}
v_resetjp_3488_:
{
lean_object* v___x_3491_; uint8_t v___x_3492_; lean_object* v___x_3494_; 
v___x_3491_ = lean_alloc_ctor(2, 0, 1);
v___x_3492_ = lean_unbox(v_val_3487_);
lean_dec(v_val_3487_);
lean_ctor_set_uint8(v___x_3491_, 0, v___x_3492_);
if (v_isShared_3472_ == 0)
{
lean_ctor_set(v___x_3471_, 1, v___x_3491_);
lean_ctor_set(v___x_3471_, 0, v_fst_3445_);
v___x_3494_ = v___x_3471_;
goto v_reusejp_3493_;
}
else
{
lean_object* v_reuseFailAlloc_3503_; 
v_reuseFailAlloc_3503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3503_, 0, v_fst_3445_);
lean_ctor_set(v_reuseFailAlloc_3503_, 1, v___x_3491_);
v___x_3494_ = v_reuseFailAlloc_3503_;
goto v_reusejp_3493_;
}
v_reusejp_3493_:
{
lean_object* v___x_3495_; lean_object* v___x_3497_; 
v___x_3495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3495_, 0, v_fst_3468_);
lean_ctor_set(v___x_3495_, 1, v___x_3494_);
if (v_isShared_3490_ == 0)
{
lean_ctor_set(v___x_3489_, 0, v___x_3495_);
v___x_3497_ = v___x_3489_;
goto v_reusejp_3496_;
}
else
{
lean_object* v_reuseFailAlloc_3502_; 
v_reuseFailAlloc_3502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3502_, 0, v___x_3495_);
v___x_3497_ = v_reuseFailAlloc_3502_;
goto v_reusejp_3496_;
}
v_reusejp_3496_:
{
lean_object* v___x_3499_; 
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 0, v___x_3497_);
v___x_3499_ = v___x_3466_;
goto v_reusejp_3498_;
}
else
{
lean_object* v_reuseFailAlloc_3501_; 
v_reuseFailAlloc_3501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3501_, 0, v___x_3497_);
v___x_3499_ = v_reuseFailAlloc_3501_;
goto v_reusejp_3498_;
}
v_reusejp_3498_:
{
lean_object* v___x_3500_; 
v___x_3500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3500_, 0, v___x_3499_);
return v___x_3500_;
}
}
}
}
}
}
else
{
lean_object* v___x_3506_; 
lean_dec(v_snd_3469_);
lean_dec_ref(v___f_3451_);
lean_dec_ref(v___x_3450_);
lean_dec_ref(v_responseBodyInstance_3449_);
lean_dec_ref(v_h_3448_);
lean_dec_ref(v_inst_3447_);
lean_dec(v___x_3446_);
if (v_isShared_3472_ == 0)
{
lean_ctor_set(v___x_3471_, 1, v_snd_3452_);
lean_ctor_set(v___x_3471_, 0, v_fst_3445_);
v___x_3506_ = v___x_3471_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3513_; 
v_reuseFailAlloc_3513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3513_, 0, v_fst_3445_);
lean_ctor_set(v_reuseFailAlloc_3513_, 1, v_snd_3452_);
v___x_3506_ = v_reuseFailAlloc_3513_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3510_; 
v___x_3507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3507_, 0, v_fst_3468_);
lean_ctor_set(v___x_3507_, 1, v___x_3506_);
v___x_3508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3508_, 0, v___x_3507_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 0, v___x_3508_);
v___x_3510_ = v___x_3466_;
goto v_reusejp_3509_;
}
else
{
lean_object* v_reuseFailAlloc_3512_; 
v_reuseFailAlloc_3512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3512_, 0, v___x_3508_);
v___x_3510_ = v_reuseFailAlloc_3512_;
goto v_reusejp_3509_;
}
v_reusejp_3509_:
{
lean_object* v___x_3511_; 
v___x_3511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3511_, 0, v___x_3510_);
return v___x_3511_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5___boxed(lean_object* v_fst_3516_, lean_object* v___x_3517_, lean_object* v_inst_3518_, lean_object* v_h_3519_, lean_object* v_responseBodyInstance_3520_, lean_object* v___x_3521_, lean_object* v___f_3522_, lean_object* v_snd_3523_, lean_object* v_x_3524_, lean_object* v___y_3525_){
_start:
{
lean_object* v_res_3526_; 
v_res_3526_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5(v_fst_3516_, v___x_3517_, v_inst_3518_, v_h_3519_, v_responseBodyInstance_3520_, v___x_3521_, v___f_3522_, v_snd_3523_, v_x_3524_);
return v_res_3526_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6(lean_object* v_config_3527_, lean_object* v_fst_3528_, lean_object* v_a_3529_, lean_object* v_snd_3530_, lean_object* v___x_3531_, lean_object* v_inst_3532_, lean_object* v_h_3533_, lean_object* v_responseBodyInstance_3534_, lean_object* v___x_3535_, lean_object* v_fst_3536_, lean_object* v_x_3537_){
_start:
{
if (lean_obj_tag(v_x_3537_) == 0)
{
lean_object* v_a_3539_; lean_object* v___x_3541_; uint8_t v_isShared_3542_; uint8_t v_isSharedCheck_3547_; 
lean_dec(v_fst_3536_);
lean_dec_ref(v___x_3535_);
lean_dec_ref(v_responseBodyInstance_3534_);
lean_dec_ref(v_h_3533_);
lean_dec_ref(v_inst_3532_);
lean_dec(v___x_3531_);
lean_dec(v_snd_3530_);
lean_dec(v_fst_3528_);
v_a_3539_ = lean_ctor_get(v_x_3537_, 0);
v_isSharedCheck_3547_ = !lean_is_exclusive(v_x_3537_);
if (v_isSharedCheck_3547_ == 0)
{
v___x_3541_ = v_x_3537_;
v_isShared_3542_ = v_isSharedCheck_3547_;
goto v_resetjp_3540_;
}
else
{
lean_inc(v_a_3539_);
lean_dec(v_x_3537_);
v___x_3541_ = lean_box(0);
v_isShared_3542_ = v_isSharedCheck_3547_;
goto v_resetjp_3540_;
}
v_resetjp_3540_:
{
lean_object* v___x_3544_; 
if (v_isShared_3542_ == 0)
{
v___x_3544_ = v___x_3541_;
goto v_reusejp_3543_;
}
else
{
lean_object* v_reuseFailAlloc_3546_; 
v_reuseFailAlloc_3546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3546_, 0, v_a_3539_);
v___x_3544_ = v_reuseFailAlloc_3546_;
goto v_reusejp_3543_;
}
v_reusejp_3543_:
{
lean_object* v___x_3545_; 
v___x_3545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3545_, 0, v___x_3544_);
return v___x_3545_;
}
}
}
else
{
lean_object* v_a_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v_fst_3551_; lean_object* v_snd_3552_; lean_object* v___f_3553_; lean_object* v___f_3554_; lean_object* v___x_3555_; uint8_t v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; 
v_a_3548_ = lean_ctor_get(v_x_3537_, 0);
lean_inc(v_a_3548_);
lean_dec_ref_known(v_x_3537_, 1);
v___x_3549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3549_, 0, v_a_3548_);
lean_inc(v_snd_3530_);
v___x_3550_ = l_Std_Http_Server_Driver_step(v_config_3527_, v_fst_3528_, v_a_3529_, v_snd_3530_, v___x_3549_);
v_fst_3551_ = lean_ctor_get(v___x_3550_, 0);
lean_inc_n(v_fst_3551_, 2);
v_snd_3552_ = lean_ctor_get(v___x_3550_, 1);
lean_inc(v_snd_3552_);
lean_dec_ref(v___x_3550_);
v___f_3553_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_3553_, 0, v_fst_3551_);
lean_inc_ref(v___x_3535_);
lean_inc_ref(v_responseBodyInstance_3534_);
lean_inc_ref(v_h_3533_);
lean_inc_ref(v_inst_3532_);
v___f_3554_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__5___boxed), 10, 8);
lean_closure_set(v___f_3554_, 0, v_fst_3551_);
lean_closure_set(v___f_3554_, 1, v___x_3531_);
lean_closure_set(v___f_3554_, 2, v_inst_3532_);
lean_closure_set(v___f_3554_, 3, v_h_3533_);
lean_closure_set(v___f_3554_, 4, v_responseBodyInstance_3534_);
lean_closure_set(v___f_3554_, 5, v___x_3535_);
lean_closure_set(v___f_3554_, 6, v___f_3553_);
lean_closure_set(v___f_3554_, 7, v_snd_3530_);
v___x_3555_ = lean_unsigned_to_nat(0u);
v___x_3556_ = 0;
v___x_3557_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_performAll___redArg(v_inst_3532_, v_h_3533_, v_responseBodyInstance_3534_, v___x_3535_, v_fst_3536_, v_snd_3552_);
v___x_3558_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3555_, v___x_3556_, v___x_3557_, v___f_3554_);
return v___x_3558_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6___boxed(lean_object* v_config_3559_, lean_object* v_fst_3560_, lean_object* v_a_3561_, lean_object* v_snd_3562_, lean_object* v___x_3563_, lean_object* v_inst_3564_, lean_object* v_h_3565_, lean_object* v_responseBodyInstance_3566_, lean_object* v___x_3567_, lean_object* v_fst_3568_, lean_object* v_x_3569_, lean_object* v___y_3570_){
_start:
{
lean_object* v_res_3571_; 
v_res_3571_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6(v_config_3559_, v_fst_3560_, v_a_3561_, v_snd_3562_, v___x_3563_, v_inst_3564_, v_h_3565_, v_responseBodyInstance_3566_, v___x_3567_, v_fst_3568_, v_x_3569_);
lean_dec(v_a_3561_);
lean_dec_ref(v_config_3559_);
return v_res_3571_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7(lean_object* v_config_3572_, lean_object* v_fst_3573_, lean_object* v_snd_3574_, lean_object* v___x_3575_, lean_object* v_inst_3576_, lean_object* v_h_3577_, lean_object* v_responseBodyInstance_3578_, lean_object* v___x_3579_, lean_object* v_fst_3580_, lean_object* v_x_3581_){
_start:
{
if (lean_obj_tag(v_x_3581_) == 0)
{
lean_object* v_a_3583_; lean_object* v___x_3585_; uint8_t v_isShared_3586_; uint8_t v_isSharedCheck_3591_; 
lean_dec(v_fst_3580_);
lean_dec_ref(v___x_3579_);
lean_dec_ref(v_responseBodyInstance_3578_);
lean_dec_ref(v_h_3577_);
lean_dec_ref(v_inst_3576_);
lean_dec(v___x_3575_);
lean_dec(v_snd_3574_);
lean_dec(v_fst_3573_);
lean_dec_ref(v_config_3572_);
v_a_3583_ = lean_ctor_get(v_x_3581_, 0);
v_isSharedCheck_3591_ = !lean_is_exclusive(v_x_3581_);
if (v_isSharedCheck_3591_ == 0)
{
v___x_3585_ = v_x_3581_;
v_isShared_3586_ = v_isSharedCheck_3591_;
goto v_resetjp_3584_;
}
else
{
lean_inc(v_a_3583_);
lean_dec(v_x_3581_);
v___x_3585_ = lean_box(0);
v_isShared_3586_ = v_isSharedCheck_3591_;
goto v_resetjp_3584_;
}
v_resetjp_3584_:
{
lean_object* v___x_3588_; 
if (v_isShared_3586_ == 0)
{
v___x_3588_ = v___x_3585_;
goto v_reusejp_3587_;
}
else
{
lean_object* v_reuseFailAlloc_3590_; 
v_reuseFailAlloc_3590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3590_, 0, v_a_3583_);
v___x_3588_ = v_reuseFailAlloc_3590_;
goto v_reusejp_3587_;
}
v_reusejp_3587_:
{
lean_object* v___x_3589_; 
v___x_3589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3589_, 0, v___x_3588_);
return v___x_3589_;
}
}
}
else
{
lean_object* v_a_3592_; lean_object* v___x_3594_; uint8_t v_isShared_3595_; uint8_t v_isSharedCheck_3612_; 
v_a_3592_ = lean_ctor_get(v_x_3581_, 0);
v_isSharedCheck_3612_ = !lean_is_exclusive(v_x_3581_);
if (v_isSharedCheck_3612_ == 0)
{
v___x_3594_ = v_x_3581_;
v_isShared_3595_ = v_isSharedCheck_3612_;
goto v_resetjp_3593_;
}
else
{
lean_inc(v_a_3592_);
lean_dec(v_x_3581_);
v___x_3594_ = lean_box(0);
v_isShared_3595_ = v_isSharedCheck_3612_;
goto v_resetjp_3593_;
}
v_resetjp_3593_:
{
lean_object* v___f_3596_; lean_object* v___x_3597_; uint8_t v___x_3598_; lean_object* v_val_3600_; lean_object* v___x_3603_; 
v___f_3596_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__6___boxed), 12, 10);
lean_closure_set(v___f_3596_, 0, v_config_3572_);
lean_closure_set(v___f_3596_, 1, v_fst_3573_);
lean_closure_set(v___f_3596_, 2, v_a_3592_);
lean_closure_set(v___f_3596_, 3, v_snd_3574_);
lean_closure_set(v___f_3596_, 4, v___x_3575_);
lean_closure_set(v___f_3596_, 5, v_inst_3576_);
lean_closure_set(v___f_3596_, 6, v_h_3577_);
lean_closure_set(v___f_3596_, 7, v_responseBodyInstance_3578_);
lean_closure_set(v___f_3596_, 8, v___x_3579_);
lean_closure_set(v___f_3596_, 9, v_fst_3580_);
v___x_3597_ = lean_unsigned_to_nat(0u);
v___x_3598_ = 0;
v___x_3603_ = lean_get_current_time();
if (lean_obj_tag(v___x_3603_) == 0)
{
lean_object* v_a_3604_; lean_object* v___x_3606_; 
v_a_3604_ = lean_ctor_get(v___x_3603_, 0);
lean_inc(v_a_3604_);
lean_dec_ref_known(v___x_3603_, 1);
if (v_isShared_3595_ == 0)
{
lean_ctor_set(v___x_3594_, 0, v_a_3604_);
v___x_3606_ = v___x_3594_;
goto v_reusejp_3605_;
}
else
{
lean_object* v_reuseFailAlloc_3607_; 
v_reuseFailAlloc_3607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3607_, 0, v_a_3604_);
v___x_3606_ = v_reuseFailAlloc_3607_;
goto v_reusejp_3605_;
}
v_reusejp_3605_:
{
v_val_3600_ = v___x_3606_;
goto v___jp_3599_;
}
}
else
{
lean_object* v_a_3608_; lean_object* v___x_3610_; 
v_a_3608_ = lean_ctor_get(v___x_3603_, 0);
lean_inc(v_a_3608_);
lean_dec_ref_known(v___x_3603_, 1);
if (v_isShared_3595_ == 0)
{
lean_ctor_set_tag(v___x_3594_, 0);
lean_ctor_set(v___x_3594_, 0, v_a_3608_);
v___x_3610_ = v___x_3594_;
goto v_reusejp_3609_;
}
else
{
lean_object* v_reuseFailAlloc_3611_; 
v_reuseFailAlloc_3611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3611_, 0, v_a_3608_);
v___x_3610_ = v_reuseFailAlloc_3611_;
goto v_reusejp_3609_;
}
v_reusejp_3609_:
{
v_val_3600_ = v___x_3610_;
goto v___jp_3599_;
}
}
v___jp_3599_:
{
lean_object* v___x_3601_; lean_object* v___x_3602_; 
v___x_3601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3601_, 0, v_val_3600_);
v___x_3602_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3597_, v___x_3598_, v___x_3601_, v___f_3596_);
return v___x_3602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7___boxed(lean_object* v_config_3613_, lean_object* v_fst_3614_, lean_object* v_snd_3615_, lean_object* v___x_3616_, lean_object* v_inst_3617_, lean_object* v_h_3618_, lean_object* v_responseBodyInstance_3619_, lean_object* v___x_3620_, lean_object* v_fst_3621_, lean_object* v_x_3622_, lean_object* v___y_3623_){
_start:
{
lean_object* v_res_3624_; 
v_res_3624_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7(v_config_3613_, v_fst_3614_, v_snd_3615_, v___x_3616_, v_inst_3617_, v_h_3618_, v_responseBodyInstance_3619_, v___x_3620_, v_fst_3621_, v_x_3622_);
return v_res_3624_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8(lean_object* v_config_3625_, lean_object* v___x_3626_, lean_object* v_inst_3627_, lean_object* v_h_3628_, lean_object* v_responseBodyInstance_3629_, lean_object* v___x_3630_, lean_object* v_x_3631_, lean_object* v_____s_3632_){
_start:
{
lean_object* v_snd_3634_; lean_object* v_fst_3635_; lean_object* v_fst_3636_; lean_object* v_snd_3637_; lean_object* v___f_3638_; lean_object* v___x_3639_; uint8_t v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; 
v_snd_3634_ = lean_ctor_get(v_____s_3632_, 1);
lean_inc(v_snd_3634_);
v_fst_3635_ = lean_ctor_get(v_____s_3632_, 0);
lean_inc(v_fst_3635_);
lean_dec_ref(v_____s_3632_);
v_fst_3636_ = lean_ctor_get(v_snd_3634_, 0);
lean_inc(v_fst_3636_);
v_snd_3637_ = lean_ctor_get(v_snd_3634_, 1);
lean_inc(v_snd_3637_);
lean_dec(v_snd_3634_);
v___f_3638_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__7___boxed), 11, 9);
lean_closure_set(v___f_3638_, 0, v_config_3625_);
lean_closure_set(v___f_3638_, 1, v_fst_3636_);
lean_closure_set(v___f_3638_, 2, v_snd_3637_);
lean_closure_set(v___f_3638_, 3, v___x_3626_);
lean_closure_set(v___f_3638_, 4, v_inst_3627_);
lean_closure_set(v___f_3638_, 5, v_h_3628_);
lean_closure_set(v___f_3638_, 6, v_responseBodyInstance_3629_);
lean_closure_set(v___f_3638_, 7, v___x_3630_);
lean_closure_set(v___f_3638_, 8, v_fst_3635_);
v___x_3639_ = lean_unsigned_to_nat(0u);
v___x_3640_ = 0;
v___x_3641_ = lean_io_mono_ms_now();
v___x_3642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3642_, 0, v___x_3641_);
v___x_3643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3643_, 0, v___x_3642_);
v___x_3644_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3639_, v___x_3640_, v___x_3643_, v___f_3638_);
return v___x_3644_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8___boxed(lean_object* v_config_3645_, lean_object* v___x_3646_, lean_object* v_inst_3647_, lean_object* v_h_3648_, lean_object* v_responseBodyInstance_3649_, lean_object* v___x_3650_, lean_object* v_x_3651_, lean_object* v_____s_3652_, lean_object* v___y_3653_){
_start:
{
lean_object* v_res_3654_; 
v_res_3654_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8(v_config_3645_, v___x_3646_, v_inst_3647_, v_h_3648_, v_responseBodyInstance_3649_, v___x_3650_, v_x_3651_, v_____s_3652_);
return v_res_3654_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10(lean_object* v___f_3655_, lean_object* v___x_3656_){
_start:
{
lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___f_3660_; lean_object* v___x_3661_; 
v___x_3658_ = lean_unsigned_to_nat(0u);
v___x_3659_ = lean_box(0);
v___f_3660_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_linger___redArg___lam__9___closed__0));
v___x_3661_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3660_, v___f_3655_, v___x_3658_, v___x_3659_, v___x_3656_);
return v___x_3661_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10___boxed(lean_object* v___f_3662_, lean_object* v___x_3663_, lean_object* v___y_3664_){
_start:
{
lean_object* v_res_3665_; 
v_res_3665_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10(v___f_3662_, v___x_3663_);
return v_res_3665_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9(lean_object* v___f_3666_, lean_object* v_close_3667_, lean_object* v_socket_3668_, lean_object* v_x_3669_){
_start:
{
lean_object* v___x_3671_; uint8_t v___x_3672_; lean_object* v_val_3674_; lean_object* v___x_3677_; 
v___x_3671_ = lean_unsigned_to_nat(0u);
v___x_3672_ = 0;
v___x_3677_ = lean_apply_2(v_close_3667_, v_socket_3668_, lean_box(0));
if (lean_obj_tag(v___x_3677_) == 0)
{
lean_object* v_a_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3685_; 
v_a_3678_ = lean_ctor_get(v___x_3677_, 0);
v_isSharedCheck_3685_ = !lean_is_exclusive(v___x_3677_);
if (v_isSharedCheck_3685_ == 0)
{
v___x_3680_ = v___x_3677_;
v_isShared_3681_ = v_isSharedCheck_3685_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_a_3678_);
lean_dec(v___x_3677_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3685_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v___x_3683_; 
if (v_isShared_3681_ == 0)
{
lean_ctor_set_tag(v___x_3680_, 1);
v___x_3683_ = v___x_3680_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3684_; 
v_reuseFailAlloc_3684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3684_, 0, v_a_3678_);
v___x_3683_ = v_reuseFailAlloc_3684_;
goto v_reusejp_3682_;
}
v_reusejp_3682_:
{
v_val_3674_ = v___x_3683_;
goto v___jp_3673_;
}
}
}
else
{
lean_object* v_a_3686_; lean_object* v___x_3688_; uint8_t v_isShared_3689_; uint8_t v_isSharedCheck_3693_; 
v_a_3686_ = lean_ctor_get(v___x_3677_, 0);
v_isSharedCheck_3693_ = !lean_is_exclusive(v___x_3677_);
if (v_isSharedCheck_3693_ == 0)
{
v___x_3688_ = v___x_3677_;
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
else
{
lean_inc(v_a_3686_);
lean_dec(v___x_3677_);
v___x_3688_ = lean_box(0);
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
v_resetjp_3687_:
{
lean_object* v___x_3691_; 
if (v_isShared_3689_ == 0)
{
lean_ctor_set_tag(v___x_3688_, 0);
v___x_3691_ = v___x_3688_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v_a_3686_);
v___x_3691_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
v_val_3674_ = v___x_3691_;
goto v___jp_3673_;
}
}
}
v___jp_3673_:
{
lean_object* v___x_3675_; lean_object* v___x_3676_; 
v___x_3675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3675_, 0, v_val_3674_);
v___x_3676_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3671_, v___x_3672_, v___x_3675_, v___f_3666_);
return v___x_3676_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9___boxed(lean_object* v___f_3694_, lean_object* v_close_3695_, lean_object* v_socket_3696_, lean_object* v_x_3697_, lean_object* v___y_3698_){
_start:
{
lean_object* v_res_3699_; 
v_res_3699_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9(v___f_3694_, v_close_3695_, v_socket_3696_, v_x_3697_);
lean_dec(v_x_3697_);
return v_res_3699_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11(lean_object* v_inst_3700_, lean_object* v_a_3701_, lean_object* v_machine_3702_, lean_object* v_config_3703_, lean_object* v_h_3704_, lean_object* v_responseBodyInstance_3705_, lean_object* v___x_3706_, lean_object* v___f_3707_, lean_object* v___f_3708_, lean_object* v_socket_3709_, lean_object* v___f_3710_, lean_object* v___f_3711_, lean_object* v_x_3712_){
_start:
{
if (lean_obj_tag(v_x_3712_) == 0)
{
lean_object* v_a_3714_; lean_object* v___x_3716_; uint8_t v_isShared_3717_; uint8_t v_isSharedCheck_3722_; 
lean_dec_ref(v___f_3711_);
lean_dec_ref(v___f_3710_);
lean_dec(v_socket_3709_);
lean_dec_ref(v___f_3708_);
lean_dec_ref(v___f_3707_);
lean_dec_ref(v___x_3706_);
lean_dec_ref(v_responseBodyInstance_3705_);
lean_dec_ref(v_h_3704_);
lean_dec_ref(v_config_3703_);
lean_dec_ref(v_machine_3702_);
lean_dec_ref(v_a_3701_);
lean_dec_ref(v_inst_3700_);
v_a_3714_ = lean_ctor_get(v_x_3712_, 0);
v_isSharedCheck_3722_ = !lean_is_exclusive(v_x_3712_);
if (v_isSharedCheck_3722_ == 0)
{
v___x_3716_ = v_x_3712_;
v_isShared_3717_ = v_isSharedCheck_3722_;
goto v_resetjp_3715_;
}
else
{
lean_inc(v_a_3714_);
lean_dec(v_x_3712_);
v___x_3716_ = lean_box(0);
v_isShared_3717_ = v_isSharedCheck_3722_;
goto v_resetjp_3715_;
}
v_resetjp_3715_:
{
lean_object* v___x_3719_; 
if (v_isShared_3717_ == 0)
{
v___x_3719_ = v___x_3716_;
goto v_reusejp_3718_;
}
else
{
lean_object* v_reuseFailAlloc_3721_; 
v_reuseFailAlloc_3721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3721_, 0, v_a_3714_);
v___x_3719_ = v_reuseFailAlloc_3721_;
goto v_reusejp_3718_;
}
v_reusejp_3718_:
{
lean_object* v___x_3720_; 
v___x_3720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3720_, 0, v___x_3719_);
return v___x_3720_;
}
}
}
else
{
lean_object* v_a_3723_; lean_object* v_close_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___f_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___f_3732_; lean_object* v___x_3733_; lean_object* v___f_3734_; lean_object* v___x_3735_; uint8_t v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___y_3740_; 
v_a_3723_ = lean_ctor_get(v_x_3712_, 0);
lean_inc(v_a_3723_);
lean_dec_ref_known(v_x_3712_, 1);
v_close_3724_ = lean_ctor_get(v_inst_3700_, 3);
lean_inc_ref(v_close_3724_);
v___x_3725_ = lean_box(0);
v___x_3726_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3726_, 0, v_a_3701_);
lean_ctor_set(v___x_3726_, 1, v_a_3723_);
lean_ctor_set(v___x_3726_, 2, v___x_3725_);
lean_ctor_set(v___x_3726_, 3, v___x_3725_);
lean_ctor_set(v___x_3726_, 4, v___x_3725_);
v___x_3727_ = l_Std_Http_Server_Driver_init(v_machine_3702_);
v___x_3728_ = lean_box(0);
v___f_3729_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__8___boxed), 9, 6);
lean_closure_set(v___f_3729_, 0, v_config_3703_);
lean_closure_set(v___f_3729_, 1, v___x_3728_);
lean_closure_set(v___f_3729_, 2, v_inst_3700_);
lean_closure_set(v___f_3729_, 3, v_h_3704_);
lean_closure_set(v___f_3729_, 4, v_responseBodyInstance_3705_);
lean_closure_set(v___f_3729_, 5, v___x_3706_);
v___x_3730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3730_, 0, v___x_3727_);
lean_ctor_set(v___x_3730_, 1, v___x_3728_);
v___x_3731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3731_, 0, v___x_3726_);
lean_ctor_set(v___x_3731_, 1, v___x_3730_);
v___f_3732_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__10___boxed), 3, 2);
lean_closure_set(v___f_3732_, 0, v___f_3729_);
lean_closure_set(v___f_3732_, 1, v___x_3731_);
v___x_3733_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___boxed), 6, 5);
lean_closure_set(v___x_3733_, 0, lean_box(0));
lean_closure_set(v___x_3733_, 1, lean_box(0));
lean_closure_set(v___x_3733_, 2, lean_box(0));
lean_closure_set(v___x_3733_, 3, v___f_3732_);
lean_closure_set(v___x_3733_, 4, v___f_3707_);
v___f_3734_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__9___boxed), 5, 3);
lean_closure_set(v___f_3734_, 0, v___f_3708_);
lean_closure_set(v___f_3734_, 1, v_close_3724_);
lean_closure_set(v___f_3734_, 2, v_socket_3709_);
v___x_3735_ = lean_unsigned_to_nat(0u);
v___x_3736_ = 0;
v___x_3737_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_3737_, 0, lean_box(0));
lean_closure_set(v___x_3737_, 1, lean_box(0));
lean_closure_set(v___x_3737_, 2, lean_box(0));
lean_closure_set(v___x_3737_, 3, v___f_3710_);
v___x_3738_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_3733_, v___f_3734_, v___x_3735_, v___x_3736_);
if (lean_obj_tag(v___x_3738_) == 0)
{
lean_object* v_a_3743_; 
lean_dec_ref(v___x_3737_);
v_a_3743_ = lean_ctor_get(v___x_3738_, 0);
lean_inc(v_a_3743_);
lean_dec_ref_known(v___x_3738_, 1);
if (lean_obj_tag(v_a_3743_) == 0)
{
lean_object* v_a_3744_; lean_object* v___x_3746_; uint8_t v_isShared_3747_; uint8_t v_isSharedCheck_3751_; 
v_a_3744_ = lean_ctor_get(v_a_3743_, 0);
v_isSharedCheck_3751_ = !lean_is_exclusive(v_a_3743_);
if (v_isSharedCheck_3751_ == 0)
{
v___x_3746_ = v_a_3743_;
v_isShared_3747_ = v_isSharedCheck_3751_;
goto v_resetjp_3745_;
}
else
{
lean_inc(v_a_3744_);
lean_dec(v_a_3743_);
v___x_3746_ = lean_box(0);
v_isShared_3747_ = v_isSharedCheck_3751_;
goto v_resetjp_3745_;
}
v_resetjp_3745_:
{
lean_object* v___x_3749_; 
if (v_isShared_3747_ == 0)
{
v___x_3749_ = v___x_3746_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3750_; 
v_reuseFailAlloc_3750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3750_, 0, v_a_3744_);
v___x_3749_ = v_reuseFailAlloc_3750_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
v___y_3740_ = v___x_3749_;
goto v___jp_3739_;
}
}
}
else
{
lean_object* v_a_3752_; lean_object* v___x_3754_; uint8_t v_isShared_3755_; uint8_t v_isSharedCheck_3760_; 
v_a_3752_ = lean_ctor_get(v_a_3743_, 0);
v_isSharedCheck_3760_ = !lean_is_exclusive(v_a_3743_);
if (v_isSharedCheck_3760_ == 0)
{
v___x_3754_ = v_a_3743_;
v_isShared_3755_ = v_isSharedCheck_3760_;
goto v_resetjp_3753_;
}
else
{
lean_inc(v_a_3752_);
lean_dec(v_a_3743_);
v___x_3754_ = lean_box(0);
v_isShared_3755_ = v_isSharedCheck_3760_;
goto v_resetjp_3753_;
}
v_resetjp_3753_:
{
lean_object* v_fst_3756_; lean_object* v___x_3758_; 
v_fst_3756_ = lean_ctor_get(v_a_3752_, 0);
lean_inc(v_fst_3756_);
lean_dec(v_a_3752_);
if (v_isShared_3755_ == 0)
{
lean_ctor_set(v___x_3754_, 0, v_fst_3756_);
v___x_3758_ = v___x_3754_;
goto v_reusejp_3757_;
}
else
{
lean_object* v_reuseFailAlloc_3759_; 
v_reuseFailAlloc_3759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3759_, 0, v_fst_3756_);
v___x_3758_ = v_reuseFailAlloc_3759_;
goto v_reusejp_3757_;
}
v_reusejp_3757_:
{
v___y_3740_ = v___x_3758_;
goto v___jp_3739_;
}
}
}
}
else
{
lean_object* v_a_3761_; lean_object* v___x_3763_; uint8_t v_isShared_3764_; uint8_t v_isSharedCheck_3770_; 
v_a_3761_ = lean_ctor_get(v___x_3738_, 0);
v_isSharedCheck_3770_ = !lean_is_exclusive(v___x_3738_);
if (v_isSharedCheck_3770_ == 0)
{
v___x_3763_ = v___x_3738_;
v_isShared_3764_ = v_isSharedCheck_3770_;
goto v_resetjp_3762_;
}
else
{
lean_inc(v_a_3761_);
lean_dec(v___x_3738_);
v___x_3763_ = lean_box(0);
v_isShared_3764_ = v_isSharedCheck_3770_;
goto v_resetjp_3762_;
}
v_resetjp_3762_:
{
lean_object* v___x_3765_; lean_object* v___x_3767_; 
v___x_3765_ = lean_task_map(v___x_3737_, v_a_3761_, v___x_3735_, v___x_3736_);
if (v_isShared_3764_ == 0)
{
lean_ctor_set(v___x_3763_, 0, v___x_3765_);
v___x_3767_ = v___x_3763_;
goto v_reusejp_3766_;
}
else
{
lean_object* v_reuseFailAlloc_3769_; 
v_reuseFailAlloc_3769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3769_, 0, v___x_3765_);
v___x_3767_ = v_reuseFailAlloc_3769_;
goto v_reusejp_3766_;
}
v_reusejp_3766_:
{
lean_object* v___x_3768_; 
v___x_3768_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3735_, v___x_3736_, v___x_3767_, v___f_3711_);
return v___x_3768_;
}
}
}
v___jp_3739_:
{
lean_object* v___x_3741_; lean_object* v___x_3742_; 
v___x_3741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3741_, 0, v___y_3740_);
v___x_3742_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3735_, v___x_3736_, v___x_3741_, v___f_3711_);
return v___x_3742_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11___boxed(lean_object* v_inst_3771_, lean_object* v_a_3772_, lean_object* v_machine_3773_, lean_object* v_config_3774_, lean_object* v_h_3775_, lean_object* v_responseBodyInstance_3776_, lean_object* v___x_3777_, lean_object* v___f_3778_, lean_object* v___f_3779_, lean_object* v_socket_3780_, lean_object* v___f_3781_, lean_object* v___f_3782_, lean_object* v_x_3783_, lean_object* v___y_3784_){
_start:
{
lean_object* v_res_3785_; 
v_res_3785_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11(v_inst_3771_, v_a_3772_, v_machine_3773_, v_config_3774_, v_h_3775_, v_responseBodyInstance_3776_, v___x_3777_, v___f_3778_, v___f_3779_, v_socket_3780_, v___f_3781_, v___f_3782_, v_x_3783_);
return v_res_3785_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12(lean_object* v_inst_3786_, lean_object* v_machine_3787_, lean_object* v_config_3788_, lean_object* v_h_3789_, lean_object* v_responseBodyInstance_3790_, lean_object* v___x_3791_, lean_object* v___f_3792_, lean_object* v___f_3793_, lean_object* v_socket_3794_, lean_object* v___f_3795_, lean_object* v___f_3796_, lean_object* v_x_3797_){
_start:
{
if (lean_obj_tag(v_x_3797_) == 0)
{
lean_object* v_a_3799_; lean_object* v___x_3801_; uint8_t v_isShared_3802_; uint8_t v_isSharedCheck_3807_; 
lean_dec_ref(v___f_3796_);
lean_dec_ref(v___f_3795_);
lean_dec(v_socket_3794_);
lean_dec_ref(v___f_3793_);
lean_dec_ref(v___f_3792_);
lean_dec_ref(v___x_3791_);
lean_dec_ref(v_responseBodyInstance_3790_);
lean_dec_ref(v_h_3789_);
lean_dec_ref(v_config_3788_);
lean_dec_ref(v_machine_3787_);
lean_dec_ref(v_inst_3786_);
v_a_3799_ = lean_ctor_get(v_x_3797_, 0);
v_isSharedCheck_3807_ = !lean_is_exclusive(v_x_3797_);
if (v_isSharedCheck_3807_ == 0)
{
v___x_3801_ = v_x_3797_;
v_isShared_3802_ = v_isSharedCheck_3807_;
goto v_resetjp_3800_;
}
else
{
lean_inc(v_a_3799_);
lean_dec(v_x_3797_);
v___x_3801_ = lean_box(0);
v_isShared_3802_ = v_isSharedCheck_3807_;
goto v_resetjp_3800_;
}
v_resetjp_3800_:
{
lean_object* v___x_3804_; 
if (v_isShared_3802_ == 0)
{
v___x_3804_ = v___x_3801_;
goto v_reusejp_3803_;
}
else
{
lean_object* v_reuseFailAlloc_3806_; 
v_reuseFailAlloc_3806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3806_, 0, v_a_3799_);
v___x_3804_ = v_reuseFailAlloc_3806_;
goto v_reusejp_3803_;
}
v_reusejp_3803_:
{
lean_object* v___x_3805_; 
v___x_3805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3805_, 0, v___x_3804_);
return v___x_3805_;
}
}
}
else
{
lean_object* v_a_3808_; lean_object* v___x_3810_; uint8_t v_isShared_3811_; uint8_t v_isSharedCheck_3822_; 
v_a_3808_ = lean_ctor_get(v_x_3797_, 0);
v_isSharedCheck_3822_ = !lean_is_exclusive(v_x_3797_);
if (v_isSharedCheck_3822_ == 0)
{
v___x_3810_ = v_x_3797_;
v_isShared_3811_ = v_isSharedCheck_3822_;
goto v_resetjp_3809_;
}
else
{
lean_inc(v_a_3808_);
lean_dec(v_x_3797_);
v___x_3810_ = lean_box(0);
v_isShared_3811_ = v_isSharedCheck_3822_;
goto v_resetjp_3809_;
}
v_resetjp_3809_:
{
lean_object* v___f_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; uint8_t v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3818_; 
v___f_3812_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__11___boxed), 14, 12);
lean_closure_set(v___f_3812_, 0, v_inst_3786_);
lean_closure_set(v___f_3812_, 1, v_a_3808_);
lean_closure_set(v___f_3812_, 2, v_machine_3787_);
lean_closure_set(v___f_3812_, 3, v_config_3788_);
lean_closure_set(v___f_3812_, 4, v_h_3789_);
lean_closure_set(v___f_3812_, 5, v_responseBodyInstance_3790_);
lean_closure_set(v___f_3812_, 6, v___x_3791_);
lean_closure_set(v___f_3812_, 7, v___f_3792_);
lean_closure_set(v___f_3812_, 8, v___f_3793_);
lean_closure_set(v___f_3812_, 9, v_socket_3794_);
lean_closure_set(v___f_3812_, 10, v___f_3795_);
lean_closure_set(v___f_3812_, 11, v___f_3796_);
v___x_3813_ = lean_box(0);
v___x_3814_ = lean_unsigned_to_nat(0u);
v___x_3815_ = 0;
v___x_3816_ = l_Std_CloseableChannel_new___redArg(v___x_3813_);
if (v_isShared_3811_ == 0)
{
lean_ctor_set(v___x_3810_, 0, v___x_3816_);
v___x_3818_ = v___x_3810_;
goto v_reusejp_3817_;
}
else
{
lean_object* v_reuseFailAlloc_3821_; 
v_reuseFailAlloc_3821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3821_, 0, v___x_3816_);
v___x_3818_ = v_reuseFailAlloc_3821_;
goto v_reusejp_3817_;
}
v_reusejp_3817_:
{
lean_object* v___x_3819_; lean_object* v___x_3820_; 
v___x_3819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3819_, 0, v___x_3818_);
v___x_3820_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3814_, v___x_3815_, v___x_3819_, v___f_3812_);
return v___x_3820_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12___boxed(lean_object* v_inst_3823_, lean_object* v_machine_3824_, lean_object* v_config_3825_, lean_object* v_h_3826_, lean_object* v_responseBodyInstance_3827_, lean_object* v___x_3828_, lean_object* v___f_3829_, lean_object* v___f_3830_, lean_object* v_socket_3831_, lean_object* v___f_3832_, lean_object* v___f_3833_, lean_object* v_x_3834_, lean_object* v___y_3835_){
_start:
{
lean_object* v_res_3836_; 
v_res_3836_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12(v_inst_3823_, v_machine_3824_, v_config_3825_, v_h_3826_, v_responseBodyInstance_3827_, v___x_3828_, v___f_3829_, v___f_3830_, v_socket_3831_, v___f_3832_, v___f_3833_, v_x_3834_);
return v_res_3836_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13(lean_object* v_handler_3837_, lean_object* v_config_3838_, lean_object* v_extensions_3839_, lean_object* v_socket_3840_, lean_object* v_serverContext_3841_, lean_object* v_connectionContext_3842_, lean_object* v_wd_3843_, lean_object* v_inst_3844_, lean_object* v_machine_3845_, lean_object* v_h_3846_, lean_object* v_responseBodyInstance_3847_, lean_object* v___f_3848_, lean_object* v___f_3849_, lean_object* v___f_3850_, lean_object* v_x_3851_){
_start:
{
if (lean_obj_tag(v_x_3851_) == 0)
{
lean_object* v_a_3853_; lean_object* v___x_3855_; uint8_t v_isShared_3856_; uint8_t v_isSharedCheck_3861_; 
lean_dec_ref(v___f_3850_);
lean_dec_ref(v___f_3849_);
lean_dec_ref(v___f_3848_);
lean_dec_ref(v_responseBodyInstance_3847_);
lean_dec_ref(v_h_3846_);
lean_dec_ref(v_machine_3845_);
lean_dec_ref(v_inst_3844_);
lean_dec_ref(v_wd_3843_);
lean_dec_ref(v_connectionContext_3842_);
lean_dec_ref(v_serverContext_3841_);
lean_dec(v_socket_3840_);
lean_dec(v_extensions_3839_);
lean_dec_ref(v_config_3838_);
lean_dec(v_handler_3837_);
v_a_3853_ = lean_ctor_get(v_x_3851_, 0);
v_isSharedCheck_3861_ = !lean_is_exclusive(v_x_3851_);
if (v_isSharedCheck_3861_ == 0)
{
v___x_3855_ = v_x_3851_;
v_isShared_3856_ = v_isSharedCheck_3861_;
goto v_resetjp_3854_;
}
else
{
lean_inc(v_a_3853_);
lean_dec(v_x_3851_);
v___x_3855_ = lean_box(0);
v_isShared_3856_ = v_isSharedCheck_3861_;
goto v_resetjp_3854_;
}
v_resetjp_3854_:
{
lean_object* v___x_3858_; 
if (v_isShared_3856_ == 0)
{
v___x_3858_ = v___x_3855_;
goto v_reusejp_3857_;
}
else
{
lean_object* v_reuseFailAlloc_3860_; 
v_reuseFailAlloc_3860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3860_, 0, v_a_3853_);
v___x_3858_ = v_reuseFailAlloc_3860_;
goto v_reusejp_3857_;
}
v_reusejp_3857_:
{
lean_object* v___x_3859_; 
v___x_3859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3859_, 0, v___x_3858_);
return v___x_3859_;
}
}
}
else
{
lean_object* v_a_3862_; lean_object* v___f_3863_; lean_object* v___x_3864_; lean_object* v___f_3865_; lean_object* v___x_3866_; uint8_t v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; 
v_a_3862_ = lean_ctor_get(v_x_3851_, 0);
lean_inc_n(v_a_3862_, 2);
lean_dec_ref_known(v_x_3851_, 1);
v___f_3863_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_3863_, 0, v_a_3862_);
lean_inc(v_socket_3840_);
lean_inc_ref(v_config_3838_);
v___x_3864_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3864_, 0, v_handler_3837_);
lean_ctor_set(v___x_3864_, 1, v_config_3838_);
lean_ctor_set(v___x_3864_, 2, v_extensions_3839_);
lean_ctor_set(v___x_3864_, 3, v_socket_3840_);
lean_ctor_set(v___x_3864_, 4, v_a_3862_);
lean_ctor_set(v___x_3864_, 5, v_serverContext_3841_);
lean_ctor_set(v___x_3864_, 6, v_connectionContext_3842_);
lean_ctor_set(v___x_3864_, 7, v_wd_3843_);
v___f_3865_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__12___boxed), 13, 11);
lean_closure_set(v___f_3865_, 0, v_inst_3844_);
lean_closure_set(v___f_3865_, 1, v_machine_3845_);
lean_closure_set(v___f_3865_, 2, v_config_3838_);
lean_closure_set(v___f_3865_, 3, v_h_3846_);
lean_closure_set(v___f_3865_, 4, v_responseBodyInstance_3847_);
lean_closure_set(v___f_3865_, 5, v___x_3864_);
lean_closure_set(v___f_3865_, 6, v___f_3848_);
lean_closure_set(v___f_3865_, 7, v___f_3863_);
lean_closure_set(v___f_3865_, 8, v_socket_3840_);
lean_closure_set(v___f_3865_, 9, v___f_3849_);
lean_closure_set(v___f_3865_, 10, v___f_3850_);
v___x_3866_ = lean_unsigned_to_nat(0u);
v___x_3867_ = 0;
v___x_3868_ = l_Std_Http_Body_mkStream();
v___x_3869_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3866_, v___x_3867_, v___x_3868_, v___f_3865_);
return v___x_3869_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13___boxed(lean_object* v_handler_3870_, lean_object* v_config_3871_, lean_object* v_extensions_3872_, lean_object* v_socket_3873_, lean_object* v_serverContext_3874_, lean_object* v_connectionContext_3875_, lean_object* v_wd_3876_, lean_object* v_inst_3877_, lean_object* v_machine_3878_, lean_object* v_h_3879_, lean_object* v_responseBodyInstance_3880_, lean_object* v___f_3881_, lean_object* v___f_3882_, lean_object* v___f_3883_, lean_object* v_x_3884_, lean_object* v___y_3885_){
_start:
{
lean_object* v_res_3886_; 
v_res_3886_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13(v_handler_3870_, v_config_3871_, v_extensions_3872_, v_socket_3873_, v_serverContext_3874_, v_connectionContext_3875_, v_wd_3876_, v_inst_3877_, v_machine_3878_, v_h_3879_, v_responseBodyInstance_3880_, v___f_3881_, v___f_3882_, v___f_3883_, v_x_3884_);
return v_res_3886_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(lean_object* v_inst_3890_, lean_object* v_h_3891_, lean_object* v_connection_3892_, lean_object* v_config_3893_, lean_object* v_serverContext_3894_, lean_object* v_connectionContext_3895_, lean_object* v_wd_3896_, lean_object* v_handler_3897_){
_start:
{
lean_object* v_responseBodyInstance_3899_; lean_object* v_socket_3900_; lean_object* v_machine_3901_; lean_object* v_extensions_3902_; lean_object* v_writeTimeout_3903_; lean_object* v___f_3904_; lean_object* v___f_3905_; lean_object* v___f_3906_; lean_object* v___f_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; uint8_t v___x_3910_; lean_object* v_val_3912_; lean_object* v___x_3915_; 
v_responseBodyInstance_3899_ = lean_ctor_get(v_h_3891_, 0);
lean_inc_ref(v_responseBodyInstance_3899_);
v_socket_3900_ = lean_ctor_get(v_connection_3892_, 0);
lean_inc_n(v_socket_3900_, 2);
v_machine_3901_ = lean_ctor_get(v_connection_3892_, 1);
lean_inc_ref(v_machine_3901_);
v_extensions_3902_ = lean_ctor_get(v_connection_3892_, 2);
lean_inc(v_extensions_3902_);
lean_dec_ref(v_connection_3892_);
v_writeTimeout_3903_ = lean_ctor_get(v_config_3893_, 7);
lean_inc(v_writeTimeout_3903_);
v___f_3904_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__0));
v___f_3905_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__1));
v___f_3906_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___closed__2));
v___f_3907_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___lam__13___boxed), 16, 14);
lean_closure_set(v___f_3907_, 0, v_handler_3897_);
lean_closure_set(v___f_3907_, 1, v_config_3893_);
lean_closure_set(v___f_3907_, 2, v_extensions_3902_);
lean_closure_set(v___f_3907_, 3, v_socket_3900_);
lean_closure_set(v___f_3907_, 4, v_serverContext_3894_);
lean_closure_set(v___f_3907_, 5, v_connectionContext_3895_);
lean_closure_set(v___f_3907_, 6, v_wd_3896_);
lean_closure_set(v___f_3907_, 7, v_inst_3890_);
lean_closure_set(v___f_3907_, 8, v_machine_3901_);
lean_closure_set(v___f_3907_, 9, v_h_3891_);
lean_closure_set(v___f_3907_, 10, v_responseBodyInstance_3899_);
lean_closure_set(v___f_3907_, 11, v___f_3906_);
lean_closure_set(v___f_3907_, 12, v___f_3905_);
lean_closure_set(v___f_3907_, 13, v___f_3904_);
v___x_3908_ = l_Int_toNat(v_writeTimeout_3903_);
lean_dec(v_writeTimeout_3903_);
v___x_3909_ = lean_unsigned_to_nat(0u);
v___x_3910_ = 0;
v___x_3915_ = l_Std_Http_Internal_Outbox_new___redArg(v_socket_3900_, v___x_3908_);
if (lean_obj_tag(v___x_3915_) == 0)
{
lean_object* v_a_3916_; lean_object* v___x_3918_; uint8_t v_isShared_3919_; uint8_t v_isSharedCheck_3923_; 
v_a_3916_ = lean_ctor_get(v___x_3915_, 0);
v_isSharedCheck_3923_ = !lean_is_exclusive(v___x_3915_);
if (v_isSharedCheck_3923_ == 0)
{
v___x_3918_ = v___x_3915_;
v_isShared_3919_ = v_isSharedCheck_3923_;
goto v_resetjp_3917_;
}
else
{
lean_inc(v_a_3916_);
lean_dec(v___x_3915_);
v___x_3918_ = lean_box(0);
v_isShared_3919_ = v_isSharedCheck_3923_;
goto v_resetjp_3917_;
}
v_resetjp_3917_:
{
lean_object* v___x_3921_; 
if (v_isShared_3919_ == 0)
{
lean_ctor_set_tag(v___x_3918_, 1);
v___x_3921_ = v___x_3918_;
goto v_reusejp_3920_;
}
else
{
lean_object* v_reuseFailAlloc_3922_; 
v_reuseFailAlloc_3922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3922_, 0, v_a_3916_);
v___x_3921_ = v_reuseFailAlloc_3922_;
goto v_reusejp_3920_;
}
v_reusejp_3920_:
{
v_val_3912_ = v___x_3921_;
goto v___jp_3911_;
}
}
}
else
{
lean_object* v_a_3924_; lean_object* v___x_3926_; uint8_t v_isShared_3927_; uint8_t v_isSharedCheck_3931_; 
v_a_3924_ = lean_ctor_get(v___x_3915_, 0);
v_isSharedCheck_3931_ = !lean_is_exclusive(v___x_3915_);
if (v_isSharedCheck_3931_ == 0)
{
v___x_3926_ = v___x_3915_;
v_isShared_3927_ = v_isSharedCheck_3931_;
goto v_resetjp_3925_;
}
else
{
lean_inc(v_a_3924_);
lean_dec(v___x_3915_);
v___x_3926_ = lean_box(0);
v_isShared_3927_ = v_isSharedCheck_3931_;
goto v_resetjp_3925_;
}
v_resetjp_3925_:
{
lean_object* v___x_3929_; 
if (v_isShared_3927_ == 0)
{
lean_ctor_set_tag(v___x_3926_, 0);
v___x_3929_ = v___x_3926_;
goto v_reusejp_3928_;
}
else
{
lean_object* v_reuseFailAlloc_3930_; 
v_reuseFailAlloc_3930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3930_, 0, v_a_3924_);
v___x_3929_ = v_reuseFailAlloc_3930_;
goto v_reusejp_3928_;
}
v_reusejp_3928_:
{
v_val_3912_ = v___x_3929_;
goto v___jp_3911_;
}
}
}
v___jp_3911_:
{
lean_object* v___x_3913_; lean_object* v___x_3914_; 
v___x_3913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3913_, 0, v_val_3912_);
v___x_3914_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3909_, v___x_3910_, v___x_3913_, v___f_3907_);
return v___x_3914_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg___boxed(lean_object* v_inst_3932_, lean_object* v_h_3933_, lean_object* v_connection_3934_, lean_object* v_config_3935_, lean_object* v_serverContext_3936_, lean_object* v_connectionContext_3937_, lean_object* v_wd_3938_, lean_object* v_handler_3939_, lean_object* v_a_3940_){
_start:
{
lean_object* v_res_3941_; 
v_res_3941_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(v_inst_3932_, v_h_3933_, v_connection_3934_, v_config_3935_, v_serverContext_3936_, v_connectionContext_3937_, v_wd_3938_, v_handler_3939_);
return v_res_3941_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run(lean_object* v_00_u03b1_3942_, lean_object* v_00_u03c3_3943_, lean_object* v_inst_3944_, lean_object* v_h_3945_, lean_object* v_connection_3946_, lean_object* v_config_3947_, lean_object* v_serverContext_3948_, lean_object* v_connectionContext_3949_, lean_object* v_wd_3950_, lean_object* v_handler_3951_){
_start:
{
lean_object* v___x_3953_; 
v___x_3953_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___redArg(v_inst_3944_, v_h_3945_, v_connection_3946_, v_config_3947_, v_serverContext_3948_, v_connectionContext_3949_, v_wd_3950_, v_handler_3951_);
return v___x_3953_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___boxed(lean_object* v_00_u03b1_3954_, lean_object* v_00_u03c3_3955_, lean_object* v_inst_3956_, lean_object* v_h_3957_, lean_object* v_connection_3958_, lean_object* v_config_3959_, lean_object* v_serverContext_3960_, lean_object* v_connectionContext_3961_, lean_object* v_wd_3962_, lean_object* v_handler_3963_, lean_object* v_a_3964_){
_start:
{
lean_object* v_res_3965_; 
v_res_3965_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run(v_00_u03b1_3954_, v_00_u03c3_3955_, v_inst_3956_, v_h_3957_, v_connection_3958_, v_config_3959_, v_serverContext_3960_, v_connectionContext_3961_, v_wd_3962_, v_handler_3963_);
return v_res_3965_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0(lean_object* v_x_3966_){
_start:
{
lean_object* v_fst_3967_; 
v_fst_3967_ = lean_ctor_get(v_x_3966_, 0);
lean_inc(v_fst_3967_);
return v_fst_3967_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0___boxed(lean_object* v_x_3968_){
_start:
{
lean_object* v_res_3969_; 
v_res_3969_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__0(v_x_3968_);
lean_dec_ref(v_x_3968_);
return v_res_3969_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1(lean_object* v_a_3970_, lean_object* v___x_3971_, lean_object* v_x_3972_){
_start:
{
lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; 
v___x_3974_ = l_Std_CancellationContext_cancel(v_a_3970_, v___x_3971_);
v___x_3975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3975_, 0, v___x_3974_);
v___x_3976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3976_, 0, v___x_3975_);
return v___x_3976_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1___boxed(lean_object* v_a_3977_, lean_object* v___x_3978_, lean_object* v_x_3979_, lean_object* v___y_3980_){
_start:
{
lean_object* v_res_3981_; 
v_res_3981_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1(v_a_3977_, v___x_3978_, v_x_3979_);
lean_dec(v_x_3979_);
return v_res_3981_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2(lean_object* v_inst_3982_, lean_object* v_inst_3983_, lean_object* v_connection_3984_, lean_object* v_config_3985_, lean_object* v_serverContext_3986_, lean_object* v_a_3987_, lean_object* v_handler_3988_, lean_object* v___f_3989_, lean_object* v_x_3990_){
_start:
{
if (lean_obj_tag(v_x_3990_) == 0)
{
lean_object* v_a_3992_; lean_object* v___x_3994_; uint8_t v_isShared_3995_; uint8_t v_isSharedCheck_4000_; 
lean_dec_ref(v___f_3989_);
lean_dec(v_handler_3988_);
lean_dec_ref(v_a_3987_);
lean_dec_ref(v_serverContext_3986_);
lean_dec_ref(v_config_3985_);
lean_dec_ref(v_connection_3984_);
lean_dec_ref(v_inst_3983_);
lean_dec_ref(v_inst_3982_);
v_a_3992_ = lean_ctor_get(v_x_3990_, 0);
v_isSharedCheck_4000_ = !lean_is_exclusive(v_x_3990_);
if (v_isSharedCheck_4000_ == 0)
{
v___x_3994_ = v_x_3990_;
v_isShared_3995_ = v_isSharedCheck_4000_;
goto v_resetjp_3993_;
}
else
{
lean_inc(v_a_3992_);
lean_dec(v_x_3990_);
v___x_3994_ = lean_box(0);
v_isShared_3995_ = v_isSharedCheck_4000_;
goto v_resetjp_3993_;
}
v_resetjp_3993_:
{
lean_object* v___x_3997_; 
if (v_isShared_3995_ == 0)
{
v___x_3997_ = v___x_3994_;
goto v_reusejp_3996_;
}
else
{
lean_object* v_reuseFailAlloc_3999_; 
v_reuseFailAlloc_3999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3999_, 0, v_a_3992_);
v___x_3997_ = v_reuseFailAlloc_3999_;
goto v_reusejp_3996_;
}
v_reusejp_3996_:
{
lean_object* v___x_3998_; 
v___x_3998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3998_, 0, v___x_3997_);
return v___x_3998_;
}
}
}
else
{
lean_object* v_a_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___f_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; uint8_t v___x_4007_; lean_object* v___x_4008_; lean_object* v___y_4010_; 
v_a_4001_ = lean_ctor_get(v_x_3990_, 0);
lean_inc(v_a_4001_);
lean_dec_ref_known(v_x_3990_, 1);
lean_inc_ref(v_a_3987_);
v___x_4002_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_run___boxed), 11, 10);
lean_closure_set(v___x_4002_, 0, lean_box(0));
lean_closure_set(v___x_4002_, 1, lean_box(0));
lean_closure_set(v___x_4002_, 2, v_inst_3982_);
lean_closure_set(v___x_4002_, 3, v_inst_3983_);
lean_closure_set(v___x_4002_, 4, v_connection_3984_);
lean_closure_set(v___x_4002_, 5, v_config_3985_);
lean_closure_set(v___x_4002_, 6, v_serverContext_3986_);
lean_closure_set(v___x_4002_, 7, v_a_3987_);
lean_closure_set(v___x_4002_, 8, v_a_4001_);
lean_closure_set(v___x_4002_, 9, v_handler_3988_);
v___x_4003_ = lean_box(2);
v___f_4004_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4004_, 0, v_a_3987_);
lean_closure_set(v___f_4004_, 1, v___x_4003_);
v___x_4005_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_4005_, 0, lean_box(0));
lean_closure_set(v___x_4005_, 1, lean_box(0));
lean_closure_set(v___x_4005_, 2, lean_box(0));
lean_closure_set(v___x_4005_, 3, v___f_3989_);
v___x_4006_ = lean_unsigned_to_nat(0u);
v___x_4007_ = 0;
v___x_4008_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___x_4002_, v___f_4004_, v___x_4006_, v___x_4007_);
if (lean_obj_tag(v___x_4008_) == 0)
{
lean_object* v_a_4012_; 
lean_dec_ref(v___x_4005_);
v_a_4012_ = lean_ctor_get(v___x_4008_, 0);
lean_inc(v_a_4012_);
lean_dec_ref_known(v___x_4008_, 1);
if (lean_obj_tag(v_a_4012_) == 0)
{
lean_object* v_a_4013_; lean_object* v___x_4015_; uint8_t v_isShared_4016_; uint8_t v_isSharedCheck_4020_; 
v_a_4013_ = lean_ctor_get(v_a_4012_, 0);
v_isSharedCheck_4020_ = !lean_is_exclusive(v_a_4012_);
if (v_isSharedCheck_4020_ == 0)
{
v___x_4015_ = v_a_4012_;
v_isShared_4016_ = v_isSharedCheck_4020_;
goto v_resetjp_4014_;
}
else
{
lean_inc(v_a_4013_);
lean_dec(v_a_4012_);
v___x_4015_ = lean_box(0);
v_isShared_4016_ = v_isSharedCheck_4020_;
goto v_resetjp_4014_;
}
v_resetjp_4014_:
{
lean_object* v___x_4018_; 
if (v_isShared_4016_ == 0)
{
v___x_4018_ = v___x_4015_;
goto v_reusejp_4017_;
}
else
{
lean_object* v_reuseFailAlloc_4019_; 
v_reuseFailAlloc_4019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4019_, 0, v_a_4013_);
v___x_4018_ = v_reuseFailAlloc_4019_;
goto v_reusejp_4017_;
}
v_reusejp_4017_:
{
v___y_4010_ = v___x_4018_;
goto v___jp_4009_;
}
}
}
else
{
lean_object* v_a_4021_; lean_object* v___x_4023_; uint8_t v_isShared_4024_; uint8_t v_isSharedCheck_4029_; 
v_a_4021_ = lean_ctor_get(v_a_4012_, 0);
v_isSharedCheck_4029_ = !lean_is_exclusive(v_a_4012_);
if (v_isSharedCheck_4029_ == 0)
{
v___x_4023_ = v_a_4012_;
v_isShared_4024_ = v_isSharedCheck_4029_;
goto v_resetjp_4022_;
}
else
{
lean_inc(v_a_4021_);
lean_dec(v_a_4012_);
v___x_4023_ = lean_box(0);
v_isShared_4024_ = v_isSharedCheck_4029_;
goto v_resetjp_4022_;
}
v_resetjp_4022_:
{
lean_object* v_fst_4025_; lean_object* v___x_4027_; 
v_fst_4025_ = lean_ctor_get(v_a_4021_, 0);
lean_inc(v_fst_4025_);
lean_dec(v_a_4021_);
if (v_isShared_4024_ == 0)
{
lean_ctor_set(v___x_4023_, 0, v_fst_4025_);
v___x_4027_ = v___x_4023_;
goto v_reusejp_4026_;
}
else
{
lean_object* v_reuseFailAlloc_4028_; 
v_reuseFailAlloc_4028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4028_, 0, v_fst_4025_);
v___x_4027_ = v_reuseFailAlloc_4028_;
goto v_reusejp_4026_;
}
v_reusejp_4026_:
{
v___y_4010_ = v___x_4027_;
goto v___jp_4009_;
}
}
}
}
else
{
lean_object* v_a_4030_; lean_object* v___x_4032_; uint8_t v_isShared_4033_; uint8_t v_isSharedCheck_4038_; 
v_a_4030_ = lean_ctor_get(v___x_4008_, 0);
v_isSharedCheck_4038_ = !lean_is_exclusive(v___x_4008_);
if (v_isSharedCheck_4038_ == 0)
{
v___x_4032_ = v___x_4008_;
v_isShared_4033_ = v_isSharedCheck_4038_;
goto v_resetjp_4031_;
}
else
{
lean_inc(v_a_4030_);
lean_dec(v___x_4008_);
v___x_4032_ = lean_box(0);
v_isShared_4033_ = v_isSharedCheck_4038_;
goto v_resetjp_4031_;
}
v_resetjp_4031_:
{
lean_object* v___x_4034_; lean_object* v___x_4036_; 
v___x_4034_ = lean_task_map(v___x_4005_, v_a_4030_, v___x_4006_, v___x_4007_);
if (v_isShared_4033_ == 0)
{
lean_ctor_set(v___x_4032_, 0, v___x_4034_);
v___x_4036_ = v___x_4032_;
goto v_reusejp_4035_;
}
else
{
lean_object* v_reuseFailAlloc_4037_; 
v_reuseFailAlloc_4037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4037_, 0, v___x_4034_);
v___x_4036_ = v_reuseFailAlloc_4037_;
goto v_reusejp_4035_;
}
v_reusejp_4035_:
{
return v___x_4036_;
}
}
}
v___jp_4009_:
{
lean_object* v___x_4011_; 
v___x_4011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4011_, 0, v___y_4010_);
return v___x_4011_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2___boxed(lean_object* v_inst_4039_, lean_object* v_inst_4040_, lean_object* v_connection_4041_, lean_object* v_config_4042_, lean_object* v_serverContext_4043_, lean_object* v_a_4044_, lean_object* v_handler_4045_, lean_object* v___f_4046_, lean_object* v_x_4047_, lean_object* v___y_4048_){
_start:
{
lean_object* v_res_4049_; 
v_res_4049_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2(v_inst_4039_, v_inst_4040_, v_connection_4041_, v_config_4042_, v_serverContext_4043_, v_a_4044_, v_handler_4045_, v___f_4046_, v_x_4047_);
return v_res_4049_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3(lean_object* v_inst_4050_, lean_object* v_inst_4051_, lean_object* v_connection_4052_, lean_object* v_config_4053_, lean_object* v_serverContext_4054_, lean_object* v_handler_4055_, lean_object* v___f_4056_, lean_object* v_x_4057_){
_start:
{
if (lean_obj_tag(v_x_4057_) == 0)
{
lean_object* v_a_4059_; lean_object* v___x_4061_; uint8_t v_isShared_4062_; uint8_t v_isSharedCheck_4067_; 
lean_dec_ref(v___f_4056_);
lean_dec(v_handler_4055_);
lean_dec_ref(v_serverContext_4054_);
lean_dec_ref(v_config_4053_);
lean_dec_ref(v_connection_4052_);
lean_dec_ref(v_inst_4051_);
lean_dec_ref(v_inst_4050_);
v_a_4059_ = lean_ctor_get(v_x_4057_, 0);
v_isSharedCheck_4067_ = !lean_is_exclusive(v_x_4057_);
if (v_isSharedCheck_4067_ == 0)
{
v___x_4061_ = v_x_4057_;
v_isShared_4062_ = v_isSharedCheck_4067_;
goto v_resetjp_4060_;
}
else
{
lean_inc(v_a_4059_);
lean_dec(v_x_4057_);
v___x_4061_ = lean_box(0);
v_isShared_4062_ = v_isSharedCheck_4067_;
goto v_resetjp_4060_;
}
v_resetjp_4060_:
{
lean_object* v___x_4064_; 
if (v_isShared_4062_ == 0)
{
v___x_4064_ = v___x_4061_;
goto v_reusejp_4063_;
}
else
{
lean_object* v_reuseFailAlloc_4066_; 
v_reuseFailAlloc_4066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4066_, 0, v_a_4059_);
v___x_4064_ = v_reuseFailAlloc_4066_;
goto v_reusejp_4063_;
}
v_reusejp_4063_:
{
lean_object* v___x_4065_; 
v___x_4065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4065_, 0, v___x_4064_);
return v___x_4065_;
}
}
}
else
{
lean_object* v_a_4068_; lean_object* v___x_4070_; uint8_t v_isShared_4071_; uint8_t v_isSharedCheck_4088_; 
v_a_4068_ = lean_ctor_get(v_x_4057_, 0);
v_isSharedCheck_4088_ = !lean_is_exclusive(v_x_4057_);
if (v_isSharedCheck_4088_ == 0)
{
v___x_4070_ = v_x_4057_;
v_isShared_4071_ = v_isSharedCheck_4088_;
goto v_resetjp_4069_;
}
else
{
lean_inc(v_a_4068_);
lean_dec(v_x_4057_);
v___x_4070_ = lean_box(0);
v_isShared_4071_ = v_isSharedCheck_4088_;
goto v_resetjp_4069_;
}
v_resetjp_4069_:
{
lean_object* v___f_4072_; lean_object* v___x_4073_; uint8_t v___x_4074_; lean_object* v_val_4076_; lean_object* v___x_4079_; 
lean_inc(v_a_4068_);
v___f_4072_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__2___boxed), 10, 8);
lean_closure_set(v___f_4072_, 0, v_inst_4050_);
lean_closure_set(v___f_4072_, 1, v_inst_4051_);
lean_closure_set(v___f_4072_, 2, v_connection_4052_);
lean_closure_set(v___f_4072_, 3, v_config_4053_);
lean_closure_set(v___f_4072_, 4, v_serverContext_4054_);
lean_closure_set(v___f_4072_, 5, v_a_4068_);
lean_closure_set(v___f_4072_, 6, v_handler_4055_);
lean_closure_set(v___f_4072_, 7, v___f_4056_);
v___x_4073_ = lean_unsigned_to_nat(0u);
v___x_4074_ = 0;
v___x_4079_ = l_Std_Async_Watchdog_new(v_a_4068_);
if (lean_obj_tag(v___x_4079_) == 0)
{
lean_object* v_a_4080_; lean_object* v___x_4082_; 
v_a_4080_ = lean_ctor_get(v___x_4079_, 0);
lean_inc(v_a_4080_);
lean_dec_ref_known(v___x_4079_, 1);
if (v_isShared_4071_ == 0)
{
lean_ctor_set(v___x_4070_, 0, v_a_4080_);
v___x_4082_ = v___x_4070_;
goto v_reusejp_4081_;
}
else
{
lean_object* v_reuseFailAlloc_4083_; 
v_reuseFailAlloc_4083_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4083_, 0, v_a_4080_);
v___x_4082_ = v_reuseFailAlloc_4083_;
goto v_reusejp_4081_;
}
v_reusejp_4081_:
{
v_val_4076_ = v___x_4082_;
goto v___jp_4075_;
}
}
else
{
lean_object* v_a_4084_; lean_object* v___x_4086_; 
v_a_4084_ = lean_ctor_get(v___x_4079_, 0);
lean_inc(v_a_4084_);
lean_dec_ref_known(v___x_4079_, 1);
if (v_isShared_4071_ == 0)
{
lean_ctor_set_tag(v___x_4070_, 0);
lean_ctor_set(v___x_4070_, 0, v_a_4084_);
v___x_4086_ = v___x_4070_;
goto v_reusejp_4085_;
}
else
{
lean_object* v_reuseFailAlloc_4087_; 
v_reuseFailAlloc_4087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4087_, 0, v_a_4084_);
v___x_4086_ = v_reuseFailAlloc_4087_;
goto v_reusejp_4085_;
}
v_reusejp_4085_:
{
v_val_4076_ = v___x_4086_;
goto v___jp_4075_;
}
}
v___jp_4075_:
{
lean_object* v___x_4077_; lean_object* v___x_4078_; 
v___x_4077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4077_, 0, v_val_4076_);
v___x_4078_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4073_, v___x_4074_, v___x_4077_, v___f_4072_);
return v___x_4078_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3___boxed(lean_object* v_inst_4089_, lean_object* v_inst_4090_, lean_object* v_connection_4091_, lean_object* v_config_4092_, lean_object* v_serverContext_4093_, lean_object* v_handler_4094_, lean_object* v___f_4095_, lean_object* v_x_4096_, lean_object* v___y_4097_){
_start:
{
lean_object* v_res_4098_; 
v_res_4098_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3(v_inst_4089_, v_inst_4090_, v_connection_4091_, v_config_4092_, v_serverContext_4093_, v_handler_4094_, v___f_4095_, v_x_4096_);
return v_res_4098_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(lean_object* v_inst_4100_, lean_object* v_inst_4101_, lean_object* v_connection_4102_, lean_object* v_config_4103_, lean_object* v_serverContext_4104_, lean_object* v_handler_4105_){
_start:
{
lean_object* v___f_4107_; lean_object* v___f_4108_; lean_object* v___x_4109_; uint8_t v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4114_; 
v___f_4107_ = ((lean_object*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___closed__0));
lean_inc_ref(v_serverContext_4104_);
v___f_4108_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___lam__3___boxed), 9, 7);
lean_closure_set(v___f_4108_, 0, v_inst_4100_);
lean_closure_set(v___f_4108_, 1, v_inst_4101_);
lean_closure_set(v___f_4108_, 2, v_connection_4102_);
lean_closure_set(v___f_4108_, 3, v_config_4103_);
lean_closure_set(v___f_4108_, 4, v_serverContext_4104_);
lean_closure_set(v___f_4108_, 5, v_handler_4105_);
lean_closure_set(v___f_4108_, 6, v___f_4107_);
v___x_4109_ = lean_unsigned_to_nat(0u);
v___x_4110_ = 0;
v___x_4111_ = l_Std_CancellationContext_fork(v_serverContext_4104_);
v___x_4112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4112_, 0, v___x_4111_);
v___x_4113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4113_, 0, v___x_4112_);
v___x_4114_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4109_, v___x_4110_, v___x_4113_, v___f_4108_);
return v___x_4114_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg___boxed(lean_object* v_inst_4115_, lean_object* v_inst_4116_, lean_object* v_connection_4117_, lean_object* v_config_4118_, lean_object* v_serverContext_4119_, lean_object* v_handler_4120_, lean_object* v_a_4121_){
_start:
{
lean_object* v_res_4122_; 
v_res_4122_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(v_inst_4115_, v_inst_4116_, v_connection_4117_, v_config_4118_, v_serverContext_4119_, v_handler_4120_);
return v_res_4122_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle(lean_object* v_00_u03b1_4123_, lean_object* v_00_u03c3_4124_, lean_object* v_inst_4125_, lean_object* v_inst_4126_, lean_object* v_connection_4127_, lean_object* v_config_4128_, lean_object* v_serverContext_4129_, lean_object* v_handler_4130_){
_start:
{
lean_object* v___x_4132_; 
v___x_4132_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(v_inst_4125_, v_inst_4126_, v_connection_4127_, v_config_4128_, v_serverContext_4129_, v_handler_4130_);
return v___x_4132_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___boxed(lean_object* v_00_u03b1_4133_, lean_object* v_00_u03c3_4134_, lean_object* v_inst_4135_, lean_object* v_inst_4136_, lean_object* v_connection_4137_, lean_object* v_config_4138_, lean_object* v_serverContext_4139_, lean_object* v_handler_4140_, lean_object* v_a_4141_){
_start:
{
lean_object* v_res_4142_; 
v_res_4142_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle(v_00_u03b1_4133_, v_00_u03c3_4134_, v_inst_4135_, v_inst_4136_, v_connection_4137_, v_config_4138_, v_serverContext_4139_, v_handler_4140_);
return v_res_4142_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4145_; lean_object* v___x_4146_; 
v___x_4145_ = lean_unsigned_to_nat(4096u);
v___x_4146_ = lean_mk_empty_byte_array(v___x_4145_);
return v___x_4146_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4147_; lean_object* v___x_4148_; 
v___x_4147_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__1);
v___x_4148_ = l_ByteArray_mkIterator(v___x_4147_);
return v___x_4148_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_4154_; uint8_t v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; 
v___x_4154_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__3));
v___x_4155_ = 0;
v___x_4156_ = lean_unsigned_to_nat(0u);
v___x_4157_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__2);
v___x_4158_ = lean_box(1);
v___x_4159_ = lean_alloc_ctor(0, 6, 2);
lean_ctor_set(v___x_4159_, 0, v___x_4158_);
lean_ctor_set(v___x_4159_, 1, v___x_4157_);
lean_ctor_set(v___x_4159_, 2, v___x_4156_);
lean_ctor_set(v___x_4159_, 3, v___x_4156_);
lean_ctor_set(v___x_4159_, 4, v___x_4156_);
lean_ctor_set(v___x_4159_, 5, v___x_4154_);
lean_ctor_set_uint8(v___x_4159_, sizeof(void*)*6, v___x_4155_);
lean_ctor_set_uint8(v___x_4159_, sizeof(void*)*6 + 1, v___x_4155_);
return v___x_4159_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_4165_; lean_object* v___x_4166_; uint8_t v___x_4167_; uint8_t v___x_4168_; lean_object* v___x_4169_; 
v___x_4165_ = l_Std_Http_Headers_empty;
v___x_4166_ = lean_box(3);
v___x_4167_ = 1;
v___x_4168_ = 8;
v___x_4169_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_4169_, 0, v___x_4166_);
lean_ctor_set(v___x_4169_, 1, v___x_4165_);
lean_ctor_set_uint8(v___x_4169_, sizeof(void*)*2, v___x_4168_);
lean_ctor_set_uint8(v___x_4169_, sizeof(void*)*2 + 1, v___x_4167_);
return v___x_4169_;
}
}
static lean_object* _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_4177_; uint8_t v___x_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; 
v___x_4177_ = l_Std_Http_Headers_empty;
v___x_4178_ = 1;
v___x_4179_ = lean_box(4);
v___x_4180_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_4180_, 0, v___x_4179_);
lean_ctor_set(v___x_4180_, 1, v___x_4177_);
lean_ctor_set_uint8(v___x_4180_, sizeof(void*)*2, v___x_4178_);
return v___x_4180_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0(lean_object* v_config_4181_, lean_object* v_client_4182_, lean_object* v_extensions_4183_, lean_object* v_inst_4184_, lean_object* v_inst_4185_, lean_object* v_handler_4186_, lean_object* v_x_4187_){
_start:
{
if (lean_obj_tag(v_x_4187_) == 0)
{
lean_object* v_a_4189_; lean_object* v___x_4191_; uint8_t v_isShared_4192_; uint8_t v_isSharedCheck_4197_; 
lean_dec(v_handler_4186_);
lean_dec_ref(v_inst_4185_);
lean_dec_ref(v_inst_4184_);
lean_dec(v_extensions_4183_);
lean_dec(v_client_4182_);
lean_dec_ref(v_config_4181_);
v_a_4189_ = lean_ctor_get(v_x_4187_, 0);
v_isSharedCheck_4197_ = !lean_is_exclusive(v_x_4187_);
if (v_isSharedCheck_4197_ == 0)
{
v___x_4191_ = v_x_4187_;
v_isShared_4192_ = v_isSharedCheck_4197_;
goto v_resetjp_4190_;
}
else
{
lean_inc(v_a_4189_);
lean_dec(v_x_4187_);
v___x_4191_ = lean_box(0);
v_isShared_4192_ = v_isSharedCheck_4197_;
goto v_resetjp_4190_;
}
v_resetjp_4190_:
{
lean_object* v___x_4194_; 
if (v_isShared_4192_ == 0)
{
v___x_4194_ = v___x_4191_;
goto v_reusejp_4193_;
}
else
{
lean_object* v_reuseFailAlloc_4196_; 
v_reuseFailAlloc_4196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4196_, 0, v_a_4189_);
v___x_4194_ = v_reuseFailAlloc_4196_;
goto v_reusejp_4193_;
}
v_reusejp_4193_:
{
lean_object* v___x_4195_; 
v___x_4195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4195_, 0, v___x_4194_);
return v___x_4195_;
}
}
}
else
{
lean_object* v_a_4198_; lean_object* v___x_4199_; uint8_t v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; uint8_t v_enableKeepAlive_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; 
v_a_4198_ = lean_ctor_get(v_x_4187_, 0);
lean_inc(v_a_4198_);
lean_dec_ref_known(v_x_4187_, 1);
v___x_4199_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__0));
v___x_4200_ = 0;
v___x_4201_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__4);
v___x_4202_ = l_Std_Http_Config_toH1Config(v_config_4181_);
v_enableKeepAlive_4203_ = lean_ctor_get_uint8(v___x_4202_, sizeof(void*)*22);
v___x_4204_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__7);
v___x_4205_ = ((lean_object*)(l_Std_Http_Server_serveConnection___redArg___lam__0___closed__8));
v___x_4206_ = lean_obj_once(&l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9, &l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9_once, _init_l_Std_Http_Server_serveConnection___redArg___lam__0___closed__9);
v___x_4207_ = lean_box(0);
v___x_4208_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_4208_, 0, v___x_4201_);
lean_ctor_set(v___x_4208_, 1, v___x_4205_);
lean_ctor_set(v___x_4208_, 2, v___x_4202_);
lean_ctor_set(v___x_4208_, 3, v___x_4204_);
lean_ctor_set(v___x_4208_, 4, v___x_4206_);
lean_ctor_set(v___x_4208_, 5, v___x_4199_);
lean_ctor_set(v___x_4208_, 6, v___x_4207_);
lean_ctor_set(v___x_4208_, 7, v___x_4207_);
lean_ctor_set_uint8(v___x_4208_, sizeof(void*)*8, v_enableKeepAlive_4203_);
lean_ctor_set_uint8(v___x_4208_, sizeof(void*)*8 + 1, v___x_4200_);
v___x_4209_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4209_, 0, v_client_4182_);
lean_ctor_set(v___x_4209_, 1, v___x_4208_);
lean_ctor_set(v___x_4209_, 2, v_extensions_4183_);
v___x_4210_ = l___private_Std_Http_Server_Connection_0__Std_Http_Server_Connection_handle___redArg(v_inst_4184_, v_inst_4185_, v___x_4209_, v_config_4181_, v_a_4198_, v_handler_4186_);
return v___x_4210_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___lam__0___boxed(lean_object* v_config_4211_, lean_object* v_client_4212_, lean_object* v_extensions_4213_, lean_object* v_inst_4214_, lean_object* v_inst_4215_, lean_object* v_handler_4216_, lean_object* v_x_4217_, lean_object* v___y_4218_){
_start:
{
lean_object* v_res_4219_; 
v_res_4219_ = l_Std_Http_Server_serveConnection___redArg___lam__0(v_config_4211_, v_client_4212_, v_extensions_4213_, v_inst_4214_, v_inst_4215_, v_handler_4216_, v_x_4217_);
return v_res_4219_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg(lean_object* v_inst_4220_, lean_object* v_inst_4221_, lean_object* v_client_4222_, lean_object* v_handler_4223_, lean_object* v_config_4224_, lean_object* v_extensions_4225_, lean_object* v_a_4226_){
_start:
{
lean_object* v___f_4228_; lean_object* v___x_4229_; uint8_t v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; 
v___f_4228_ = lean_alloc_closure((void*)(l_Std_Http_Server_serveConnection___redArg___lam__0___boxed), 8, 6);
lean_closure_set(v___f_4228_, 0, v_config_4224_);
lean_closure_set(v___f_4228_, 1, v_client_4222_);
lean_closure_set(v___f_4228_, 2, v_extensions_4225_);
lean_closure_set(v___f_4228_, 3, v_inst_4220_);
lean_closure_set(v___f_4228_, 4, v_inst_4221_);
lean_closure_set(v___f_4228_, 5, v_handler_4223_);
v___x_4229_ = lean_unsigned_to_nat(0u);
v___x_4230_ = 0;
lean_inc_ref(v_a_4226_);
v___x_4231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4231_, 0, v_a_4226_);
v___x_4232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4232_, 0, v___x_4231_);
v___x_4233_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4229_, v___x_4230_, v___x_4232_, v___f_4228_);
return v___x_4233_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___redArg___boxed(lean_object* v_inst_4234_, lean_object* v_inst_4235_, lean_object* v_client_4236_, lean_object* v_handler_4237_, lean_object* v_config_4238_, lean_object* v_extensions_4239_, lean_object* v_a_4240_, lean_object* v_a_4241_){
_start:
{
lean_object* v_res_4242_; 
v_res_4242_ = l_Std_Http_Server_serveConnection___redArg(v_inst_4234_, v_inst_4235_, v_client_4236_, v_handler_4237_, v_config_4238_, v_extensions_4239_, v_a_4240_);
lean_dec_ref(v_a_4240_);
return v_res_4242_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection(lean_object* v_t_4243_, lean_object* v_00_u03c3_4244_, lean_object* v_inst_4245_, lean_object* v_inst_4246_, lean_object* v_client_4247_, lean_object* v_handler_4248_, lean_object* v_config_4249_, lean_object* v_extensions_4250_, lean_object* v_a_4251_){
_start:
{
lean_object* v___x_4253_; 
v___x_4253_ = l_Std_Http_Server_serveConnection___redArg(v_inst_4245_, v_inst_4246_, v_client_4247_, v_handler_4248_, v_config_4249_, v_extensions_4250_, v_a_4251_);
return v___x_4253_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_serveConnection___boxed(lean_object* v_t_4254_, lean_object* v_00_u03c3_4255_, lean_object* v_inst_4256_, lean_object* v_inst_4257_, lean_object* v_client_4258_, lean_object* v_handler_4259_, lean_object* v_config_4260_, lean_object* v_extensions_4261_, lean_object* v_a_4262_, lean_object* v_a_4263_){
_start:
{
lean_object* v_res_4264_; 
v_res_4264_ = l_Std_Http_Server_serveConnection(v_t_4254_, v_00_u03c3_4255_, v_inst_4256_, v_inst_4257_, v_client_4258_, v_handler_4259_, v_config_4260_, v_extensions_4261_, v_a_4262_);
lean_dec_ref(v_a_4262_);
return v_res_4264_;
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
