// Lean compiler output
// Module: Std.Http.Transport.Outbox
// Imports: public import Std.Http.Transport public import Std.Async.Watchdog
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Std_instBEqCancellationReason_beq(lean_object*, lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_CancellationToken_getCancellationReason(lean_object*);
uint8_t lean_io_get_task_state(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_CancellationToken_selector(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Std_Async_Selectable_one___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
uint8_t l_Std_Async_Watchdog_hasFired(lean_object*);
lean_object* lean_io_promise_new();
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* l_Std_CancellationContext_cancel(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Std_Async_Watchdog_arm(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_array_mk(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t l_Std_Async_Watchdog_disarm(lean_object*);
lean_object* l_Std_CancellationContext_new();
lean_object* l_Std_Async_Watchdog_new(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new___boxed(lean_object*);
static const lean_ctor_object l_Std_Http_Internal_Outbox_new___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_Internal_Outbox_new___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_new___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0(lean_object*, lean_object*);
static const lean_array_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Internal_Outbox_send___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Internal_Outbox_send___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_send___redArg___closed__0_value;
static const lean_ctor_object l_Std_Http_Internal_Outbox_send___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l_Std_Http_Internal_Outbox_send___redArg___closed__0_value)}};
static const lean_object* l_Std_Http_Internal_Outbox_send___redArg___closed__1 = (const lean_object*)&l_Std_Http_Internal_Outbox_send___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_writing___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_writing___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_writing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_writing___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "no write completed within "};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__0 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__0_value;
static const lean_string_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " ms"};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__1 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___closed__0 = (const lean_object*)&l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__0 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__1 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__2 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__2_value;
static const lean_ctor_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__2_value)}};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__3 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__3_value;
static const lean_ctor_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__3_value)}};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__4 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__4_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___closed__0 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__0 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__0_value;
static const lean_closure_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__1 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___closed__0_value)}};
static const lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__0_value;
static const lean_closure_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__1 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__0_value;
static const lean_closure_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__1 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_failed___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_failed___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_failed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_failed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Internal_Outbox_awaitWritten___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitWritten___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__1 = (const lean_object*)&l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new(){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = l_Std_CancellationContext_new();
lean_inc_ref(v___x_2_);
v___x_3_ = l_Std_Async_Watchdog_new(v___x_2_);
if (lean_obj_tag(v___x_3_) == 0)
{
lean_object* v_a_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_13_; 
v_a_4_ = lean_ctor_get(v___x_3_, 0);
v_isSharedCheck_13_ = !lean_is_exclusive(v___x_3_);
if (v_isSharedCheck_13_ == 0)
{
v___x_6_ = v___x_3_;
v_isShared_7_ = v_isSharedCheck_13_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_a_4_);
lean_dec(v___x_3_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_13_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
uint8_t v___x_8_; lean_object* v___x_9_; lean_object* v___x_11_; 
v___x_8_ = 0;
v___x_9_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_9_, 0, v___x_2_);
lean_ctor_set(v___x_9_, 1, v_a_4_);
lean_ctor_set_uint8(v___x_9_, sizeof(void*)*2, v___x_8_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 0, v___x_9_);
v___x_11_ = v___x_6_;
goto v_reusejp_10_;
}
else
{
lean_object* v_reuseFailAlloc_12_; 
v_reuseFailAlloc_12_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_12_, 0, v___x_9_);
v___x_11_ = v_reuseFailAlloc_12_;
goto v_reusejp_10_;
}
v_reusejp_10_:
{
return v___x_11_;
}
}
}
else
{
lean_object* v_a_14_; lean_object* v___x_16_; uint8_t v_isShared_17_; uint8_t v_isSharedCheck_21_; 
lean_dec_ref(v___x_2_);
v_a_14_ = lean_ctor_get(v___x_3_, 0);
v_isSharedCheck_21_ = !lean_is_exclusive(v___x_3_);
if (v_isSharedCheck_21_ == 0)
{
v___x_16_ = v___x_3_;
v_isShared_17_ = v_isSharedCheck_21_;
goto v_resetjp_15_;
}
else
{
lean_inc(v_a_14_);
lean_dec(v___x_3_);
v___x_16_ = lean_box(0);
v_isShared_17_ = v_isSharedCheck_21_;
goto v_resetjp_15_;
}
v_resetjp_15_:
{
lean_object* v___x_19_; 
if (v_isShared_17_ == 0)
{
v___x_19_ = v___x_16_;
goto v_reusejp_18_;
}
else
{
lean_object* v_reuseFailAlloc_20_; 
v_reuseFailAlloc_20_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_20_, 0, v_a_14_);
v___x_19_ = v_reuseFailAlloc_20_;
goto v_reusejp_18_;
}
v_reusejp_18_:
{
return v___x_19_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new___boxed(lean_object* v_a_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg(lean_object* v_socket_29_, lean_object* v_writeTimeout_30_){
_start:
{
lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_32_ = ((lean_object*)(l_Std_Http_Internal_Outbox_new___redArg___closed__0));
v___x_33_ = lean_st_mk_ref(v___x_32_);
v___x_34_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
if (lean_obj_tag(v___x_34_) == 0)
{
lean_object* v_a_35_; lean_object* v___x_37_; uint8_t v_isShared_38_; uint8_t v_isSharedCheck_44_; 
v_a_35_ = lean_ctor_get(v___x_34_, 0);
v_isSharedCheck_44_ = !lean_is_exclusive(v___x_34_);
if (v_isSharedCheck_44_ == 0)
{
v___x_37_ = v___x_34_;
v_isShared_38_ = v_isSharedCheck_44_;
goto v_resetjp_36_;
}
else
{
lean_inc(v_a_35_);
lean_dec(v___x_34_);
v___x_37_ = lean_box(0);
v_isShared_38_ = v_isSharedCheck_44_;
goto v_resetjp_36_;
}
v_resetjp_36_:
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_42_; 
v___x_39_ = lean_st_mk_ref(v_a_35_);
v___x_40_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_40_, 0, v_socket_29_);
lean_ctor_set(v___x_40_, 1, v_writeTimeout_30_);
lean_ctor_set(v___x_40_, 2, v___x_33_);
lean_ctor_set(v___x_40_, 3, v___x_39_);
if (v_isShared_38_ == 0)
{
lean_ctor_set(v___x_37_, 0, v___x_40_);
v___x_42_ = v___x_37_;
goto v_reusejp_41_;
}
else
{
lean_object* v_reuseFailAlloc_43_; 
v_reuseFailAlloc_43_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_43_, 0, v___x_40_);
v___x_42_ = v_reuseFailAlloc_43_;
goto v_reusejp_41_;
}
v_reusejp_41_:
{
return v___x_42_;
}
}
}
else
{
lean_object* v_a_45_; lean_object* v___x_47_; uint8_t v_isShared_48_; uint8_t v_isSharedCheck_52_; 
lean_dec(v___x_33_);
lean_dec(v_writeTimeout_30_);
lean_dec(v_socket_29_);
v_a_45_ = lean_ctor_get(v___x_34_, 0);
v_isSharedCheck_52_ = !lean_is_exclusive(v___x_34_);
if (v_isSharedCheck_52_ == 0)
{
v___x_47_ = v___x_34_;
v_isShared_48_ = v_isSharedCheck_52_;
goto v_resetjp_46_;
}
else
{
lean_inc(v_a_45_);
lean_dec(v___x_34_);
v___x_47_ = lean_box(0);
v_isShared_48_ = v_isSharedCheck_52_;
goto v_resetjp_46_;
}
v_resetjp_46_:
{
lean_object* v___x_50_; 
if (v_isShared_48_ == 0)
{
v___x_50_ = v___x_47_;
goto v_reusejp_49_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v_a_45_);
v___x_50_ = v_reuseFailAlloc_51_;
goto v_reusejp_49_;
}
v_reusejp_49_:
{
return v___x_50_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg___boxed(lean_object* v_socket_53_, lean_object* v_writeTimeout_54_, lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_Std_Http_Internal_Outbox_new___redArg(v_socket_53_, v_writeTimeout_54_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new(lean_object* v_00_u03b1_57_, lean_object* v_socket_58_, lean_object* v_writeTimeout_59_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Std_Http_Internal_Outbox_new___redArg(v_socket_58_, v_writeTimeout_59_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___boxed(lean_object* v_00_u03b1_62_, lean_object* v_socket_63_, lean_object* v_writeTimeout_64_, lean_object* v_a_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Std_Http_Internal_Outbox_new(v_00_u03b1_62_, v_socket_63_, v_writeTimeout_64_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___redArg(lean_object* v_outbox_67_){
_start:
{
lean_object* v_timer_69_; lean_object* v___x_70_; lean_object* v_ctx_71_; lean_object* v_watchdog_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_83_; 
v_timer_69_ = lean_ctor_get(v_outbox_67_, 3);
v___x_70_ = lean_st_ref_take(v_timer_69_);
v_ctx_71_ = lean_ctor_get(v___x_70_, 0);
v_watchdog_72_ = lean_ctor_get(v___x_70_, 1);
v_isSharedCheck_83_ = !lean_is_exclusive(v___x_70_);
if (v_isSharedCheck_83_ == 0)
{
v___x_74_ = v___x_70_;
v_isShared_75_ = v_isSharedCheck_83_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_watchdog_72_);
lean_inc(v_ctx_71_);
lean_dec(v___x_70_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_83_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
uint8_t v___x_76_; lean_object* v___x_78_; 
v___x_76_ = 1;
lean_inc_ref(v_ctx_71_);
if (v_isShared_75_ == 0)
{
v___x_78_ = v___x_74_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v_ctx_71_);
lean_ctor_set(v_reuseFailAlloc_82_, 1, v_watchdog_72_);
v___x_78_ = v_reuseFailAlloc_82_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
lean_ctor_set_uint8(v___x_78_, sizeof(void*)*2, v___x_76_);
v___x_79_ = lean_st_ref_put(v_timer_69_, v___x_78_);
v___x_80_ = lean_box(2);
v___x_81_ = l_Std_CancellationContext_cancel(v_ctx_71_, v___x_80_);
return v___x_81_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___redArg___boxed(lean_object* v_outbox_84_, lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l_Std_Http_Internal_Outbox_stop___redArg(v_outbox_84_);
lean_dec_ref(v_outbox_84_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop(lean_object* v_00_u03b1_87_, lean_object* v_outbox_88_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l_Std_Http_Internal_Outbox_stop___redArg(v_outbox_88_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___boxed(lean_object* v_00_u03b1_91_, lean_object* v_outbox_92_, lean_object* v_a_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_Std_Http_Internal_Outbox_stop(v_00_u03b1_91_, v_outbox_92_);
lean_dec_ref(v_outbox_92_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(lean_object* v_outbox_95_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
if (lean_obj_tag(v___x_97_) == 0)
{
lean_object* v_a_98_; lean_object* v_timer_99_; lean_object* v___x_100_; uint8_t v_fst_102_; lean_object* v_snd_103_; uint8_t v_stopped_109_; 
v_a_98_ = lean_ctor_get(v___x_97_, 0);
lean_inc(v_a_98_);
lean_dec_ref_known(v___x_97_, 1);
v_timer_99_ = lean_ctor_get(v_outbox_95_, 3);
v___x_100_ = lean_st_ref_take(v_timer_99_);
v_stopped_109_ = lean_ctor_get_uint8(v___x_100_, sizeof(void*)*2);
if (v_stopped_109_ == 0)
{
uint8_t v___x_110_; 
lean_dec(v___x_100_);
v___x_110_ = 1;
lean_inc(v_a_98_);
v_fst_102_ = v___x_110_;
v_snd_103_ = v_a_98_;
goto v___jp_101_;
}
else
{
uint8_t v___x_111_; 
v___x_111_ = 0;
v_fst_102_ = v___x_111_;
v_snd_103_ = v___x_100_;
goto v___jp_101_;
}
v___jp_101_:
{
lean_object* v___x_104_; 
v___x_104_ = lean_st_ref_put(v_timer_99_, v_snd_103_);
if (v_fst_102_ == 0)
{
lean_object* v_ctx_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v_ctx_105_ = lean_ctor_get(v_a_98_, 0);
lean_inc_ref(v_ctx_105_);
lean_dec(v_a_98_);
v___x_106_ = lean_box(2);
v___x_107_ = l_Std_CancellationContext_cancel(v_ctx_105_, v___x_106_);
return v___x_107_;
}
else
{
lean_object* v___x_108_; 
lean_dec(v_a_98_);
v___x_108_ = lean_box(0);
return v___x_108_;
}
}
}
else
{
lean_object* v___x_112_; 
lean_dec_ref_known(v___x_97_, 1);
v___x_112_ = lean_box(0);
return v___x_112_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg___boxed(lean_object* v_outbox_113_, lean_object* v_a_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(v_outbox_113_);
lean_dec_ref(v_outbox_113_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew(lean_object* v_00_u03b1_116_, lean_object* v_outbox_117_){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(v_outbox_117_);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___boxed(lean_object* v_00_u03b1_120_, lean_object* v_outbox_121_, lean_object* v_a_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew(v_00_u03b1_120_, v_outbox_121_);
lean_dec_ref(v_outbox_121_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(lean_object* v_as_124_, size_t v_i_125_, size_t v_stop_126_, lean_object* v_b_127_){
_start:
{
uint8_t v___x_128_; 
v___x_128_ = lean_usize_dec_eq(v_i_125_, v_stop_126_);
if (v___x_128_ == 0)
{
size_t v___x_129_; size_t v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_129_ = ((size_t)1ULL);
v___x_130_ = lean_usize_sub(v_i_125_, v___x_129_);
v___x_131_ = lean_array_uget_borrowed(v_as_124_, v___x_130_);
v___x_132_ = l_Array_append___redArg(v_b_127_, v___x_131_);
v_i_125_ = v___x_130_;
v_b_127_ = v___x_132_;
goto _start;
}
else
{
return v_b_127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0___boxed(lean_object* v_as_134_, lean_object* v_i_135_, lean_object* v_stop_136_, lean_object* v_b_137_){
_start:
{
size_t v_i_boxed_138_; size_t v_stop_boxed_139_; lean_object* v_res_140_; 
v_i_boxed_138_ = lean_unbox_usize(v_i_135_);
lean_dec(v_i_135_);
v_stop_boxed_139_ = lean_unbox_usize(v_stop_136_);
lean_dec(v_stop_136_);
v_res_140_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(v_as_134_, v_i_boxed_138_, v_stop_boxed_139_, v_b_137_);
lean_dec_ref(v_as_134_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0(lean_object* v_init_141_, lean_object* v_l_142_){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v___x_143_ = lean_array_mk(v_l_142_);
v___x_144_ = lean_array_get_size(v___x_143_);
v___x_145_ = lean_unsigned_to_nat(0u);
v___x_146_ = lean_nat_dec_lt(v___x_145_, v___x_144_);
if (v___x_146_ == 0)
{
lean_dec_ref(v___x_143_);
return v_init_141_;
}
else
{
size_t v___x_147_; size_t v___x_148_; lean_object* v___x_149_; 
v___x_147_ = lean_usize_of_nat(v___x_144_);
v___x_148_ = ((size_t)0ULL);
v___x_149_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(v___x_143_, v___x_147_, v___x_148_, v_init_141_);
lean_dec_ref(v___x_143_);
return v___x_149_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued(lean_object* v_x_152_){
_start:
{
lean_object* v_batches_154_; 
if (lean_obj_tag(v_x_152_) == 1)
{
lean_object* v_tail_157_; 
v_tail_157_ = lean_ctor_get(v_x_152_, 1);
if (lean_obj_tag(v_tail_157_) == 0)
{
lean_object* v_head_158_; 
v_head_158_ = lean_ctor_get(v_x_152_, 0);
lean_inc(v_head_158_);
lean_dec_ref_known(v_x_152_, 2);
return v_head_158_;
}
else
{
v_batches_154_ = v_x_152_;
goto v___jp_153_;
}
}
else
{
v_batches_154_ = v_x_152_;
goto v___jp_153_;
}
v___jp_153_:
{
lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_155_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_156_ = l_List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0(v___x_155_, v_batches_154_);
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0(lean_object* v_timer_159_, lean_object* v_writeTimeout_160_, lean_object* v_inst_161_, lean_object* v_outbox_162_, lean_object* v_state_163_, lean_object* v_result_164_){
_start:
{
lean_object* v___y_167_; lean_object* v_fst_178_; lean_object* v_snd_179_; lean_object* v___x_241_; lean_object* v_watchdog_242_; uint8_t v___x_243_; 
v___x_241_ = lean_st_ref_get(v_timer_159_);
v_watchdog_242_ = lean_ctor_get(v___x_241_, 1);
lean_inc_ref(v_watchdog_242_);
lean_dec(v___x_241_);
v___x_243_ = l_Std_Async_Watchdog_disarm(v_watchdog_242_);
if (v___x_243_ == 0)
{
goto v___jp_187_;
}
else
{
lean_object* v___x_244_; 
v___x_244_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(v_outbox_162_);
goto v___jp_187_;
}
v___jp_166_:
{
lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_168_ = lean_array_get_size(v___y_167_);
v___x_169_ = lean_unsigned_to_nat(0u);
v___x_170_ = lean_nat_dec_eq(v___x_168_, v___x_169_);
if (v___x_170_ == 0)
{
lean_object* v___x_171_; lean_object* v_watchdog_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_171_ = lean_st_ref_get(v_timer_159_);
v_watchdog_172_ = lean_ctor_get(v___x_171_, 1);
lean_inc_ref(v_watchdog_172_);
lean_dec(v___x_171_);
v___x_173_ = lean_nat_to_int(v_writeTimeout_160_);
v___x_174_ = l_Std_Async_Watchdog_arm(v_watchdog_172_, v___x_173_);
lean_dec(v___x_173_);
lean_dec_ref(v_watchdog_172_);
v___x_175_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_161_, v_outbox_162_, v___y_167_);
return v___x_175_;
}
else
{
lean_object* v___x_176_; 
lean_dec_ref(v___y_167_);
lean_dec_ref(v_outbox_162_);
lean_dec_ref(v_inst_161_);
lean_dec(v_writeTimeout_160_);
v___x_176_ = lean_box(0);
return v___x_176_;
}
}
v___jp_177_:
{
lean_object* v___x_180_; lean_object* v_snd_181_; 
v___x_180_ = lean_st_ref_put(v_state_163_, v_snd_179_);
v_snd_181_ = lean_ctor_get(v_fst_178_, 1);
if (lean_obj_tag(v_snd_181_) == 1)
{
lean_object* v_fst_182_; lean_object* v_val_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
lean_inc_ref(v_snd_181_);
v_fst_182_ = lean_ctor_get(v_fst_178_, 0);
lean_inc(v_fst_182_);
lean_dec_ref(v_fst_178_);
v_val_183_ = lean_ctor_get(v_snd_181_, 0);
lean_inc(v_val_183_);
lean_dec_ref_known(v_snd_181_, 1);
v___x_184_ = lean_box(0);
v___x_185_ = lean_io_promise_resolve(v___x_184_, v_val_183_);
lean_dec(v_val_183_);
v___y_167_ = v_fst_182_;
goto v___jp_166_;
}
else
{
lean_object* v_fst_186_; 
v_fst_186_ = lean_ctor_get(v_fst_178_, 0);
lean_inc(v_fst_186_);
lean_dec_ref(v_fst_178_);
v___y_167_ = v_fst_186_;
goto v___jp_166_;
}
}
v___jp_187_:
{
lean_object* v___x_188_; 
v___x_188_ = lean_st_ref_take(v_state_163_);
if (lean_obj_tag(v_result_164_) == 0)
{
lean_object* v_a_189_; lean_object* v___x_191_; uint8_t v_isShared_192_; uint8_t v_isSharedCheck_214_; 
v_a_189_ = lean_ctor_get(v_result_164_, 0);
v_isSharedCheck_214_ = !lean_is_exclusive(v_result_164_);
if (v_isSharedCheck_214_ == 0)
{
v___x_191_ = v_result_164_;
v_isShared_192_ = v_isSharedCheck_214_;
goto v_resetjp_190_;
}
else
{
lean_inc(v_a_189_);
lean_dec(v_result_164_);
v___x_191_ = lean_box(0);
v_isShared_192_ = v_isSharedCheck_214_;
goto v_resetjp_190_;
}
v_resetjp_190_:
{
lean_object* v_idle_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_210_; 
v_idle_193_ = lean_ctor_get(v___x_188_, 3);
v_isSharedCheck_210_ = !lean_is_exclusive(v___x_188_);
if (v_isSharedCheck_210_ == 0)
{
lean_object* v_unused_211_; lean_object* v_unused_212_; lean_object* v_unused_213_; 
v_unused_211_ = lean_ctor_get(v___x_188_, 2);
lean_dec(v_unused_211_);
v_unused_212_ = lean_ctor_get(v___x_188_, 1);
lean_dec(v_unused_212_);
v_unused_213_ = lean_ctor_get(v___x_188_, 0);
lean_dec(v_unused_213_);
v___x_195_ = v___x_188_;
v_isShared_196_ = v_isSharedCheck_210_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_idle_193_);
lean_dec(v___x_188_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_210_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; uint8_t v___x_201_; uint8_t v___x_202_; lean_object* v___x_204_; 
v___x_197_ = lean_unsigned_to_nat(0u);
v___x_198_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_199_, 0, v___x_198_);
lean_ctor_set(v___x_199_, 1, v_idle_193_);
v___x_200_ = lean_box(0);
v___x_201_ = 0;
v___x_202_ = 1;
if (v_isShared_192_ == 0)
{
lean_ctor_set_tag(v___x_191_, 1);
v___x_204_ = v___x_191_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v_a_189_);
v___x_204_ = v_reuseFailAlloc_209_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
lean_object* v___x_205_; lean_object* v___x_207_; 
v___x_205_ = lean_box(0);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 3, v___x_205_);
lean_ctor_set(v___x_195_, 2, v___x_204_);
lean_ctor_set(v___x_195_, 1, v___x_197_);
lean_ctor_set(v___x_195_, 0, v___x_200_);
v___x_207_ = v___x_195_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_200_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_208_, 2, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_208_, 3, v___x_205_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
lean_ctor_set_uint8(v___x_207_, sizeof(void*)*4, v___x_201_);
lean_ctor_set_uint8(v___x_207_, sizeof(void*)*4 + 1, v___x_202_);
v_fst_178_ = v___x_199_;
v_snd_179_ = v___x_207_;
goto v___jp_177_;
}
}
}
}
}
else
{
lean_object* v_queued_215_; lean_object* v_queuedBytes_216_; uint8_t v_writing_217_; uint8_t v_failed_218_; lean_object* v_error_219_; lean_object* v_idle_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_240_; 
lean_dec_ref_known(v_result_164_, 1);
v_queued_215_ = lean_ctor_get(v___x_188_, 0);
v_queuedBytes_216_ = lean_ctor_get(v___x_188_, 1);
v_writing_217_ = lean_ctor_get_uint8(v___x_188_, sizeof(void*)*4);
v_failed_218_ = lean_ctor_get_uint8(v___x_188_, sizeof(void*)*4 + 1);
v_error_219_ = lean_ctor_get(v___x_188_, 2);
v_idle_220_ = lean_ctor_get(v___x_188_, 3);
v_isSharedCheck_240_ = !lean_is_exclusive(v___x_188_);
if (v_isSharedCheck_240_ == 0)
{
v___x_222_ = v___x_188_;
v_isShared_223_ = v_isSharedCheck_240_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_idle_220_);
lean_inc(v_error_219_);
lean_inc(v_queuedBytes_216_);
lean_inc(v_queued_215_);
lean_dec(v___x_188_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_240_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
uint8_t v___x_224_; 
v___x_224_ = l_List_isEmpty___redArg(v_queued_215_);
if (v___x_224_ == 0)
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_231_; 
lean_dec(v_queuedBytes_216_);
v___x_225_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued(v_queued_215_);
v___x_226_ = lean_box(0);
v___x_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_225_);
lean_ctor_set(v___x_227_, 1, v___x_226_);
v___x_228_ = lean_box(0);
v___x_229_ = lean_unsigned_to_nat(0u);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 1, v___x_229_);
lean_ctor_set(v___x_222_, 0, v___x_228_);
v___x_231_ = v___x_222_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_228_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v___x_229_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v_error_219_);
lean_ctor_set(v_reuseFailAlloc_232_, 3, v_idle_220_);
lean_ctor_set_uint8(v_reuseFailAlloc_232_, sizeof(void*)*4, v_writing_217_);
lean_ctor_set_uint8(v_reuseFailAlloc_232_, sizeof(void*)*4 + 1, v_failed_218_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
v_fst_178_ = v___x_227_;
v_snd_179_ = v___x_231_;
goto v___jp_177_;
}
}
else
{
lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_233_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_234_, 0, v___x_233_);
lean_ctor_set(v___x_234_, 1, v_idle_220_);
v___x_235_ = 0;
v___x_236_ = lean_box(0);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 3, v___x_236_);
v___x_238_ = v___x_222_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v_queued_215_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_queuedBytes_216_);
lean_ctor_set(v_reuseFailAlloc_239_, 2, v_error_219_);
lean_ctor_set(v_reuseFailAlloc_239_, 3, v___x_236_);
lean_ctor_set_uint8(v_reuseFailAlloc_239_, sizeof(void*)*4 + 1, v_failed_218_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
lean_ctor_set_uint8(v___x_238_, sizeof(void*)*4, v___x_235_);
v_fst_178_ = v___x_234_;
v_snd_179_ = v___x_238_;
goto v___jp_177_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0___boxed(lean_object* v_timer_245_, lean_object* v_writeTimeout_246_, lean_object* v_inst_247_, lean_object* v_outbox_248_, lean_object* v_state_249_, lean_object* v_result_250_, lean_object* v___y_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0(v_timer_245_, v_writeTimeout_246_, v_inst_247_, v_outbox_248_, v_state_249_, v_result_250_);
lean_dec(v_state_249_);
lean_dec(v_timer_245_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(lean_object* v_inst_253_, lean_object* v_outbox_254_, lean_object* v_data_255_){
_start:
{
lean_object* v_sendAll_257_; lean_object* v_socket_258_; lean_object* v_writeTimeout_259_; lean_object* v_state_260_; lean_object* v_timer_261_; lean_object* v___f_262_; lean_object* v_val_264_; lean_object* v___x_268_; 
v_sendAll_257_ = lean_ctor_get(v_inst_253_, 1);
lean_inc_ref(v_sendAll_257_);
v_socket_258_ = lean_ctor_get(v_outbox_254_, 0);
lean_inc(v_socket_258_);
v_writeTimeout_259_ = lean_ctor_get(v_outbox_254_, 1);
lean_inc(v_writeTimeout_259_);
v_state_260_ = lean_ctor_get(v_outbox_254_, 2);
lean_inc(v_state_260_);
v_timer_261_ = lean_ctor_get(v_outbox_254_, 3);
lean_inc(v_timer_261_);
v___f_262_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0___boxed), 7, 5);
lean_closure_set(v___f_262_, 0, v_timer_261_);
lean_closure_set(v___f_262_, 1, v_writeTimeout_259_);
lean_closure_set(v___f_262_, 2, v_inst_253_);
lean_closure_set(v___f_262_, 3, v_outbox_254_);
lean_closure_set(v___f_262_, 4, v_state_260_);
v___x_268_ = lean_apply_3(v_sendAll_257_, v_socket_258_, v_data_255_, lean_box(0));
if (lean_obj_tag(v___x_268_) == 0)
{
lean_object* v_a_269_; lean_object* v___x_270_; 
v_a_269_ = lean_ctor_get(v___x_268_, 0);
lean_inc(v_a_269_);
lean_dec_ref_known(v___x_268_, 1);
v___x_270_ = lean_task_pure(v_a_269_);
v_val_264_ = v___x_270_;
goto v___jp_263_;
}
else
{
lean_object* v_a_271_; 
v_a_271_ = lean_ctor_get(v___x_268_, 0);
lean_inc_ref(v_a_271_);
lean_dec_ref_known(v___x_268_, 1);
v_val_264_ = v_a_271_;
goto v___jp_263_;
}
v___jp_263_:
{
lean_object* v___x_265_; uint8_t v___x_266_; lean_object* v___x_267_; 
v___x_265_ = lean_unsigned_to_nat(0u);
v___x_266_ = 1;
v___x_267_ = l_BaseIO_chainTask___redArg(v_val_264_, v___f_262_, v___x_265_, v___x_266_);
return v___x_267_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___boxed(lean_object* v_inst_272_, lean_object* v_outbox_273_, lean_object* v_data_274_, lean_object* v_a_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_272_, v_outbox_273_, v_data_274_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write(lean_object* v_00_u03b1_277_, lean_object* v_inst_278_, lean_object* v_outbox_279_, lean_object* v_data_280_){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_278_, v_outbox_279_, v_data_280_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___boxed(lean_object* v_00_u03b1_283_, lean_object* v_inst_284_, lean_object* v_outbox_285_, lean_object* v_data_286_, lean_object* v_a_287_){
_start:
{
lean_object* v_res_288_; 
v_res_288_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write(v_00_u03b1_283_, v_inst_284_, v_outbox_285_, v_data_286_);
return v_res_288_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___redArg(lean_object* v_inst_295_, lean_object* v_outbox_296_, lean_object* v_buffer_297_){
_start:
{
lean_object* v_data_299_; lean_object* v_size_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_369_; 
v_data_299_ = lean_ctor_get(v_buffer_297_, 0);
v_size_300_ = lean_ctor_get(v_buffer_297_, 1);
v_isSharedCheck_369_ = !lean_is_exclusive(v_buffer_297_);
if (v_isSharedCheck_369_ == 0)
{
v___x_302_ = v_buffer_297_;
v_isShared_303_ = v_isSharedCheck_369_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_size_300_);
lean_inc(v_data_299_);
lean_dec(v_buffer_297_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_369_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_304_ = lean_unsigned_to_nat(0u);
v___x_305_ = lean_nat_dec_eq(v_size_300_, v___x_304_);
if (v___x_305_ == 0)
{
lean_object* v_writeTimeout_306_; lean_object* v_state_307_; lean_object* v_timer_308_; lean_object* v___x_309_; lean_object* v_fst_311_; lean_object* v_snd_312_; uint8_t v_failed_326_; 
v_writeTimeout_306_ = lean_ctor_get(v_outbox_296_, 1);
v_state_307_ = lean_ctor_get(v_outbox_296_, 2);
lean_inc(v_state_307_);
v_timer_308_ = lean_ctor_get(v_outbox_296_, 3);
v___x_309_ = lean_st_ref_take(v_state_307_);
v_failed_326_ = lean_ctor_get_uint8(v___x_309_, sizeof(void*)*4 + 1);
if (v_failed_326_ == 0)
{
uint8_t v_writing_327_; 
v_writing_327_ = lean_ctor_get_uint8(v___x_309_, sizeof(void*)*4);
if (v_writing_327_ == 0)
{
lean_object* v_queued_328_; lean_object* v_queuedBytes_329_; lean_object* v_error_330_; lean_object* v_idle_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_340_; 
lean_del_object(v___x_302_);
lean_dec(v_size_300_);
v_queued_328_ = lean_ctor_get(v___x_309_, 0);
v_queuedBytes_329_ = lean_ctor_get(v___x_309_, 1);
v_error_330_ = lean_ctor_get(v___x_309_, 2);
v_idle_331_ = lean_ctor_get(v___x_309_, 3);
v_isSharedCheck_340_ = !lean_is_exclusive(v___x_309_);
if (v_isSharedCheck_340_ == 0)
{
v___x_333_ = v___x_309_;
v_isShared_334_ = v_isSharedCheck_340_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_idle_331_);
lean_inc(v_error_330_);
lean_inc(v_queuedBytes_329_);
lean_inc(v_queued_328_);
lean_dec(v___x_309_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_340_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
uint8_t v___x_335_; lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_335_ = 1;
v___x_336_ = ((lean_object*)(l_Std_Http_Internal_Outbox_send___redArg___closed__1));
if (v_isShared_334_ == 0)
{
v___x_338_ = v___x_333_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_queued_328_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_queuedBytes_329_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v_error_330_);
lean_ctor_set(v_reuseFailAlloc_339_, 3, v_idle_331_);
lean_ctor_set_uint8(v_reuseFailAlloc_339_, sizeof(void*)*4 + 1, v_failed_326_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_ctor_set_uint8(v___x_338_, sizeof(void*)*4, v___x_335_);
v_fst_311_ = v___x_336_;
v_snd_312_ = v___x_338_;
goto v___jp_310_;
}
}
}
else
{
lean_object* v_queued_341_; lean_object* v_queuedBytes_342_; lean_object* v_error_343_; lean_object* v_idle_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_358_; 
v_queued_341_ = lean_ctor_get(v___x_309_, 0);
v_queuedBytes_342_ = lean_ctor_get(v___x_309_, 1);
v_error_343_ = lean_ctor_get(v___x_309_, 2);
v_idle_344_ = lean_ctor_get(v___x_309_, 3);
v_isSharedCheck_358_ = !lean_is_exclusive(v___x_309_);
if (v_isSharedCheck_358_ == 0)
{
v___x_346_ = v___x_309_;
v_isShared_347_ = v_isSharedCheck_358_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_idle_344_);
lean_inc(v_error_343_);
lean_inc(v_queuedBytes_342_);
lean_inc(v_queued_341_);
lean_dec(v___x_309_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_358_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v_queuedBytes_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_352_; 
v_queuedBytes_348_ = lean_nat_add(v_queuedBytes_342_, v_size_300_);
lean_dec(v_size_300_);
lean_dec(v_queuedBytes_342_);
lean_inc(v_queuedBytes_348_);
v___x_349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_349_, 0, v_queuedBytes_348_);
v___x_350_ = lean_box(v_failed_326_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 1, v___x_349_);
lean_ctor_set(v___x_302_, 0, v___x_350_);
v___x_352_ = v___x_302_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v___x_349_);
v___x_352_ = v_reuseFailAlloc_357_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
lean_object* v___x_353_; lean_object* v___x_355_; 
lean_inc_ref(v_data_299_);
v___x_353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_353_, 0, v_data_299_);
lean_ctor_set(v___x_353_, 1, v_queued_341_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 1, v_queuedBytes_348_);
lean_ctor_set(v___x_346_, 0, v___x_353_);
v___x_355_ = v___x_346_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v_queuedBytes_348_);
lean_ctor_set(v_reuseFailAlloc_356_, 2, v_error_343_);
lean_ctor_set(v_reuseFailAlloc_356_, 3, v_idle_344_);
lean_ctor_set_uint8(v_reuseFailAlloc_356_, sizeof(void*)*4, v_writing_327_);
lean_ctor_set_uint8(v_reuseFailAlloc_356_, sizeof(void*)*4 + 1, v_failed_326_);
v___x_355_ = v_reuseFailAlloc_356_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
v_fst_311_ = v___x_352_;
v_snd_312_ = v___x_355_;
goto v___jp_310_;
}
}
}
}
}
else
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_362_; 
lean_dec(v_size_300_);
v___x_359_ = lean_box(0);
v___x_360_ = lean_box(v___x_305_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 1, v___x_359_);
lean_ctor_set(v___x_302_, 0, v___x_360_);
v___x_362_ = v___x_302_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_360_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v___x_359_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
v_fst_311_ = v___x_362_;
v_snd_312_ = v___x_309_;
goto v___jp_310_;
}
}
v___jp_310_:
{
lean_object* v___x_313_; lean_object* v_fst_314_; uint8_t v___x_315_; 
v___x_313_ = lean_st_ref_put(v_state_307_, v_snd_312_);
v_fst_314_ = lean_ctor_get(v_fst_311_, 0);
v___x_315_ = lean_unbox(v_fst_314_);
if (v___x_315_ == 0)
{
lean_object* v_snd_316_; 
lean_dec(v_state_307_);
lean_dec_ref(v_data_299_);
lean_dec_ref(v_outbox_296_);
lean_dec_ref(v_inst_295_);
v_snd_316_ = lean_ctor_get(v_fst_311_, 1);
lean_inc(v_snd_316_);
lean_dec_ref(v_fst_311_);
return v_snd_316_;
}
else
{
lean_object* v_snd_317_; lean_object* v___x_318_; lean_object* v_watchdog_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; uint8_t v_failed_324_; 
v_snd_317_ = lean_ctor_get(v_fst_311_, 1);
lean_inc(v_snd_317_);
lean_dec_ref(v_fst_311_);
v___x_318_ = lean_st_ref_get(v_timer_308_);
v_watchdog_319_ = lean_ctor_get(v___x_318_, 1);
lean_inc_ref(v_watchdog_319_);
lean_dec(v___x_318_);
lean_inc(v_writeTimeout_306_);
v___x_320_ = lean_nat_to_int(v_writeTimeout_306_);
v___x_321_ = l_Std_Async_Watchdog_arm(v_watchdog_319_, v___x_320_);
lean_dec(v___x_320_);
lean_dec_ref(v_watchdog_319_);
v___x_322_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_295_, v_outbox_296_, v_data_299_);
v___x_323_ = lean_st_ref_get(v_state_307_);
lean_dec(v_state_307_);
v_failed_324_ = lean_ctor_get_uint8(v___x_323_, sizeof(void*)*4 + 1);
lean_dec(v___x_323_);
if (v_failed_324_ == 0)
{
return v_snd_317_;
}
else
{
lean_object* v___x_325_; 
lean_dec(v_snd_317_);
v___x_325_ = lean_box(0);
return v___x_325_;
}
}
}
}
else
{
lean_object* v_state_364_; lean_object* v___x_365_; uint8_t v_failed_366_; 
lean_del_object(v___x_302_);
lean_dec(v_size_300_);
lean_dec_ref(v_data_299_);
lean_dec_ref(v_inst_295_);
v_state_364_ = lean_ctor_get(v_outbox_296_, 2);
lean_inc(v_state_364_);
lean_dec_ref(v_outbox_296_);
v___x_365_ = lean_st_ref_get(v_state_364_);
lean_dec(v_state_364_);
v_failed_366_ = lean_ctor_get_uint8(v___x_365_, sizeof(void*)*4 + 1);
lean_dec(v___x_365_);
if (v_failed_366_ == 0)
{
lean_object* v___x_367_; 
v___x_367_ = ((lean_object*)(l_Std_Http_Internal_Outbox_send___redArg___closed__0));
return v___x_367_;
}
else
{
lean_object* v___x_368_; 
v___x_368_ = lean_box(0);
return v___x_368_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___redArg___boxed(lean_object* v_inst_370_, lean_object* v_outbox_371_, lean_object* v_buffer_372_, lean_object* v_a_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Std_Http_Internal_Outbox_send___redArg(v_inst_370_, v_outbox_371_, v_buffer_372_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send(lean_object* v_00_u03b1_375_, lean_object* v_inst_376_, lean_object* v_outbox_377_, lean_object* v_buffer_378_){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = l_Std_Http_Internal_Outbox_send___redArg(v_inst_376_, v_outbox_377_, v_buffer_378_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___boxed(lean_object* v_00_u03b1_381_, lean_object* v_inst_382_, lean_object* v_outbox_383_, lean_object* v_buffer_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Std_Http_Internal_Outbox_send(v_00_u03b1_381_, v_inst_382_, v_outbox_383_, v_buffer_384_);
return v_res_386_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_writing___redArg(lean_object* v_outbox_387_){
_start:
{
lean_object* v_state_389_; lean_object* v___x_390_; uint8_t v_writing_391_; 
v_state_389_ = lean_ctor_get(v_outbox_387_, 2);
v___x_390_ = lean_st_ref_get(v_state_389_);
v_writing_391_ = lean_ctor_get_uint8(v___x_390_, sizeof(void*)*4);
lean_dec(v___x_390_);
return v_writing_391_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_writing___redArg___boxed(lean_object* v_outbox_392_, lean_object* v_a_393_){
_start:
{
uint8_t v_res_394_; lean_object* v_r_395_; 
v_res_394_ = l_Std_Http_Internal_Outbox_writing___redArg(v_outbox_392_);
lean_dec_ref(v_outbox_392_);
v_r_395_ = lean_box(v_res_394_);
return v_r_395_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_writing(lean_object* v_00_u03b1_396_, lean_object* v_outbox_397_){
_start:
{
uint8_t v___x_399_; 
v___x_399_ = l_Std_Http_Internal_Outbox_writing___redArg(v_outbox_397_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_writing___boxed(lean_object* v_00_u03b1_400_, lean_object* v_outbox_401_, lean_object* v_a_402_){
_start:
{
uint8_t v_res_403_; lean_object* v_r_404_; 
v_res_403_ = l_Std_Http_Internal_Outbox_writing(v_00_u03b1_400_, v_outbox_401_);
lean_dec_ref(v_outbox_401_);
v_r_404_ = lean_box(v_res_403_);
return v_r_404_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___redArg(lean_object* v_outbox_405_){
_start:
{
lean_object* v_state_407_; lean_object* v___x_408_; uint8_t v_writing_411_; 
v_state_407_ = lean_ctor_get(v_outbox_405_, 2);
v___x_408_ = lean_st_ref_get(v_state_407_);
v_writing_411_ = lean_ctor_get_uint8(v___x_408_, sizeof(void*)*4);
if (v_writing_411_ == 0)
{
lean_dec(v___x_408_);
goto v___jp_409_;
}
else
{
uint8_t v_failed_412_; 
v_failed_412_ = lean_ctor_get_uint8(v___x_408_, sizeof(void*)*4 + 1);
lean_dec(v___x_408_);
if (v_failed_412_ == 0)
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v_fst_416_; lean_object* v_snd_417_; uint8_t v_writing_421_; 
v___x_413_ = lean_io_promise_new();
v___x_414_ = lean_st_ref_take(v_state_407_);
v_writing_421_ = lean_ctor_get_uint8(v___x_414_, sizeof(void*)*4);
if (v_writing_421_ == 0)
{
lean_dec(v___x_413_);
goto v___jp_419_;
}
else
{
uint8_t v_failed_422_; 
v_failed_422_ = lean_ctor_get_uint8(v___x_414_, sizeof(void*)*4 + 1);
if (v_failed_422_ == 0)
{
lean_object* v_idle_423_; 
v_idle_423_ = lean_ctor_get(v___x_414_, 3);
lean_inc(v_idle_423_);
if (lean_obj_tag(v_idle_423_) == 0)
{
lean_object* v_queued_424_; lean_object* v_queuedBytes_425_; lean_object* v_error_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_436_; 
v_queued_424_ = lean_ctor_get(v___x_414_, 0);
v_queuedBytes_425_ = lean_ctor_get(v___x_414_, 1);
v_error_426_ = lean_ctor_get(v___x_414_, 2);
v_isSharedCheck_436_ = !lean_is_exclusive(v___x_414_);
if (v_isSharedCheck_436_ == 0)
{
lean_object* v_unused_437_; 
v_unused_437_ = lean_ctor_get(v___x_414_, 3);
lean_dec(v_unused_437_);
v___x_428_ = v___x_414_;
v_isShared_429_ = v_isSharedCheck_436_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_error_426_);
lean_inc(v_queuedBytes_425_);
lean_inc(v_queued_424_);
lean_dec(v___x_414_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_436_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_434_; 
v___x_430_ = lean_io_promise_result_opt(v___x_413_);
v___x_431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
v___x_432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_432_, 0, v___x_413_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 3, v___x_432_);
v___x_434_ = v___x_428_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v_queued_424_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v_queuedBytes_425_);
lean_ctor_set(v_reuseFailAlloc_435_, 2, v_error_426_);
lean_ctor_set(v_reuseFailAlloc_435_, 3, v___x_432_);
lean_ctor_set_uint8(v_reuseFailAlloc_435_, sizeof(void*)*4, v_writing_421_);
lean_ctor_set_uint8(v_reuseFailAlloc_435_, sizeof(void*)*4 + 1, v_failed_422_);
v___x_434_ = v_reuseFailAlloc_435_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
v_fst_416_ = v___x_431_;
v_snd_417_ = v___x_434_;
goto v___jp_415_;
}
}
}
else
{
lean_object* v_val_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_446_; 
lean_dec(v___x_413_);
v_val_438_ = lean_ctor_get(v_idle_423_, 0);
v_isSharedCheck_446_ = !lean_is_exclusive(v_idle_423_);
if (v_isSharedCheck_446_ == 0)
{
v___x_440_ = v_idle_423_;
v_isShared_441_ = v_isSharedCheck_446_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_val_438_);
lean_dec(v_idle_423_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_446_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___x_442_; lean_object* v___x_444_; 
v___x_442_ = lean_io_promise_result_opt(v_val_438_);
lean_dec(v_val_438_);
if (v_isShared_441_ == 0)
{
lean_ctor_set(v___x_440_, 0, v___x_442_);
v___x_444_ = v___x_440_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v___x_442_);
v___x_444_ = v_reuseFailAlloc_445_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
v_fst_416_ = v___x_444_;
v_snd_417_ = v___x_414_;
goto v___jp_415_;
}
}
}
}
else
{
lean_dec(v___x_413_);
goto v___jp_419_;
}
}
v___jp_415_:
{
lean_object* v___x_418_; 
v___x_418_ = lean_st_ref_put(v_state_407_, v_snd_417_);
return v_fst_416_;
}
v___jp_419_:
{
lean_object* v___x_420_; 
v___x_420_ = lean_box(0);
v_fst_416_ = v___x_420_;
v_snd_417_ = v___x_414_;
goto v___jp_415_;
}
}
else
{
goto v___jp_409_;
}
}
v___jp_409_:
{
lean_object* v___x_410_; 
v___x_410_ = lean_box(0);
return v___x_410_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___redArg___boxed(lean_object* v_outbox_447_, lean_object* v_a_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_447_);
lean_dec_ref(v_outbox_447_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f(lean_object* v_00_u03b1_450_, lean_object* v_outbox_451_){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_451_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___boxed(lean_object* v_00_u03b1_454_, lean_object* v_outbox_455_, lean_object* v_a_456_){
_start:
{
lean_object* v_res_457_; 
v_res_457_ = l_Std_Http_Internal_Outbox_idle_x3f(v_00_u03b1_454_, v_outbox_455_);
lean_dec_ref(v_outbox_455_);
return v_res_457_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(lean_object* v_outbox_460_){
_start:
{
lean_object* v_writeTimeout_462_; lean_object* v_state_463_; lean_object* v___x_464_; uint8_t v_failed_465_; 
v_writeTimeout_462_ = lean_ctor_get(v_outbox_460_, 1);
v_state_463_ = lean_ctor_get(v_outbox_460_, 2);
v___x_464_ = lean_st_ref_take(v_state_463_);
v_failed_465_ = lean_ctor_get_uint8(v___x_464_, sizeof(void*)*4 + 1);
if (v_failed_465_ == 0)
{
uint8_t v_writing_466_; lean_object* v_idle_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_485_; 
v_writing_466_ = lean_ctor_get_uint8(v___x_464_, sizeof(void*)*4);
v_idle_467_ = lean_ctor_get(v___x_464_, 3);
v_isSharedCheck_485_ = !lean_is_exclusive(v___x_464_);
if (v_isSharedCheck_485_ == 0)
{
lean_object* v_unused_486_; lean_object* v_unused_487_; lean_object* v_unused_488_; 
v_unused_486_ = lean_ctor_get(v___x_464_, 2);
lean_dec(v_unused_486_);
v_unused_487_ = lean_ctor_get(v___x_464_, 1);
lean_dec(v_unused_487_);
v_unused_488_ = lean_ctor_get(v___x_464_, 0);
lean_dec(v_unused_488_);
v___x_469_ = v___x_464_;
v_isShared_470_ = v_isSharedCheck_485_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_idle_467_);
lean_dec(v___x_464_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_485_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
uint8_t v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_482_; 
v___x_471_ = 1;
v___x_472_ = lean_box(0);
v___x_473_ = lean_unsigned_to_nat(0u);
v___x_474_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__0));
v___x_475_ = l_Nat_reprFast(v_writeTimeout_462_);
v___x_476_ = lean_string_append(v___x_474_, v___x_475_);
lean_dec_ref(v___x_475_);
v___x_477_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__1));
v___x_478_ = lean_string_append(v___x_476_, v___x_477_);
v___x_479_ = lean_mk_io_user_error(v___x_478_);
v___x_480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
if (v_isShared_470_ == 0)
{
lean_ctor_set(v___x_469_, 2, v___x_480_);
lean_ctor_set(v___x_469_, 1, v___x_473_);
lean_ctor_set(v___x_469_, 0, v___x_472_);
v___x_482_ = v___x_469_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v___x_473_);
lean_ctor_set(v_reuseFailAlloc_484_, 2, v___x_480_);
lean_ctor_set(v_reuseFailAlloc_484_, 3, v_idle_467_);
lean_ctor_set_uint8(v_reuseFailAlloc_484_, sizeof(void*)*4, v_writing_466_);
v___x_482_ = v_reuseFailAlloc_484_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
lean_object* v___x_483_; 
lean_ctor_set_uint8(v___x_482_, sizeof(void*)*4 + 1, v___x_471_);
v___x_483_ = lean_st_ref_put(v_state_463_, v___x_482_);
return v___x_483_;
}
}
}
else
{
lean_object* v___x_489_; 
v___x_489_ = lean_st_ref_put(v_state_463_, v___x_464_);
return v___x_489_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___boxed(lean_object* v_outbox_490_, lean_object* v_a_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(v_outbox_490_);
lean_dec_ref(v_outbox_490_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire(lean_object* v_00_u03b1_493_, lean_object* v_outbox_494_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(v_outbox_494_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___boxed(lean_object* v_00_u03b1_497_, lean_object* v_outbox_498_, lean_object* v_a_499_){
_start:
{
lean_object* v_res_500_; 
v_res_500_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire(v_00_u03b1_497_, v_outbox_498_);
lean_dec_ref(v_outbox_498_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(lean_object* v_w_503_, lean_object* v_lose_504_){
_start:
{
lean_object* v_finished_506_; lean_object* v_promise_507_; lean_object* v___x_508_; uint8_t v___y_510_; uint8_t v___x_517_; 
v_finished_506_ = lean_ctor_get(v_w_503_, 0);
v_promise_507_ = lean_ctor_get(v_w_503_, 1);
v___x_508_ = lean_st_ref_take(v_finished_506_);
v___x_517_ = lean_unbox(v___x_508_);
lean_dec(v___x_508_);
if (v___x_517_ == 0)
{
uint8_t v___x_518_; 
v___x_518_ = 1;
v___y_510_ = v___x_518_;
goto v___jp_509_;
}
else
{
uint8_t v___x_519_; 
v___x_519_ = 0;
v___y_510_ = v___x_519_;
goto v___jp_509_;
}
v___jp_509_:
{
uint8_t v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_511_ = 1;
v___x_512_ = lean_box(v___x_511_);
v___x_513_ = lean_st_ref_put(v_finished_506_, v___x_512_);
if (v___y_510_ == 0)
{
lean_object* v___x_514_; 
v___x_514_ = lean_apply_1(v_lose_504_, lean_box(0));
return v___x_514_;
}
else
{
lean_object* v___x_515_; lean_object* v___x_516_; 
lean_dec_ref(v_lose_504_);
v___x_515_ = ((lean_object*)(l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___closed__0));
v___x_516_ = lean_io_promise_resolve(v___x_515_, v_promise_507_);
return v___x_516_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___boxed(lean_object* v_w_520_, lean_object* v_lose_521_, lean_object* v___y_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(v_w_520_, v_lose_521_);
lean_dec_ref(v_w_520_);
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0(lean_object* v_x_534_){
_start:
{
if (lean_obj_tag(v_x_534_) == 0)
{
lean_object* v_a_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_544_; 
v_a_536_ = lean_ctor_get(v_x_534_, 0);
v_isSharedCheck_544_ = !lean_is_exclusive(v_x_534_);
if (v_isSharedCheck_544_ == 0)
{
v___x_538_ = v_x_534_;
v_isShared_539_ = v_isSharedCheck_544_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_a_536_);
lean_dec(v_x_534_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_544_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_541_; 
if (v_isShared_539_ == 0)
{
v___x_541_ = v___x_538_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v_a_536_);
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
lean_object* v_a_545_; uint8_t v___x_546_; 
v_a_545_ = lean_ctor_get(v_x_534_, 0);
lean_inc(v_a_545_);
lean_dec_ref_known(v_x_534_, 1);
v___x_546_ = lean_unbox(v_a_545_);
lean_dec(v_a_545_);
if (v___x_546_ == 0)
{
lean_object* v___x_547_; 
v___x_547_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__1));
return v___x_547_;
}
else
{
lean_object* v___x_548_; 
v___x_548_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__4));
return v___x_548_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___boxed(lean_object* v_x_549_, lean_object* v___y_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0(v_x_549_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1(lean_object* v___f_552_, lean_object* v_task_553_){
_start:
{
lean_object* v___x_555_; uint8_t v___x_556_; uint8_t v_a_558_; uint8_t v___x_563_; 
v___x_555_ = lean_unsigned_to_nat(0u);
v___x_556_ = 0;
v___x_563_ = lean_io_get_task_state(v_task_553_);
if (v___x_563_ == 2)
{
uint8_t v___x_564_; 
v___x_564_ = 1;
v_a_558_ = v___x_564_;
goto v___jp_557_;
}
else
{
v_a_558_ = v___x_556_;
goto v___jp_557_;
}
v___jp_557_:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_559_ = lean_box(v_a_558_);
v___x_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
v___x_561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_561_, 0, v___x_560_);
v___x_562_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_555_, v___x_556_, v___x_561_, v___f_552_);
return v___x_562_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1___boxed(lean_object* v___f_565_, lean_object* v_task_566_, lean_object* v___y_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1(v___f_565_, v_task_566_);
lean_dec_ref(v_task_566_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2(lean_object* v___x_569_){
_start:
{
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2___boxed(lean_object* v___x_571_, lean_object* v___y_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2(v___x_571_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3(lean_object* v_waiter_576_, lean_object* v_x_577_){
_start:
{
lean_object* v___f_579_; lean_object* v___x_580_; 
v___f_579_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___closed__0));
v___x_580_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(v_waiter_576_, v___f_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___boxed(lean_object* v_waiter_581_, lean_object* v_x_582_, lean_object* v___y_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3(v_waiter_581_, v_x_582_);
lean_dec(v_x_582_);
lean_dec_ref(v_waiter_581_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4(lean_object* v_task_585_, lean_object* v_waiter_586_){
_start:
{
lean_object* v___f_588_; lean_object* v___x_589_; uint8_t v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; 
v___f_588_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___boxed), 3, 1);
lean_closure_set(v___f_588_, 0, v_waiter_586_);
v___x_589_ = lean_unsigned_to_nat(0u);
v___x_590_ = 1;
v___x_591_ = l_BaseIO_chainTask___redArg(v_task_585_, v___f_588_, v___x_589_, v___x_590_);
v___x_592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_592_, 0, v___x_591_);
v___x_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_593_, 0, v___x_592_);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4___boxed(lean_object* v_task_594_, lean_object* v_waiter_595_, lean_object* v___y_596_){
_start:
{
lean_object* v_res_597_; 
v_res_597_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4(v_task_594_, v_waiter_595_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5(lean_object* v___x_598_){
_start:
{
lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_600_, 0, v___x_598_);
v___x_601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_601_, 0, v___x_600_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5___boxed(lean_object* v___x_602_, lean_object* v___y_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5(v___x_602_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector(lean_object* v_task_608_){
_start:
{
lean_object* v___f_609_; lean_object* v___f_610_; lean_object* v___f_611_; lean_object* v___f_612_; lean_object* v___x_613_; 
v___f_609_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__0));
lean_inc_ref(v_task_608_);
v___f_610_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1___boxed), 3, 2);
lean_closure_set(v___f_610_, 0, v___f_609_);
lean_closure_set(v___f_610_, 1, v_task_608_);
v___f_611_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4___boxed), 3, 1);
lean_closure_set(v___f_611_, 0, v_task_608_);
v___f_612_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__1));
v___x_613_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_613_, 0, v___f_610_);
lean_ctor_set(v___x_613_, 1, v___f_611_);
lean_ctor_set(v___x_613_, 2, v___f_612_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___redArg(lean_object* v_outbox_614_){
_start:
{
lean_object* v_timer_616_; lean_object* v___x_617_; lean_object* v_ctx_618_; lean_object* v_token_619_; lean_object* v___x_620_; 
v_timer_616_ = lean_ctor_get(v_outbox_614_, 3);
v___x_617_ = lean_st_ref_get(v_timer_616_);
v_ctx_618_ = lean_ctor_get(v___x_617_, 0);
lean_inc_ref(v_ctx_618_);
lean_dec(v___x_617_);
v_token_619_ = lean_ctor_get(v_ctx_618_, 1);
lean_inc_ref(v_token_619_);
lean_dec_ref(v_ctx_618_);
v___x_620_ = l_Std_CancellationToken_selector(v_token_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___redArg___boxed(lean_object* v_outbox_621_, lean_object* v_a_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Std_Http_Internal_Outbox_lateSelector___redArg(v_outbox_621_);
lean_dec_ref(v_outbox_621_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector(lean_object* v_00_u03b1_624_, lean_object* v_outbox_625_){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l_Std_Http_Internal_Outbox_lateSelector___redArg(v_outbox_625_);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___boxed(lean_object* v_00_u03b1_628_, lean_object* v_outbox_629_, lean_object* v_a_630_){
_start:
{
lean_object* v_res_631_; 
v_res_631_ = l_Std_Http_Internal_Outbox_lateSelector(v_00_u03b1_628_, v_outbox_629_);
lean_dec_ref(v_outbox_629_);
return v_res_631_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(lean_object* v_x_632_, lean_object* v_x_633_){
_start:
{
if (lean_obj_tag(v_x_632_) == 0)
{
if (lean_obj_tag(v_x_633_) == 0)
{
uint8_t v___x_634_; 
v___x_634_ = 1;
return v___x_634_;
}
else
{
uint8_t v___x_635_; 
v___x_635_ = 0;
return v___x_635_;
}
}
else
{
if (lean_obj_tag(v_x_633_) == 0)
{
uint8_t v___x_636_; 
v___x_636_ = 0;
return v___x_636_;
}
else
{
lean_object* v_val_637_; lean_object* v_val_638_; uint8_t v___x_639_; 
v_val_637_ = lean_ctor_get(v_x_632_, 0);
v_val_638_ = lean_ctor_get(v_x_633_, 0);
v___x_639_ = l_Std_instBEqCancellationReason_beq(v_val_637_, v_val_638_);
return v___x_639_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0___boxed(lean_object* v_x_640_, lean_object* v_x_641_){
_start:
{
uint8_t v_res_642_; lean_object* v_r_643_; 
v_res_642_ = l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(v_x_640_, v_x_641_);
lean_dec(v_x_641_);
lean_dec(v_x_640_);
v_r_643_ = lean_box(v_res_642_);
return v_r_643_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0(lean_object* v_x_646_){
_start:
{
if (lean_obj_tag(v_x_646_) == 0)
{
lean_object* v___x_648_; 
v___x_648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_648_, 0, v_x_646_);
return v___x_648_;
}
else
{
lean_object* v___x_649_; 
lean_dec_ref_known(v_x_646_, 1);
v___x_649_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_649_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___boxed(lean_object* v_x_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0(v_x_650_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1(lean_object* v_a_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_654_, 0, v_a_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3(lean_object* v___x_655_, lean_object* v___y_656_){
_start:
{
if (lean_obj_tag(v___y_656_) == 0)
{
lean_object* v_a_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_664_; 
v_a_657_ = lean_ctor_get(v___y_656_, 0);
v_isSharedCheck_664_ = !lean_is_exclusive(v___y_656_);
if (v_isSharedCheck_664_ == 0)
{
v___x_659_ = v___y_656_;
v_isShared_660_ = v_isSharedCheck_664_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_a_657_);
lean_dec(v___y_656_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_664_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_662_; 
if (v_isShared_660_ == 0)
{
v___x_662_ = v___x_659_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v_a_657_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
}
else
{
lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_671_; 
v_isSharedCheck_671_ = !lean_is_exclusive(v___y_656_);
if (v_isSharedCheck_671_ == 0)
{
lean_object* v_unused_672_; 
v_unused_672_ = lean_ctor_get(v___y_656_, 0);
lean_dec(v_unused_672_);
v___x_666_ = v___y_656_;
v_isShared_667_ = v_isSharedCheck_671_;
goto v_resetjp_665_;
}
else
{
lean_dec(v___y_656_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_671_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v___x_669_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 0, v___x_655_);
v___x_669_ = v___x_666_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v___x_655_);
v___x_669_ = v_reuseFailAlloc_670_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
return v___x_669_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6(lean_object* v_x_673_, lean_object* v_x_674_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_676_, 0, v_x_673_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6___boxed(lean_object* v_x_677_, lean_object* v_x_678_, lean_object* v___y_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6(v_x_677_, v_x_678_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7(lean_object* v_ctx_681_, lean_object* v_val_682_, lean_object* v___f_683_, lean_object* v___f_684_, lean_object* v_outbox_685_, uint8_t v_stopped_686_, lean_object* v___f_687_, lean_object* v_x_688_){
_start:
{
if (lean_obj_tag(v_x_688_) == 0)
{
lean_object* v_a_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_698_; 
lean_dec_ref(v___f_687_);
lean_dec_ref(v___f_684_);
lean_dec_ref(v___f_683_);
lean_dec_ref(v_val_682_);
lean_dec_ref(v_ctx_681_);
v_a_690_ = lean_ctor_get(v_x_688_, 0);
v_isSharedCheck_698_ = !lean_is_exclusive(v_x_688_);
if (v_isSharedCheck_698_ == 0)
{
v___x_692_ = v_x_688_;
v_isShared_693_ = v_isSharedCheck_698_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_a_690_);
lean_dec(v_x_688_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_698_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_695_; 
if (v_isShared_693_ == 0)
{
v___x_695_ = v___x_692_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_a_690_);
v___x_695_ = v_reuseFailAlloc_697_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
lean_object* v___x_696_; 
v___x_696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_696_, 0, v___x_695_);
return v___x_696_;
}
}
}
else
{
lean_object* v_a_699_; uint8_t v___x_700_; 
v_a_699_ = lean_ctor_get(v_x_688_, 0);
v___x_700_ = lean_unbox(v_a_699_);
if (v___x_700_ == 0)
{
lean_object* v_token_701_; lean_object* v___f_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; uint8_t v___x_713_; lean_object* v___x_714_; 
lean_inc(v_a_699_);
lean_dec_ref(v___f_687_);
v_token_701_ = lean_ctor_get(v_ctx_681_, 1);
lean_inc_ref(v_token_701_);
lean_dec_ref(v_ctx_681_);
v___f_702_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_702_, 0, v_x_688_);
v___x_703_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector(v_val_682_);
v___x_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
lean_ctor_set(v___x_704_, 1, v___f_683_);
v___x_705_ = l_Std_CancellationToken_selector(v_token_701_);
v___x_706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_706_, 0, v___x_705_);
lean_ctor_set(v___x_706_, 1, v___f_702_);
v___x_707_ = lean_unsigned_to_nat(2u);
v___x_708_ = lean_mk_empty_array_with_capacity(v___x_707_);
v___x_709_ = lean_array_push(v___x_708_, v___x_704_);
v___x_710_ = lean_array_push(v___x_709_, v___x_706_);
v___x_711_ = lean_unsigned_to_nat(0u);
v___x_712_ = l_Std_Async_Selectable_one___redArg(v___x_710_);
v___x_713_ = lean_unbox(v_a_699_);
lean_dec(v_a_699_);
v___x_714_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_711_, v___x_713_, v___x_712_, v___f_684_);
return v___x_714_;
}
else
{
lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_725_; 
lean_dec_ref(v___f_684_);
lean_dec_ref(v___f_683_);
lean_dec_ref(v_val_682_);
lean_dec_ref(v_ctx_681_);
v_isSharedCheck_725_ = !lean_is_exclusive(v_x_688_);
if (v_isSharedCheck_725_ == 0)
{
lean_object* v_unused_726_; 
v_unused_726_ = lean_ctor_get(v_x_688_, 0);
lean_dec(v_unused_726_);
v___x_716_ = v_x_688_;
v_isShared_717_ = v_isSharedCheck_725_;
goto v_resetjp_715_;
}
else
{
lean_dec(v_x_688_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_725_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_721_; 
v___x_718_ = lean_unsigned_to_nat(0u);
v___x_719_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(v_outbox_685_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_719_);
v___x_721_ = v___x_716_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_719_);
v___x_721_ = v_reuseFailAlloc_724_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
v___x_723_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_718_, v_stopped_686_, v___x_722_, v___f_687_);
return v___x_723_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7___boxed(lean_object* v_ctx_727_, lean_object* v_val_728_, lean_object* v___f_729_, lean_object* v___f_730_, lean_object* v_outbox_731_, lean_object* v_stopped_732_, lean_object* v___f_733_, lean_object* v_x_734_, lean_object* v___y_735_){
_start:
{
uint8_t v_stopped_boxed_736_; lean_object* v_res_737_; 
v_stopped_boxed_736_ = lean_unbox(v_stopped_732_);
v_res_737_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7(v_ctx_727_, v_val_728_, v___f_729_, v___f_730_, v_outbox_731_, v_stopped_boxed_736_, v___f_733_, v_x_734_);
lean_dec_ref(v_outbox_731_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5(uint8_t v___x_738_, lean_object* v_x_739_){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_741_ = lean_box(v___x_738_);
v___x_742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_742_, 0, v___x_741_);
v___x_743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_743_, 0, v___x_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5___boxed(lean_object* v___x_744_, lean_object* v_x_745_, lean_object* v___y_746_){
_start:
{
uint8_t v___x_2907__boxed_747_; lean_object* v_res_748_; 
v___x_2907__boxed_747_ = lean_unbox(v___x_744_);
v_res_748_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5(v___x_2907__boxed_747_, v_x_745_);
return v_res_748_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2(lean_object* v_outbox_755_, lean_object* v___f_756_, lean_object* v_val_757_, uint8_t v_a_758_, lean_object* v___f_759_, lean_object* v_x_760_){
_start:
{
if (lean_obj_tag(v_x_760_) == 0)
{
lean_object* v_a_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_770_; 
lean_dec_ref(v___f_759_);
lean_dec_ref(v_val_757_);
lean_dec_ref(v___f_756_);
lean_dec_ref(v_outbox_755_);
v_a_762_ = lean_ctor_get(v_x_760_, 0);
v_isSharedCheck_770_ = !lean_is_exclusive(v_x_760_);
if (v_isSharedCheck_770_ == 0)
{
v___x_764_ = v_x_760_;
v_isShared_765_ = v_isSharedCheck_770_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_a_762_);
lean_dec(v_x_760_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_770_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v___x_767_; 
if (v_isShared_765_ == 0)
{
v___x_767_ = v___x_764_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_a_762_);
v___x_767_ = v_reuseFailAlloc_769_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
lean_object* v___x_768_; 
v___x_768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_768_, 0, v___x_767_);
return v___x_768_;
}
}
}
else
{
lean_object* v_a_771_; lean_object* v___x_772_; uint8_t v___x_773_; 
v_a_771_ = lean_ctor_get(v_x_760_, 0);
lean_inc(v_a_771_);
lean_dec_ref_known(v_x_760_, 1);
v___x_772_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__0));
v___x_773_ = l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(v_a_771_, v___x_772_);
lean_dec(v_a_771_);
if (v___x_773_ == 0)
{
lean_object* v___x_774_; 
lean_dec_ref(v___f_759_);
lean_dec_ref(v_val_757_);
lean_dec_ref(v___f_756_);
v___x_774_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_755_);
return v___x_774_;
}
else
{
lean_object* v___f_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
lean_dec_ref(v_outbox_755_);
v___f_775_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__1));
v___x_776_ = lean_unsigned_to_nat(0u);
v___x_777_ = lean_task_map(v___f_756_, v_val_757_, v___x_776_, v___x_773_);
v___x_778_ = lean_task_map(v___f_775_, v___x_777_, v___x_776_, v_a_758_);
v___x_779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
v___x_780_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_776_, v_a_758_, v___x_779_, v___f_759_);
return v___x_780_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___boxed(lean_object* v_outbox_781_, lean_object* v___f_782_, lean_object* v_val_783_, lean_object* v_a_784_, lean_object* v___f_785_, lean_object* v_x_786_, lean_object* v___y_787_){
_start:
{
uint8_t v_a_2960__boxed_788_; lean_object* v_res_789_; 
v_a_2960__boxed_788_ = lean_unbox(v_a_784_);
v_res_789_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2(v_outbox_781_, v___f_782_, v_val_783_, v_a_2960__boxed_788_, v___f_785_, v_x_786_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4(lean_object* v_ctx_790_, lean_object* v_outbox_791_, lean_object* v___f_792_, lean_object* v_val_793_, lean_object* v___f_794_, lean_object* v_x_795_){
_start:
{
if (lean_obj_tag(v_x_795_) == 0)
{
lean_object* v_a_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_805_; 
lean_dec_ref(v___f_794_);
lean_dec_ref(v_val_793_);
lean_dec_ref(v___f_792_);
lean_dec_ref(v_outbox_791_);
lean_dec_ref(v_ctx_790_);
v_a_797_ = lean_ctor_get(v_x_795_, 0);
v_isSharedCheck_805_ = !lean_is_exclusive(v_x_795_);
if (v_isSharedCheck_805_ == 0)
{
v___x_799_ = v_x_795_;
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_a_797_);
lean_dec(v_x_795_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v___x_802_; 
if (v_isShared_800_ == 0)
{
v___x_802_ = v___x_799_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_a_797_);
v___x_802_ = v_reuseFailAlloc_804_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
lean_object* v___x_803_; 
v___x_803_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_803_, 0, v___x_802_);
return v___x_803_;
}
}
}
else
{
lean_object* v_a_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_822_; 
v_a_806_ = lean_ctor_get(v_x_795_, 0);
v_isSharedCheck_822_ = !lean_is_exclusive(v_x_795_);
if (v_isSharedCheck_822_ == 0)
{
v___x_808_ = v_x_795_;
v_isShared_809_ = v_isSharedCheck_822_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_a_806_);
lean_dec(v_x_795_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_822_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
uint8_t v___x_810_; 
v___x_810_ = lean_unbox(v_a_806_);
if (v___x_810_ == 0)
{
lean_object* v_token_811_; lean_object* v___f_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_816_; 
v_token_811_ = lean_ctor_get(v_ctx_790_, 1);
lean_inc_ref(v_token_811_);
lean_dec_ref(v_ctx_790_);
lean_inc(v_a_806_);
v___f_812_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_812_, 0, v_outbox_791_);
lean_closure_set(v___f_812_, 1, v___f_792_);
lean_closure_set(v___f_812_, 2, v_val_793_);
lean_closure_set(v___f_812_, 3, v_a_806_);
lean_closure_set(v___f_812_, 4, v___f_794_);
v___x_813_ = lean_unsigned_to_nat(0u);
v___x_814_ = l_Std_CancellationToken_getCancellationReason(v_token_811_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 0, v___x_814_);
v___x_816_ = v___x_808_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_814_);
v___x_816_ = v_reuseFailAlloc_820_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
lean_object* v___x_817_; uint8_t v___x_818_; lean_object* v___x_819_; 
v___x_817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_817_, 0, v___x_816_);
v___x_818_ = lean_unbox(v_a_806_);
lean_dec(v_a_806_);
v___x_819_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_813_, v___x_818_, v___x_817_, v___f_812_);
return v___x_819_;
}
}
else
{
lean_object* v___x_821_; 
lean_del_object(v___x_808_);
lean_dec(v_a_806_);
lean_dec_ref(v___f_794_);
lean_dec_ref(v_val_793_);
lean_dec_ref(v___f_792_);
lean_dec_ref(v_outbox_791_);
lean_dec_ref(v_ctx_790_);
v___x_821_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_821_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4___boxed(lean_object* v_ctx_823_, lean_object* v_outbox_824_, lean_object* v___f_825_, lean_object* v_val_826_, lean_object* v___f_827_, lean_object* v_x_828_, lean_object* v___y_829_){
_start:
{
lean_object* v_res_830_; 
v_res_830_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4(v_ctx_823_, v_outbox_824_, v___f_825_, v_val_826_, v___f_827_, v_x_828_);
return v_res_830_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8(lean_object* v_outbox_834_, lean_object* v___f_835_, lean_object* v_val_836_, lean_object* v___f_837_, lean_object* v___f_838_, lean_object* v_x_839_){
_start:
{
if (lean_obj_tag(v_x_839_) == 0)
{
lean_object* v_a_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_849_; 
lean_dec_ref(v___f_838_);
lean_dec_ref(v___f_837_);
lean_dec_ref(v_val_836_);
lean_dec_ref(v___f_835_);
lean_dec_ref(v_outbox_834_);
v_a_841_ = lean_ctor_get(v_x_839_, 0);
v_isSharedCheck_849_ = !lean_is_exclusive(v_x_839_);
if (v_isSharedCheck_849_ == 0)
{
v___x_843_ = v_x_839_;
v_isShared_844_ = v_isSharedCheck_849_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_a_841_);
lean_dec(v_x_839_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_849_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_846_; 
if (v_isShared_844_ == 0)
{
v___x_846_ = v___x_843_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_a_841_);
v___x_846_ = v_reuseFailAlloc_848_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_847_; 
v___x_847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_847_, 0, v___x_846_);
return v___x_847_;
}
}
}
else
{
lean_object* v_a_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_870_; 
v_a_850_ = lean_ctor_get(v_x_839_, 0);
v_isSharedCheck_870_ = !lean_is_exclusive(v_x_839_);
if (v_isSharedCheck_870_ == 0)
{
v___x_852_ = v_x_839_;
v_isShared_853_ = v_isSharedCheck_870_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_a_850_);
lean_dec(v_x_839_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_870_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
uint8_t v_stopped_854_; 
v_stopped_854_ = lean_ctor_get_uint8(v_a_850_, sizeof(void*)*2);
if (v_stopped_854_ == 0)
{
lean_object* v_ctx_855_; lean_object* v_watchdog_856_; lean_object* v___f_857_; lean_object* v___f_858_; lean_object* v___x_859_; lean_object* v___f_860_; lean_object* v___x_861_; uint8_t v___x_862_; lean_object* v___x_863_; lean_object* v___x_865_; 
v_ctx_855_ = lean_ctor_get(v_a_850_, 0);
lean_inc_ref_n(v_ctx_855_, 2);
v_watchdog_856_ = lean_ctor_get(v_a_850_, 1);
lean_inc_ref(v_watchdog_856_);
lean_dec(v_a_850_);
lean_inc_ref(v_val_836_);
lean_inc_ref(v_outbox_834_);
v___f_857_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_857_, 0, v_ctx_855_);
lean_closure_set(v___f_857_, 1, v_outbox_834_);
lean_closure_set(v___f_857_, 2, v___f_835_);
lean_closure_set(v___f_857_, 3, v_val_836_);
lean_closure_set(v___f_857_, 4, v___f_837_);
v___f_858_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___closed__0));
v___x_859_ = lean_box(v_stopped_854_);
v___f_860_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7___boxed), 9, 7);
lean_closure_set(v___f_860_, 0, v_ctx_855_);
lean_closure_set(v___f_860_, 1, v_val_836_);
lean_closure_set(v___f_860_, 2, v___f_858_);
lean_closure_set(v___f_860_, 3, v___f_857_);
lean_closure_set(v___f_860_, 4, v_outbox_834_);
lean_closure_set(v___f_860_, 5, v___x_859_);
lean_closure_set(v___f_860_, 6, v___f_838_);
v___x_861_ = lean_unsigned_to_nat(0u);
v___x_862_ = l_Std_Async_Watchdog_hasFired(v_watchdog_856_);
v___x_863_ = lean_box(v___x_862_);
if (v_isShared_853_ == 0)
{
lean_ctor_set(v___x_852_, 0, v___x_863_);
v___x_865_ = v___x_852_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v___x_863_);
v___x_865_ = v_reuseFailAlloc_868_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_866_, 0, v___x_865_);
v___x_867_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_861_, v_stopped_854_, v___x_866_, v___f_860_);
return v___x_867_;
}
}
else
{
lean_object* v___x_869_; 
lean_del_object(v___x_852_);
lean_dec(v_a_850_);
lean_dec_ref(v___f_838_);
lean_dec_ref(v___f_837_);
lean_dec_ref(v_val_836_);
lean_dec_ref(v___f_835_);
lean_dec_ref(v_outbox_834_);
v___x_869_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_869_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___boxed(lean_object* v_outbox_871_, lean_object* v___f_872_, lean_object* v_val_873_, lean_object* v___f_874_, lean_object* v___f_875_, lean_object* v_x_876_, lean_object* v___y_877_){
_start:
{
lean_object* v_res_878_; 
v_res_878_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8(v_outbox_871_, v___f_872_, v_val_873_, v___f_874_, v___f_875_, v_x_876_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9(lean_object* v_outbox_879_, lean_object* v___f_880_, lean_object* v___f_881_, lean_object* v___f_882_, lean_object* v_x_883_){
_start:
{
if (lean_obj_tag(v_x_883_) == 0)
{
lean_object* v_a_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_893_; 
lean_dec_ref(v___f_882_);
lean_dec_ref(v___f_881_);
lean_dec_ref(v___f_880_);
lean_dec_ref(v_outbox_879_);
v_a_885_ = lean_ctor_get(v_x_883_, 0);
v_isSharedCheck_893_ = !lean_is_exclusive(v_x_883_);
if (v_isSharedCheck_893_ == 0)
{
v___x_887_ = v_x_883_;
v_isShared_888_ = v_isSharedCheck_893_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_a_885_);
lean_dec(v_x_883_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_893_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_890_; 
if (v_isShared_888_ == 0)
{
v___x_890_ = v___x_887_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_a_885_);
v___x_890_ = v_reuseFailAlloc_892_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
lean_object* v___x_891_; 
v___x_891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
return v___x_891_;
}
}
}
else
{
lean_object* v_a_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_916_; 
v_a_894_ = lean_ctor_get(v_x_883_, 0);
v_isSharedCheck_916_ = !lean_is_exclusive(v_x_883_);
if (v_isSharedCheck_916_ == 0)
{
v___x_896_ = v_x_883_;
v_isShared_897_ = v_isSharedCheck_916_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_a_894_);
lean_dec(v_x_883_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_916_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
if (lean_obj_tag(v_a_894_) == 1)
{
lean_object* v_val_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_914_; 
v_val_898_ = lean_ctor_get(v_a_894_, 0);
v_isSharedCheck_914_ = !lean_is_exclusive(v_a_894_);
if (v_isSharedCheck_914_ == 0)
{
v___x_900_ = v_a_894_;
v_isShared_901_ = v_isSharedCheck_914_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_val_898_);
lean_dec(v_a_894_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_914_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v_timer_902_; lean_object* v___f_903_; lean_object* v___x_904_; uint8_t v___x_905_; lean_object* v___x_906_; lean_object* v___x_908_; 
v_timer_902_ = lean_ctor_get(v_outbox_879_, 3);
lean_inc(v_timer_902_);
v___f_903_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___boxed), 7, 5);
lean_closure_set(v___f_903_, 0, v_outbox_879_);
lean_closure_set(v___f_903_, 1, v___f_880_);
lean_closure_set(v___f_903_, 2, v_val_898_);
lean_closure_set(v___f_903_, 3, v___f_881_);
lean_closure_set(v___f_903_, 4, v___f_882_);
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = 0;
v___x_906_ = lean_st_ref_get(v_timer_902_);
lean_dec(v_timer_902_);
if (v_isShared_897_ == 0)
{
lean_ctor_set(v___x_896_, 0, v___x_906_);
v___x_908_ = v___x_896_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v___x_906_);
v___x_908_ = v_reuseFailAlloc_913_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
lean_object* v___x_910_; 
if (v_isShared_901_ == 0)
{
lean_ctor_set_tag(v___x_900_, 0);
lean_ctor_set(v___x_900_, 0, v___x_908_);
v___x_910_ = v___x_900_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v___x_908_);
v___x_910_ = v_reuseFailAlloc_912_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
lean_object* v___x_911_; 
v___x_911_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_904_, v___x_905_, v___x_910_, v___f_903_);
return v___x_911_;
}
}
}
}
else
{
lean_object* v___x_915_; 
lean_del_object(v___x_896_);
lean_dec(v_a_894_);
lean_dec_ref(v___f_882_);
lean_dec_ref(v___f_881_);
lean_dec_ref(v___f_880_);
lean_dec_ref(v_outbox_879_);
v___x_915_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_915_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9___boxed(lean_object* v_outbox_917_, lean_object* v___f_918_, lean_object* v___f_919_, lean_object* v___f_920_, lean_object* v_x_921_, lean_object* v___y_922_){
_start:
{
lean_object* v_res_923_; 
v_res_923_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9(v_outbox_917_, v___f_918_, v___f_919_, v___f_920_, v_x_921_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg(lean_object* v_outbox_924_){
_start:
{
lean_object* v___f_926_; lean_object* v___f_927_; lean_object* v___f_928_; lean_object* v___x_929_; uint8_t v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; 
v___f_926_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__0));
v___f_927_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__1));
lean_inc_ref(v_outbox_924_);
v___f_928_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9___boxed), 6, 4);
lean_closure_set(v___f_928_, 0, v_outbox_924_);
lean_closure_set(v___f_928_, 1, v___f_927_);
lean_closure_set(v___f_928_, 2, v___f_926_);
lean_closure_set(v___f_928_, 3, v___f_926_);
v___x_929_ = lean_unsigned_to_nat(0u);
v___x_930_ = 0;
v___x_931_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_924_);
lean_dec_ref(v_outbox_924_);
v___x_932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
v___x_933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
v___x_934_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_929_, v___x_930_, v___x_933_, v___f_928_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___boxed(lean_object* v_outbox_935_, lean_object* v_a_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_935_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle(lean_object* v_00_u03b1_938_, lean_object* v_outbox_939_){
_start:
{
lean_object* v___x_941_; 
v___x_941_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_939_);
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___boxed(lean_object* v_00_u03b1_942_, lean_object* v_outbox_943_, lean_object* v_a_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l_Std_Http_Internal_Outbox_awaitIdle(v_00_u03b1_942_, v_outbox_943_);
return v_res_945_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_failed___redArg(lean_object* v_outbox_946_){
_start:
{
lean_object* v_state_948_; lean_object* v___x_949_; uint8_t v_failed_950_; 
v_state_948_ = lean_ctor_get(v_outbox_946_, 2);
v___x_949_ = lean_st_ref_get(v_state_948_);
v_failed_950_ = lean_ctor_get_uint8(v___x_949_, sizeof(void*)*4 + 1);
lean_dec(v___x_949_);
return v_failed_950_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_failed___redArg___boxed(lean_object* v_outbox_951_, lean_object* v_a_952_){
_start:
{
uint8_t v_res_953_; lean_object* v_r_954_; 
v_res_953_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_951_);
lean_dec_ref(v_outbox_951_);
v_r_954_ = lean_box(v_res_953_);
return v_r_954_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_failed(lean_object* v_00_u03b1_955_, lean_object* v_outbox_956_){
_start:
{
uint8_t v___x_958_; 
v___x_958_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_956_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_failed___boxed(lean_object* v_00_u03b1_959_, lean_object* v_outbox_960_, lean_object* v_a_961_){
_start:
{
uint8_t v_res_962_; lean_object* v_r_963_; 
v_res_962_ = l_Std_Http_Internal_Outbox_failed(v_00_u03b1_959_, v_outbox_960_);
lean_dec_ref(v_outbox_960_);
v_r_963_ = lean_box(v_res_962_);
return v_r_963_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0(lean_object* v_x_964_){
_start:
{
uint8_t v___y_967_; 
if (lean_obj_tag(v_x_964_) == 0)
{
lean_object* v___x_971_; 
v___x_971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_971_, 0, v_x_964_);
return v___x_971_;
}
else
{
lean_object* v_a_972_; uint8_t v___x_973_; 
v_a_972_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_a_972_);
lean_dec_ref_known(v_x_964_, 1);
v___x_973_ = lean_unbox(v_a_972_);
lean_dec(v_a_972_);
if (v___x_973_ == 0)
{
uint8_t v___x_974_; 
v___x_974_ = 1;
v___y_967_ = v___x_974_;
goto v___jp_966_;
}
else
{
uint8_t v___x_975_; 
v___x_975_ = 0;
v___y_967_ = v___x_975_;
goto v___jp_966_;
}
}
v___jp_966_:
{
lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_968_ = lean_box(v___y_967_);
v___x_969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_969_, 0, v___x_968_);
v___x_970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_970_, 0, v___x_969_);
return v___x_970_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0___boxed(lean_object* v_x_976_, lean_object* v___y_977_){
_start:
{
lean_object* v_res_978_; 
v_res_978_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0(v_x_976_);
return v_res_978_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1(lean_object* v_outbox_979_, lean_object* v___f_980_, lean_object* v_x_981_){
_start:
{
if (lean_obj_tag(v_x_981_) == 0)
{
lean_object* v_a_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_991_; 
lean_dec_ref(v___f_980_);
v_a_983_ = lean_ctor_get(v_x_981_, 0);
v_isSharedCheck_991_ = !lean_is_exclusive(v_x_981_);
if (v_isSharedCheck_991_ == 0)
{
v___x_985_ = v_x_981_;
v_isShared_986_ = v_isSharedCheck_991_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_a_983_);
lean_dec(v_x_981_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_991_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v___x_988_; 
if (v_isShared_986_ == 0)
{
v___x_988_ = v___x_985_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v_a_983_);
v___x_988_ = v_reuseFailAlloc_990_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
lean_object* v___x_989_; 
v___x_989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_989_, 0, v___x_988_);
return v___x_989_;
}
}
}
else
{
lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1004_; 
v_isSharedCheck_1004_ = !lean_is_exclusive(v_x_981_);
if (v_isSharedCheck_1004_ == 0)
{
lean_object* v_unused_1005_; 
v_unused_1005_ = lean_ctor_get(v_x_981_, 0);
lean_dec(v_unused_1005_);
v___x_993_ = v_x_981_;
v_isShared_994_ = v_isSharedCheck_1004_;
goto v_resetjp_992_;
}
else
{
lean_dec(v_x_981_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1004_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_995_; uint8_t v___x_996_; uint8_t v___x_997_; lean_object* v___x_998_; lean_object* v___x_1000_; 
v___x_995_ = lean_unsigned_to_nat(0u);
v___x_996_ = 0;
v___x_997_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_979_);
v___x_998_ = lean_box(v___x_997_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 0, v___x_998_);
v___x_1000_ = v___x_993_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v___x_998_);
v___x_1000_ = v_reuseFailAlloc_1003_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_1001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
v___x_1002_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_995_, v___x_996_, v___x_1001_, v___f_980_);
return v___x_1002_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1___boxed(lean_object* v_outbox_1006_, lean_object* v___f_1007_, lean_object* v_x_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1(v_outbox_1006_, v___f_1007_, v_x_1008_);
lean_dec_ref(v_outbox_1006_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg(lean_object* v_outbox_1012_){
_start:
{
lean_object* v___f_1014_; lean_object* v___f_1015_; lean_object* v___x_1016_; uint8_t v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___f_1014_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitWritten___redArg___closed__0));
lean_inc_ref(v_outbox_1012_);
v___f_1015_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1015_, 0, v_outbox_1012_);
lean_closure_set(v___f_1015_, 1, v___f_1014_);
v___x_1016_ = lean_unsigned_to_nat(0u);
v___x_1017_ = 0;
v___x_1018_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_1012_);
v___x_1019_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1016_, v___x_1017_, v___x_1018_, v___f_1015_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___boxed(lean_object* v_outbox_1020_, lean_object* v_a_1021_){
_start:
{
lean_object* v_res_1022_; 
v_res_1022_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg(v_outbox_1020_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten(lean_object* v_00_u03b1_1023_, lean_object* v_outbox_1024_){
_start:
{
lean_object* v___x_1026_; 
v___x_1026_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg(v_outbox_1024_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___boxed(lean_object* v_00_u03b1_1027_, lean_object* v_outbox_1028_, lean_object* v_a_1029_){
_start:
{
lean_object* v_res_1030_; 
v_res_1030_ = l_Std_Http_Internal_Outbox_awaitWritten(v_00_u03b1_1027_, v_outbox_1028_);
return v_res_1030_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___redArg(lean_object* v_outbox_1031_){
_start:
{
lean_object* v_state_1033_; lean_object* v___x_1034_; lean_object* v_queued_1035_; lean_object* v_queuedBytes_1036_; uint8_t v_writing_1037_; uint8_t v_failed_1038_; lean_object* v_error_1039_; lean_object* v_idle_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1049_; 
v_state_1033_ = lean_ctor_get(v_outbox_1031_, 2);
v___x_1034_ = lean_st_ref_take(v_state_1033_);
v_queued_1035_ = lean_ctor_get(v___x_1034_, 0);
v_queuedBytes_1036_ = lean_ctor_get(v___x_1034_, 1);
v_writing_1037_ = lean_ctor_get_uint8(v___x_1034_, sizeof(void*)*4);
v_failed_1038_ = lean_ctor_get_uint8(v___x_1034_, sizeof(void*)*4 + 1);
v_error_1039_ = lean_ctor_get(v___x_1034_, 2);
v_idle_1040_ = lean_ctor_get(v___x_1034_, 3);
v_isSharedCheck_1049_ = !lean_is_exclusive(v___x_1034_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1042_ = v___x_1034_;
v_isShared_1043_ = v_isSharedCheck_1049_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_idle_1040_);
lean_inc(v_error_1039_);
lean_inc(v_queuedBytes_1036_);
lean_inc(v_queued_1035_);
lean_dec(v___x_1034_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1049_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1044_; lean_object* v___x_1046_; 
v___x_1044_ = lean_box(0);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 2, v___x_1044_);
v___x_1046_ = v___x_1042_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v_queued_1035_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v_queuedBytes_1036_);
lean_ctor_set(v_reuseFailAlloc_1048_, 2, v___x_1044_);
lean_ctor_set(v_reuseFailAlloc_1048_, 3, v_idle_1040_);
lean_ctor_set_uint8(v_reuseFailAlloc_1048_, sizeof(void*)*4, v_writing_1037_);
lean_ctor_set_uint8(v_reuseFailAlloc_1048_, sizeof(void*)*4 + 1, v_failed_1038_);
v___x_1046_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
lean_object* v___x_1047_; 
v___x_1047_ = lean_st_ref_put(v_state_1033_, v___x_1046_);
return v_error_1039_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___redArg___boxed(lean_object* v_outbox_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_Std_Http_Internal_Outbox_takeError_x3f___redArg(v_outbox_1050_);
lean_dec_ref(v_outbox_1050_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f(lean_object* v_00_u03b1_1053_, lean_object* v_outbox_1054_){
_start:
{
lean_object* v___x_1056_; 
v___x_1056_ = l_Std_Http_Internal_Outbox_takeError_x3f___redArg(v_outbox_1054_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___boxed(lean_object* v_00_u03b1_1057_, lean_object* v_outbox_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Std_Http_Internal_Outbox_takeError_x3f(v_00_u03b1_1057_, v_outbox_1058_);
lean_dec_ref(v_outbox_1058_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0(lean_object* v_limit_1066_, lean_object* v_outbox_1067_, lean_object* v_x_1068_){
_start:
{
if (lean_obj_tag(v_x_1068_) == 0)
{
lean_object* v_a_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1078_; 
lean_dec_ref(v_outbox_1067_);
v_a_1070_ = lean_ctor_get(v_x_1068_, 0);
v_isSharedCheck_1078_ = !lean_is_exclusive(v_x_1068_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1072_ = v_x_1068_;
v_isShared_1073_ = v_isSharedCheck_1078_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_a_1070_);
lean_dec(v_x_1068_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1078_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1075_; 
if (v_isShared_1073_ == 0)
{
v___x_1075_ = v___x_1072_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v_a_1070_);
v___x_1075_ = v_reuseFailAlloc_1077_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1076_; 
v___x_1076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1075_);
return v___x_1076_;
}
}
}
else
{
lean_object* v_a_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1098_; 
v_a_1079_ = lean_ctor_get(v_x_1068_, 0);
v_isSharedCheck_1098_ = !lean_is_exclusive(v_x_1068_);
if (v_isSharedCheck_1098_ == 0)
{
v___x_1081_ = v_x_1068_;
v_isShared_1082_ = v_isSharedCheck_1098_;
goto v_resetjp_1080_;
}
else
{
lean_inc(v_a_1079_);
lean_dec(v_x_1068_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1098_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
if (lean_obj_tag(v_a_1079_) == 0)
{
lean_object* v___x_1083_; 
lean_del_object(v___x_1081_);
lean_dec_ref(v_outbox_1067_);
v___x_1083_ = ((lean_object*)(l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__1));
return v___x_1083_;
}
else
{
lean_object* v_val_1084_; lean_object* v___x_1086_; uint8_t v_isShared_1087_; uint8_t v_isSharedCheck_1097_; 
v_val_1084_ = lean_ctor_get(v_a_1079_, 0);
v_isSharedCheck_1097_ = !lean_is_exclusive(v_a_1079_);
if (v_isSharedCheck_1097_ == 0)
{
v___x_1086_ = v_a_1079_;
v_isShared_1087_ = v_isSharedCheck_1097_;
goto v_resetjp_1085_;
}
else
{
lean_inc(v_val_1084_);
lean_dec(v_a_1079_);
v___x_1086_ = lean_box(0);
v_isShared_1087_ = v_isSharedCheck_1097_;
goto v_resetjp_1085_;
}
v_resetjp_1085_:
{
uint8_t v___x_1088_; 
v___x_1088_ = lean_nat_dec_le(v_val_1084_, v_limit_1066_);
lean_dec(v_val_1084_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; 
lean_del_object(v___x_1086_);
lean_del_object(v___x_1081_);
v___x_1089_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg(v_outbox_1067_);
return v___x_1089_;
}
else
{
lean_object* v___x_1090_; lean_object* v___x_1092_; 
lean_dec_ref(v_outbox_1067_);
v___x_1090_ = lean_box(v___x_1088_);
if (v_isShared_1082_ == 0)
{
lean_ctor_set(v___x_1081_, 0, v___x_1090_);
v___x_1092_ = v___x_1081_;
goto v_reusejp_1091_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v___x_1090_);
v___x_1092_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1091_;
}
v_reusejp_1091_:
{
lean_object* v___x_1094_; 
if (v_isShared_1087_ == 0)
{
lean_ctor_set_tag(v___x_1086_, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1092_);
v___x_1094_ = v___x_1086_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v___x_1092_);
v___x_1094_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
return v___x_1094_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0___boxed(lean_object* v_limit_1099_, lean_object* v_outbox_1100_, lean_object* v_x_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_Std_Http_Internal_Outbox_push___redArg___lam__0(v_limit_1099_, v_outbox_1100_, v_x_1101_);
lean_dec(v_limit_1099_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg(lean_object* v_inst_1104_, lean_object* v_outbox_1105_, lean_object* v_buffer_1106_, lean_object* v_limit_1107_){
_start:
{
lean_object* v___f_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
lean_inc_ref(v_outbox_1105_);
v___f_1109_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_push___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1109_, 0, v_limit_1107_);
lean_closure_set(v___f_1109_, 1, v_outbox_1105_);
v___x_1110_ = lean_unsigned_to_nat(0u);
v___x_1111_ = 0;
v___x_1112_ = l_Std_Http_Internal_Outbox_send___redArg(v_inst_1104_, v_outbox_1105_, v_buffer_1106_);
v___x_1113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1112_);
v___x_1114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1114_, 0, v___x_1113_);
v___x_1115_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1110_, v___x_1111_, v___x_1114_, v___f_1109_);
return v___x_1115_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___boxed(lean_object* v_inst_1116_, lean_object* v_outbox_1117_, lean_object* v_buffer_1118_, lean_object* v_limit_1119_, lean_object* v_a_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_Std_Http_Internal_Outbox_push___redArg(v_inst_1116_, v_outbox_1117_, v_buffer_1118_, v_limit_1119_);
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push(lean_object* v_00_u03b1_1122_, lean_object* v_inst_1123_, lean_object* v_outbox_1124_, lean_object* v_buffer_1125_, lean_object* v_limit_1126_){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Std_Http_Internal_Outbox_push___redArg(v_inst_1123_, v_outbox_1124_, v_buffer_1125_, v_limit_1126_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___boxed(lean_object* v_00_u03b1_1129_, lean_object* v_inst_1130_, lean_object* v_outbox_1131_, lean_object* v_buffer_1132_, lean_object* v_limit_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Std_Http_Internal_Outbox_push(v_00_u03b1_1129_, v_inst_1130_, v_outbox_1131_, v_buffer_1132_, v_limit_1133_);
return v_res_1135_;
}
}
lean_object* runtime_initialize_Std_Http_Transport(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_Watchdog(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Transport_Outbox(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Http_Transport(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_Watchdog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Transport_Outbox(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Http_Transport(uint8_t builtin);
lean_object* initialize_Std_Async_Watchdog(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Transport_Outbox(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Http_Transport(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_Watchdog(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Transport_Outbox(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Transport_Outbox(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Transport_Outbox(builtin);
}
#ifdef __cplusplus
}
#endif
