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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Std_Async_Watchdog_arm(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_usize_sub(size_t, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t l_Std_Async_Watchdog_disarm(lean_object*);
lean_object* l_Std_CancellationContext_new();
lean_object* l_Std_Async_Watchdog_new(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new___boxed(lean_object*);
static const lean_ctor_object l_Std_Http_Internal_Outbox_new___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_Internal_Outbox_new___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_new___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0_value),((lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0_value)}};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__0 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__1 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0_value),((lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__1_value)}};
static const lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__2 = (const lean_object*)&l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Internal_Outbox_send___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Internal_Outbox_send___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_send___redArg___closed__0_value;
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
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg(lean_object* v_socket_29_, lean_object* v_writeTimeout_30_, lean_object* v_maxWriteBytes_31_){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_33_ = ((lean_object*)(l_Std_Http_Internal_Outbox_new___redArg___closed__0));
v___x_34_ = lean_st_mk_ref(v___x_33_);
v___x_35_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
if (lean_obj_tag(v___x_35_) == 0)
{
lean_object* v_a_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_45_; 
v_a_36_ = lean_ctor_get(v___x_35_, 0);
v_isSharedCheck_45_ = !lean_is_exclusive(v___x_35_);
if (v_isSharedCheck_45_ == 0)
{
v___x_38_ = v___x_35_;
v_isShared_39_ = v_isSharedCheck_45_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_a_36_);
lean_dec(v___x_35_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_45_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_43_; 
v___x_40_ = lean_st_mk_ref(v_a_36_);
v___x_41_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_41_, 0, v_socket_29_);
lean_ctor_set(v___x_41_, 1, v_writeTimeout_30_);
lean_ctor_set(v___x_41_, 2, v_maxWriteBytes_31_);
lean_ctor_set(v___x_41_, 3, v___x_34_);
lean_ctor_set(v___x_41_, 4, v___x_40_);
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 0, v___x_41_);
v___x_43_ = v___x_38_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v___x_41_);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
return v___x_43_;
}
}
}
else
{
lean_object* v_a_46_; lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_53_; 
lean_dec(v___x_34_);
lean_dec(v_maxWriteBytes_31_);
lean_dec(v_writeTimeout_30_);
lean_dec(v_socket_29_);
v_a_46_ = lean_ctor_get(v___x_35_, 0);
v_isSharedCheck_53_ = !lean_is_exclusive(v___x_35_);
if (v_isSharedCheck_53_ == 0)
{
v___x_48_ = v___x_35_;
v_isShared_49_ = v_isSharedCheck_53_;
goto v_resetjp_47_;
}
else
{
lean_inc(v_a_46_);
lean_dec(v___x_35_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_53_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___x_51_; 
if (v_isShared_49_ == 0)
{
v___x_51_ = v___x_48_;
goto v_reusejp_50_;
}
else
{
lean_object* v_reuseFailAlloc_52_; 
v_reuseFailAlloc_52_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_52_, 0, v_a_46_);
v___x_51_ = v_reuseFailAlloc_52_;
goto v_reusejp_50_;
}
v_reusejp_50_:
{
return v___x_51_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg___boxed(lean_object* v_socket_54_, lean_object* v_writeTimeout_55_, lean_object* v_maxWriteBytes_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Std_Http_Internal_Outbox_new___redArg(v_socket_54_, v_writeTimeout_55_, v_maxWriteBytes_56_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new(lean_object* v_00_u03b1_59_, lean_object* v_socket_60_, lean_object* v_writeTimeout_61_, lean_object* v_maxWriteBytes_62_){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = l_Std_Http_Internal_Outbox_new___redArg(v_socket_60_, v_writeTimeout_61_, v_maxWriteBytes_62_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___boxed(lean_object* v_00_u03b1_65_, lean_object* v_socket_66_, lean_object* v_writeTimeout_67_, lean_object* v_maxWriteBytes_68_, lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Std_Http_Internal_Outbox_new(v_00_u03b1_65_, v_socket_66_, v_writeTimeout_67_, v_maxWriteBytes_68_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___redArg(lean_object* v_outbox_71_){
_start:
{
lean_object* v_timer_73_; lean_object* v___x_74_; lean_object* v_ctx_75_; lean_object* v_watchdog_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_87_; 
v_timer_73_ = lean_ctor_get(v_outbox_71_, 4);
v___x_74_ = lean_st_ref_take(v_timer_73_);
v_ctx_75_ = lean_ctor_get(v___x_74_, 0);
v_watchdog_76_ = lean_ctor_get(v___x_74_, 1);
v_isSharedCheck_87_ = !lean_is_exclusive(v___x_74_);
if (v_isSharedCheck_87_ == 0)
{
v___x_78_ = v___x_74_;
v_isShared_79_ = v_isSharedCheck_87_;
goto v_resetjp_77_;
}
else
{
lean_inc(v_watchdog_76_);
lean_inc(v_ctx_75_);
lean_dec(v___x_74_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_87_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
uint8_t v___x_80_; lean_object* v___x_82_; 
v___x_80_ = 1;
lean_inc_ref(v_ctx_75_);
if (v_isShared_79_ == 0)
{
v___x_82_ = v___x_78_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v_ctx_75_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v_watchdog_76_);
v___x_82_ = v_reuseFailAlloc_86_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
lean_ctor_set_uint8(v___x_82_, sizeof(void*)*2, v___x_80_);
v___x_83_ = lean_st_ref_put(v_timer_73_, v___x_82_);
v___x_84_ = lean_box(2);
v___x_85_ = l_Std_CancellationContext_cancel(v_ctx_75_, v___x_84_);
return v___x_85_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___redArg___boxed(lean_object* v_outbox_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
v_res_90_ = l_Std_Http_Internal_Outbox_stop___redArg(v_outbox_88_);
lean_dec_ref(v_outbox_88_);
return v_res_90_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop(lean_object* v_00_u03b1_91_, lean_object* v_outbox_92_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = l_Std_Http_Internal_Outbox_stop___redArg(v_outbox_92_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___boxed(lean_object* v_00_u03b1_95_, lean_object* v_outbox_96_, lean_object* v_a_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l_Std_Http_Internal_Outbox_stop(v_00_u03b1_95_, v_outbox_96_);
lean_dec_ref(v_outbox_96_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(lean_object* v_outbox_99_){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
if (lean_obj_tag(v___x_101_) == 0)
{
lean_object* v_a_102_; lean_object* v_timer_103_; lean_object* v___x_104_; uint8_t v_fst_106_; lean_object* v_snd_107_; uint8_t v_stopped_113_; 
v_a_102_ = lean_ctor_get(v___x_101_, 0);
lean_inc(v_a_102_);
lean_dec_ref_known(v___x_101_, 1);
v_timer_103_ = lean_ctor_get(v_outbox_99_, 4);
v___x_104_ = lean_st_ref_take(v_timer_103_);
v_stopped_113_ = lean_ctor_get_uint8(v___x_104_, sizeof(void*)*2);
if (v_stopped_113_ == 0)
{
uint8_t v___x_114_; 
lean_dec(v___x_104_);
v___x_114_ = 1;
lean_inc(v_a_102_);
v_fst_106_ = v___x_114_;
v_snd_107_ = v_a_102_;
goto v___jp_105_;
}
else
{
uint8_t v___x_115_; 
v___x_115_ = 0;
v_fst_106_ = v___x_115_;
v_snd_107_ = v___x_104_;
goto v___jp_105_;
}
v___jp_105_:
{
lean_object* v___x_108_; 
v___x_108_ = lean_st_ref_put(v_timer_103_, v_snd_107_);
if (v_fst_106_ == 0)
{
lean_object* v_ctx_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v_ctx_109_ = lean_ctor_get(v_a_102_, 0);
lean_inc_ref(v_ctx_109_);
lean_dec(v_a_102_);
v___x_110_ = lean_box(2);
v___x_111_ = l_Std_CancellationContext_cancel(v_ctx_109_, v___x_110_);
return v___x_111_;
}
else
{
lean_object* v___x_112_; 
lean_dec(v_a_102_);
v___x_112_ = lean_box(0);
return v___x_112_;
}
}
}
else
{
lean_object* v___x_116_; 
lean_dec_ref_known(v___x_101_, 1);
v___x_116_ = lean_box(0);
return v___x_116_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg___boxed(lean_object* v_outbox_117_, lean_object* v_a_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(v_outbox_117_);
lean_dec_ref(v_outbox_117_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew(lean_object* v_00_u03b1_120_, lean_object* v_outbox_121_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(v_outbox_121_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___boxed(lean_object* v_00_u03b1_124_, lean_object* v_outbox_125_, lean_object* v_a_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew(v_00_u03b1_124_, v_outbox_125_);
lean_dec_ref(v_outbox_125_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(lean_object* v_as_128_, size_t v_i_129_, size_t v_stop_130_, lean_object* v_b_131_){
_start:
{
uint8_t v___x_132_; 
v___x_132_ = lean_usize_dec_eq(v_i_129_, v_stop_130_);
if (v___x_132_ == 0)
{
size_t v___x_133_; size_t v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_133_ = ((size_t)1ULL);
v___x_134_ = lean_usize_sub(v_i_129_, v___x_133_);
v___x_135_ = lean_array_uget_borrowed(v_as_128_, v___x_134_);
v___x_136_ = l_Array_append___redArg(v_b_131_, v___x_135_);
v_i_129_ = v___x_134_;
v_b_131_ = v___x_136_;
goto _start;
}
else
{
return v_b_131_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0___boxed(lean_object* v_as_138_, lean_object* v_i_139_, lean_object* v_stop_140_, lean_object* v_b_141_){
_start:
{
size_t v_i_boxed_142_; size_t v_stop_boxed_143_; lean_object* v_res_144_; 
v_i_boxed_142_ = lean_unbox_usize(v_i_139_);
lean_dec(v_i_139_);
v_stop_boxed_143_ = lean_unbox_usize(v_stop_140_);
lean_dec(v_stop_140_);
v_res_144_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(v_as_138_, v_i_boxed_142_, v_stop_boxed_143_, v_b_141_);
lean_dec_ref(v_as_138_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0(lean_object* v_init_145_, lean_object* v_l_146_){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_147_ = lean_array_mk(v_l_146_);
v___x_148_ = lean_array_get_size(v___x_147_);
v___x_149_ = lean_unsigned_to_nat(0u);
v___x_150_ = lean_nat_dec_lt(v___x_149_, v___x_148_);
if (v___x_150_ == 0)
{
lean_dec_ref(v___x_147_);
return v_init_145_;
}
else
{
size_t v___x_151_; size_t v___x_152_; lean_object* v___x_153_; 
v___x_151_ = lean_usize_of_nat(v___x_148_);
v___x_152_ = ((size_t)0ULL);
v___x_153_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(v___x_147_, v___x_151_, v___x_152_, v_init_145_);
lean_dec_ref(v___x_147_);
return v___x_153_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued(lean_object* v_x_156_){
_start:
{
lean_object* v_batches_158_; 
if (lean_obj_tag(v_x_156_) == 1)
{
lean_object* v_tail_161_; 
v_tail_161_ = lean_ctor_get(v_x_156_, 1);
if (lean_obj_tag(v_tail_161_) == 0)
{
lean_object* v_head_162_; 
v_head_162_ = lean_ctor_get(v_x_156_, 0);
lean_inc(v_head_162_);
lean_dec_ref_known(v_x_156_, 2);
return v_head_162_;
}
else
{
v_batches_158_ = v_x_156_;
goto v___jp_157_;
}
}
else
{
v_batches_158_ = v_x_156_;
goto v___jp_157_;
}
v___jp_157_:
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_160_ = l_List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0(v___x_159_, v_batches_158_);
return v___x_160_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0(lean_object* v_val_163_, lean_object* v_as_164_, size_t v_i_165_, size_t v_stop_166_, lean_object* v_b_167_){
_start:
{
lean_object* v___y_169_; uint8_t v___x_173_; 
v___x_173_ = lean_usize_dec_eq(v_i_165_, v_stop_166_);
if (v___x_173_ == 0)
{
lean_object* v_snd_174_; lean_object* v_fst_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_211_; 
v_snd_174_ = lean_ctor_get(v_b_167_, 1);
v_fst_175_ = lean_ctor_get(v_b_167_, 0);
v_isSharedCheck_211_ = !lean_is_exclusive(v_b_167_);
if (v_isSharedCheck_211_ == 0)
{
v___x_177_ = v_b_167_;
v_isShared_178_ = v_isSharedCheck_211_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_snd_174_);
lean_inc(v_fst_175_);
lean_dec(v_b_167_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_211_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v_fst_179_; lean_object* v_snd_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_210_; 
v_fst_179_ = lean_ctor_get(v_snd_174_, 0);
v_snd_180_ = lean_ctor_get(v_snd_174_, 1);
v_isSharedCheck_210_ = !lean_is_exclusive(v_snd_174_);
if (v_isSharedCheck_210_ == 0)
{
v___x_182_ = v_snd_174_;
v_isShared_183_ = v_isSharedCheck_210_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_snd_180_);
lean_inc(v_fst_179_);
lean_dec(v_snd_174_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_210_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_184_; lean_object* v___x_193_; lean_object* v___x_194_; uint8_t v___x_195_; 
v___x_184_ = lean_array_uget_borrowed(v_as_164_, v_i_165_);
v___x_193_ = lean_array_get_size(v_fst_179_);
v___x_194_ = lean_unsigned_to_nat(0u);
v___x_195_ = lean_nat_dec_eq(v___x_193_, v___x_194_);
if (v___x_195_ == 0)
{
goto v___jp_185_;
}
else
{
uint8_t v___x_196_; 
v___x_196_ = lean_nat_dec_le(v_val_163_, v_snd_180_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; 
lean_del_object(v___x_182_);
lean_del_object(v___x_177_);
v___x_197_ = lean_byte_array_size(v___x_184_);
v___x_198_ = lean_nat_add(v_snd_180_, v___x_197_);
v___x_199_ = lean_nat_dec_le(v___x_198_, v_val_163_);
if (v___x_199_ == 0)
{
lean_object* v_cut_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
lean_dec(v___x_198_);
v_cut_200_ = lean_nat_sub(v_val_163_, v_snd_180_);
lean_dec(v_snd_180_);
v___x_201_ = l_ByteArray_extract(v___x_184_, v___x_194_, v_cut_200_);
v___x_202_ = lean_array_push(v_fst_175_, v___x_201_);
v___x_203_ = l_ByteArray_extract(v___x_184_, v_cut_200_, v___x_197_);
lean_dec(v_cut_200_);
v___x_204_ = lean_array_push(v_fst_179_, v___x_203_);
lean_inc(v_val_163_);
v___x_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v_val_163_);
v___x_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_202_);
lean_ctor_set(v___x_206_, 1, v___x_205_);
v___y_169_ = v___x_206_;
goto v___jp_168_;
}
else
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
lean_dec(v_snd_180_);
lean_inc(v___x_184_);
v___x_207_ = lean_array_push(v_fst_175_, v___x_184_);
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v_fst_179_);
lean_ctor_set(v___x_208_, 1, v___x_198_);
v___x_209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_209_, 0, v___x_207_);
lean_ctor_set(v___x_209_, 1, v___x_208_);
v___y_169_ = v___x_209_;
goto v___jp_168_;
}
}
else
{
goto v___jp_185_;
}
}
v___jp_185_:
{
lean_object* v___x_186_; lean_object* v___x_188_; 
lean_inc(v___x_184_);
v___x_186_ = lean_array_push(v_fst_179_, v___x_184_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_186_);
v___x_188_ = v___x_182_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v_snd_180_);
v___x_188_ = v_reuseFailAlloc_192_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
lean_object* v___x_190_; 
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 1, v___x_188_);
v___x_190_ = v___x_177_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v_fst_175_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v___x_188_);
v___x_190_ = v_reuseFailAlloc_191_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
v___y_169_ = v___x_190_;
goto v___jp_168_;
}
}
}
}
}
}
else
{
lean_dec(v_val_163_);
return v_b_167_;
}
v___jp_168_:
{
size_t v___x_170_; size_t v___x_171_; 
v___x_170_ = ((size_t)1ULL);
v___x_171_ = lean_usize_add(v_i_165_, v___x_170_);
v_i_165_ = v___x_171_;
v_b_167_ = v___y_169_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0___boxed(lean_object* v_val_212_, lean_object* v_as_213_, lean_object* v_i_214_, lean_object* v_stop_215_, lean_object* v_b_216_){
_start:
{
size_t v_i_boxed_217_; size_t v_stop_boxed_218_; lean_object* v_res_219_; 
v_i_boxed_217_ = lean_unbox_usize(v_i_214_);
lean_dec(v_i_214_);
v_stop_boxed_218_ = lean_unbox_usize(v_stop_215_);
lean_dec(v_stop_215_);
v_res_219_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0(v_val_212_, v_as_213_, v_i_boxed_217_, v_stop_boxed_218_, v_b_216_);
lean_dec_ref(v_as_213_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split(lean_object* v_limit_228_, lean_object* v_data_229_){
_start:
{
if (lean_obj_tag(v_limit_228_) == 0)
{
lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_230_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_231_, 0, v_data_229_);
lean_ctor_set(v___x_231_, 1, v___x_230_);
return v___x_231_;
}
else
{
lean_object* v_val_232_; lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
v_val_232_ = lean_ctor_get(v_limit_228_, 0);
lean_inc(v_val_232_);
lean_dec_ref_known(v_limit_228_, 1);
v___x_233_ = lean_unsigned_to_nat(0u);
v___x_234_ = lean_array_get_size(v_data_229_);
v___x_235_ = lean_nat_dec_lt(v___x_233_, v___x_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; 
lean_dec(v_val_232_);
lean_dec_ref(v_data_229_);
v___x_236_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__0));
return v___x_236_;
}
else
{
lean_object* v___x_237_; size_t v___x_238_; size_t v___x_239_; lean_object* v___x_240_; lean_object* v_snd_241_; lean_object* v_fst_242_; lean_object* v_fst_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_250_; 
v___x_237_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__2));
v___x_238_ = ((size_t)0ULL);
v___x_239_ = lean_usize_of_nat(v___x_234_);
v___x_240_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0(v_val_232_, v_data_229_, v___x_238_, v___x_239_, v___x_237_);
lean_dec_ref(v_data_229_);
v_snd_241_ = lean_ctor_get(v___x_240_, 1);
lean_inc(v_snd_241_);
v_fst_242_ = lean_ctor_get(v___x_240_, 0);
lean_inc(v_fst_242_);
lean_dec_ref(v___x_240_);
v_fst_243_ = lean_ctor_get(v_snd_241_, 0);
v_isSharedCheck_250_ = !lean_is_exclusive(v_snd_241_);
if (v_isSharedCheck_250_ == 0)
{
lean_object* v_unused_251_; 
v_unused_251_ = lean_ctor_get(v_snd_241_, 1);
lean_dec(v_unused_251_);
v___x_245_ = v_snd_241_;
v_isShared_246_ = v_isSharedCheck_250_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_fst_243_);
lean_dec(v_snd_241_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_250_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v___x_248_; 
if (v_isShared_246_ == 0)
{
lean_ctor_set(v___x_245_, 1, v_fst_243_);
lean_ctor_set(v___x_245_, 0, v_fst_242_);
v___x_248_ = v___x_245_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_fst_242_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_fst_243_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0(lean_object* v_as_252_, size_t v_i_253_, size_t v_stop_254_, lean_object* v_b_255_){
_start:
{
uint8_t v___x_256_; 
v___x_256_ = lean_usize_dec_eq(v_i_253_, v_stop_254_);
if (v___x_256_ == 0)
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; size_t v___x_260_; size_t v___x_261_; 
v___x_257_ = lean_array_uget_borrowed(v_as_252_, v_i_253_);
v___x_258_ = lean_byte_array_size(v___x_257_);
v___x_259_ = lean_nat_add(v_b_255_, v___x_258_);
lean_dec(v_b_255_);
v___x_260_ = ((size_t)1ULL);
v___x_261_ = lean_usize_add(v_i_253_, v___x_260_);
v_i_253_ = v___x_261_;
v_b_255_ = v___x_259_;
goto _start;
}
else
{
return v_b_255_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0___boxed(lean_object* v_as_263_, lean_object* v_i_264_, lean_object* v_stop_265_, lean_object* v_b_266_){
_start:
{
size_t v_i_boxed_267_; size_t v_stop_boxed_268_; lean_object* v_res_269_; 
v_i_boxed_267_ = lean_unbox_usize(v_i_264_);
lean_dec(v_i_264_);
v_stop_boxed_268_ = lean_unbox_usize(v_stop_265_);
lean_dec(v_stop_265_);
v_res_269_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0(v_as_263_, v_i_boxed_267_, v_stop_boxed_268_, v_b_266_);
lean_dec_ref(v_as_263_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize(lean_object* v_data_270_){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v___x_273_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v___x_272_ = lean_array_get_size(v_data_270_);
v___x_273_ = lean_nat_dec_lt(v___x_271_, v___x_272_);
if (v___x_273_ == 0)
{
return v___x_271_;
}
else
{
size_t v___x_274_; size_t v___x_275_; lean_object* v___x_276_; 
v___x_274_ = ((size_t)0ULL);
v___x_275_ = lean_usize_of_nat(v___x_272_);
v___x_276_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0(v_data_270_, v___x_274_, v___x_275_, v___x_271_);
return v___x_276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize___boxed(lean_object* v_data_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize(v_data_277_);
lean_dec_ref(v_data_277_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0(lean_object* v_timer_279_, lean_object* v_writeTimeout_280_, lean_object* v_inst_281_, lean_object* v_outbox_282_, lean_object* v_state_283_, lean_object* v_maxWriteBytes_284_, lean_object* v_result_285_){
_start:
{
lean_object* v___y_288_; lean_object* v_fst_299_; lean_object* v_snd_300_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v___y_311_; lean_object* v___y_312_; uint8_t v___y_313_; uint8_t v___y_314_; lean_object* v___y_315_; lean_object* v___x_382_; lean_object* v_watchdog_383_; uint8_t v___x_384_; 
v___x_382_ = lean_st_ref_get(v_timer_279_);
v_watchdog_383_ = lean_ctor_get(v___x_382_, 1);
lean_inc_ref(v_watchdog_383_);
lean_dec(v___x_382_);
v___x_384_ = l_Std_Async_Watchdog_disarm(v_watchdog_383_);
if (v___x_384_ == 0)
{
goto v___jp_318_;
}
else
{
lean_object* v___x_385_; 
v___x_385_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(v_outbox_282_);
goto v___jp_318_;
}
v___jp_287_:
{
lean_object* v___x_289_; lean_object* v___x_290_; uint8_t v___x_291_; 
v___x_289_ = lean_array_get_size(v___y_288_);
v___x_290_ = lean_unsigned_to_nat(0u);
v___x_291_ = lean_nat_dec_eq(v___x_289_, v___x_290_);
if (v___x_291_ == 0)
{
lean_object* v___x_292_; lean_object* v_watchdog_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_292_ = lean_st_ref_get(v_timer_279_);
v_watchdog_293_ = lean_ctor_get(v___x_292_, 1);
lean_inc_ref(v_watchdog_293_);
lean_dec(v___x_292_);
v___x_294_ = lean_nat_to_int(v_writeTimeout_280_);
v___x_295_ = l_Std_Async_Watchdog_arm(v_watchdog_293_, v___x_294_);
lean_dec(v___x_294_);
lean_dec_ref(v_watchdog_293_);
v___x_296_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_281_, v_outbox_282_, v___y_288_);
return v___x_296_;
}
else
{
lean_object* v___x_297_; 
lean_dec_ref(v___y_288_);
lean_dec_ref(v_outbox_282_);
lean_dec_ref(v_inst_281_);
lean_dec(v_writeTimeout_280_);
v___x_297_ = lean_box(0);
return v___x_297_;
}
}
v___jp_298_:
{
lean_object* v___x_301_; lean_object* v_snd_302_; 
v___x_301_ = lean_st_ref_put(v_state_283_, v_snd_300_);
v_snd_302_ = lean_ctor_get(v_fst_299_, 1);
if (lean_obj_tag(v_snd_302_) == 1)
{
lean_object* v_fst_303_; lean_object* v_val_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
lean_inc_ref(v_snd_302_);
v_fst_303_ = lean_ctor_get(v_fst_299_, 0);
lean_inc(v_fst_303_);
lean_dec_ref(v_fst_299_);
v_val_304_ = lean_ctor_get(v_snd_302_, 0);
lean_inc(v_val_304_);
lean_dec_ref_known(v_snd_302_, 1);
v___x_305_ = lean_box(0);
v___x_306_ = lean_io_promise_resolve(v___x_305_, v_val_304_);
lean_dec(v_val_304_);
v___y_288_ = v_fst_303_;
goto v___jp_287_;
}
else
{
lean_object* v_fst_307_; 
v_fst_307_ = lean_ctor_get(v_fst_299_, 0);
lean_inc(v_fst_307_);
lean_dec_ref(v_fst_299_);
v___y_288_ = v_fst_307_;
goto v___jp_287_;
}
}
v___jp_308_:
{
lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_316_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize(v___y_310_);
lean_dec_ref(v___y_310_);
v___x_317_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_317_, 0, v___y_315_);
lean_ctor_set(v___x_317_, 1, v___x_316_);
lean_ctor_set(v___x_317_, 2, v___y_312_);
lean_ctor_set(v___x_317_, 3, v___y_309_);
lean_ctor_set_uint8(v___x_317_, sizeof(void*)*4, v___y_313_);
lean_ctor_set_uint8(v___x_317_, sizeof(void*)*4 + 1, v___y_314_);
v_fst_299_ = v___y_311_;
v_snd_300_ = v___x_317_;
goto v___jp_298_;
}
v___jp_318_:
{
lean_object* v___x_319_; 
v___x_319_ = lean_st_ref_take(v_state_283_);
if (lean_obj_tag(v_result_285_) == 0)
{
lean_object* v_a_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_345_; 
lean_dec(v_maxWriteBytes_284_);
v_a_320_ = lean_ctor_get(v_result_285_, 0);
v_isSharedCheck_345_ = !lean_is_exclusive(v_result_285_);
if (v_isSharedCheck_345_ == 0)
{
v___x_322_ = v_result_285_;
v_isShared_323_ = v_isSharedCheck_345_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_a_320_);
lean_dec(v_result_285_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_345_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v_idle_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_341_; 
v_idle_324_ = lean_ctor_get(v___x_319_, 3);
v_isSharedCheck_341_ = !lean_is_exclusive(v___x_319_);
if (v_isSharedCheck_341_ == 0)
{
lean_object* v_unused_342_; lean_object* v_unused_343_; lean_object* v_unused_344_; 
v_unused_342_ = lean_ctor_get(v___x_319_, 2);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v___x_319_, 1);
lean_dec(v_unused_343_);
v_unused_344_ = lean_ctor_get(v___x_319_, 0);
lean_dec(v_unused_344_);
v___x_326_ = v___x_319_;
v_isShared_327_ = v_isSharedCheck_341_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_idle_324_);
lean_dec(v___x_319_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_341_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; uint8_t v___x_332_; uint8_t v___x_333_; lean_object* v___x_335_; 
v___x_328_ = lean_unsigned_to_nat(0u);
v___x_329_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
lean_ctor_set(v___x_330_, 1, v_idle_324_);
v___x_331_ = lean_box(0);
v___x_332_ = 0;
v___x_333_ = 1;
if (v_isShared_323_ == 0)
{
lean_ctor_set_tag(v___x_322_, 1);
v___x_335_ = v___x_322_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v_a_320_);
v___x_335_ = v_reuseFailAlloc_340_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_336_ = lean_box(0);
if (v_isShared_327_ == 0)
{
lean_ctor_set(v___x_326_, 3, v___x_336_);
lean_ctor_set(v___x_326_, 2, v___x_335_);
lean_ctor_set(v___x_326_, 1, v___x_328_);
lean_ctor_set(v___x_326_, 0, v___x_331_);
v___x_338_ = v___x_326_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_331_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v___x_328_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v___x_335_);
lean_ctor_set(v_reuseFailAlloc_339_, 3, v___x_336_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_ctor_set_uint8(v___x_338_, sizeof(void*)*4, v___x_332_);
lean_ctor_set_uint8(v___x_338_, sizeof(void*)*4 + 1, v___x_333_);
v_fst_299_ = v___x_330_;
v_snd_300_ = v___x_338_;
goto v___jp_298_;
}
}
}
}
}
else
{
lean_object* v_queued_346_; lean_object* v_queuedBytes_347_; uint8_t v_writing_348_; uint8_t v_failed_349_; lean_object* v_error_350_; lean_object* v_idle_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_381_; 
lean_dec_ref_known(v_result_285_, 1);
v_queued_346_ = lean_ctor_get(v___x_319_, 0);
v_queuedBytes_347_ = lean_ctor_get(v___x_319_, 1);
v_writing_348_ = lean_ctor_get_uint8(v___x_319_, sizeof(void*)*4);
v_failed_349_ = lean_ctor_get_uint8(v___x_319_, sizeof(void*)*4 + 1);
v_error_350_ = lean_ctor_get(v___x_319_, 2);
v_idle_351_ = lean_ctor_get(v___x_319_, 3);
v_isSharedCheck_381_ = !lean_is_exclusive(v___x_319_);
if (v_isSharedCheck_381_ == 0)
{
v___x_353_ = v___x_319_;
v_isShared_354_ = v_isSharedCheck_381_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_idle_351_);
lean_inc(v_error_350_);
lean_inc(v_queuedBytes_347_);
lean_inc(v_queued_346_);
lean_dec(v___x_319_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_381_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
uint8_t v___x_355_; 
v___x_355_ = l_List_isEmpty___redArg(v_queued_346_);
if (v___x_355_ == 0)
{
lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v_fst_358_; lean_object* v_snd_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_373_; 
lean_del_object(v___x_353_);
lean_dec(v_queuedBytes_347_);
v___x_356_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued(v_queued_346_);
v___x_357_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split(v_maxWriteBytes_284_, v___x_356_);
v_fst_358_ = lean_ctor_get(v___x_357_, 0);
v_snd_359_ = lean_ctor_get(v___x_357_, 1);
v_isSharedCheck_373_ = !lean_is_exclusive(v___x_357_);
if (v_isSharedCheck_373_ == 0)
{
v___x_361_ = v___x_357_;
v_isShared_362_ = v_isSharedCheck_373_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_snd_359_);
lean_inc(v_fst_358_);
lean_dec(v___x_357_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_373_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
lean_object* v___x_363_; lean_object* v___x_365_; 
v___x_363_ = lean_box(0);
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 1, v___x_363_);
v___x_365_ = v___x_361_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v_fst_358_);
lean_ctor_set(v_reuseFailAlloc_372_, 1, v___x_363_);
v___x_365_ = v_reuseFailAlloc_372_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v___x_368_; 
v___x_366_ = lean_array_get_size(v_snd_359_);
v___x_367_ = lean_unsigned_to_nat(0u);
v___x_368_ = lean_nat_dec_eq(v___x_366_, v___x_367_);
if (v___x_368_ == 0)
{
lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_369_ = lean_box(0);
lean_inc(v_snd_359_);
v___x_370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_370_, 0, v_snd_359_);
lean_ctor_set(v___x_370_, 1, v___x_369_);
v___y_309_ = v_idle_351_;
v___y_310_ = v_snd_359_;
v___y_311_ = v___x_365_;
v___y_312_ = v_error_350_;
v___y_313_ = v_writing_348_;
v___y_314_ = v_failed_349_;
v___y_315_ = v___x_370_;
goto v___jp_308_;
}
else
{
lean_object* v___x_371_; 
v___x_371_ = lean_box(0);
v___y_309_ = v_idle_351_;
v___y_310_ = v_snd_359_;
v___y_311_ = v___x_365_;
v___y_312_ = v_error_350_;
v___y_313_ = v_writing_348_;
v___y_314_ = v_failed_349_;
v___y_315_ = v___x_371_;
goto v___jp_308_;
}
}
}
}
else
{
lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; lean_object* v___x_377_; lean_object* v___x_379_; 
lean_dec(v_maxWriteBytes_284_);
v___x_374_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
lean_ctor_set(v___x_375_, 1, v_idle_351_);
v___x_376_ = 0;
v___x_377_ = lean_box(0);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 3, v___x_377_);
v___x_379_ = v___x_353_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_queued_346_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_queuedBytes_347_);
lean_ctor_set(v_reuseFailAlloc_380_, 2, v_error_350_);
lean_ctor_set(v_reuseFailAlloc_380_, 3, v___x_377_);
lean_ctor_set_uint8(v_reuseFailAlloc_380_, sizeof(void*)*4 + 1, v_failed_349_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
lean_ctor_set_uint8(v___x_379_, sizeof(void*)*4, v___x_376_);
v_fst_299_ = v___x_375_;
v_snd_300_ = v___x_379_;
goto v___jp_298_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0___boxed(lean_object* v_timer_386_, lean_object* v_writeTimeout_387_, lean_object* v_inst_388_, lean_object* v_outbox_389_, lean_object* v_state_390_, lean_object* v_maxWriteBytes_391_, lean_object* v_result_392_, lean_object* v___y_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0(v_timer_386_, v_writeTimeout_387_, v_inst_388_, v_outbox_389_, v_state_390_, v_maxWriteBytes_391_, v_result_392_);
lean_dec(v_state_390_);
lean_dec(v_timer_386_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(lean_object* v_inst_395_, lean_object* v_outbox_396_, lean_object* v_data_397_){
_start:
{
lean_object* v_sendAll_399_; lean_object* v_socket_400_; lean_object* v_writeTimeout_401_; lean_object* v_maxWriteBytes_402_; lean_object* v_state_403_; lean_object* v_timer_404_; lean_object* v___f_405_; lean_object* v_val_407_; lean_object* v___x_411_; 
v_sendAll_399_ = lean_ctor_get(v_inst_395_, 1);
lean_inc_ref(v_sendAll_399_);
v_socket_400_ = lean_ctor_get(v_outbox_396_, 0);
lean_inc(v_socket_400_);
v_writeTimeout_401_ = lean_ctor_get(v_outbox_396_, 1);
lean_inc(v_writeTimeout_401_);
v_maxWriteBytes_402_ = lean_ctor_get(v_outbox_396_, 2);
lean_inc(v_maxWriteBytes_402_);
v_state_403_ = lean_ctor_get(v_outbox_396_, 3);
lean_inc(v_state_403_);
v_timer_404_ = lean_ctor_get(v_outbox_396_, 4);
lean_inc(v_timer_404_);
v___f_405_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0___boxed), 8, 6);
lean_closure_set(v___f_405_, 0, v_timer_404_);
lean_closure_set(v___f_405_, 1, v_writeTimeout_401_);
lean_closure_set(v___f_405_, 2, v_inst_395_);
lean_closure_set(v___f_405_, 3, v_outbox_396_);
lean_closure_set(v___f_405_, 4, v_state_403_);
lean_closure_set(v___f_405_, 5, v_maxWriteBytes_402_);
v___x_411_ = lean_apply_3(v_sendAll_399_, v_socket_400_, v_data_397_, lean_box(0));
if (lean_obj_tag(v___x_411_) == 0)
{
lean_object* v_a_412_; lean_object* v___x_413_; 
v_a_412_ = lean_ctor_get(v___x_411_, 0);
lean_inc(v_a_412_);
lean_dec_ref_known(v___x_411_, 1);
v___x_413_ = lean_task_pure(v_a_412_);
v_val_407_ = v___x_413_;
goto v___jp_406_;
}
else
{
lean_object* v_a_414_; 
v_a_414_ = lean_ctor_get(v___x_411_, 0);
lean_inc_ref(v_a_414_);
lean_dec_ref_known(v___x_411_, 1);
v_val_407_ = v_a_414_;
goto v___jp_406_;
}
v___jp_406_:
{
lean_object* v___x_408_; uint8_t v___x_409_; lean_object* v___x_410_; 
v___x_408_ = lean_unsigned_to_nat(0u);
v___x_409_ = 1;
v___x_410_ = l_BaseIO_chainTask___redArg(v_val_407_, v___f_405_, v___x_408_, v___x_409_);
return v___x_410_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___boxed(lean_object* v_inst_415_, lean_object* v_outbox_416_, lean_object* v_data_417_, lean_object* v_a_418_){
_start:
{
lean_object* v_res_419_; 
v_res_419_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_415_, v_outbox_416_, v_data_417_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write(lean_object* v_00_u03b1_420_, lean_object* v_inst_421_, lean_object* v_outbox_422_, lean_object* v_data_423_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_421_, v_outbox_422_, v_data_423_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___boxed(lean_object* v_00_u03b1_426_, lean_object* v_inst_427_, lean_object* v_outbox_428_, lean_object* v_data_429_, lean_object* v_a_430_){
_start:
{
lean_object* v_res_431_; 
v_res_431_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write(v_00_u03b1_426_, v_inst_427_, v_outbox_428_, v_data_429_);
return v_res_431_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___redArg(lean_object* v_inst_434_, lean_object* v_outbox_435_, lean_object* v_buffer_436_){
_start:
{
lean_object* v_data_438_; lean_object* v_size_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_532_; 
v_data_438_ = lean_ctor_get(v_buffer_436_, 0);
v_size_439_ = lean_ctor_get(v_buffer_436_, 1);
v_isSharedCheck_532_ = !lean_is_exclusive(v_buffer_436_);
if (v_isSharedCheck_532_ == 0)
{
v___x_441_ = v_buffer_436_;
v_isShared_442_ = v_isSharedCheck_532_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_size_439_);
lean_inc(v_data_438_);
lean_dec(v_buffer_436_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_532_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_443_; uint8_t v___x_444_; 
v___x_443_ = lean_unsigned_to_nat(0u);
v___x_444_ = lean_nat_dec_eq(v_size_439_, v___x_443_);
if (v___x_444_ == 0)
{
lean_object* v_writeTimeout_445_; lean_object* v_maxWriteBytes_446_; lean_object* v_state_447_; lean_object* v_timer_448_; lean_object* v___x_449_; lean_object* v_fst_450_; lean_object* v_snd_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_526_; 
v_writeTimeout_445_ = lean_ctor_get(v_outbox_435_, 1);
v_maxWriteBytes_446_ = lean_ctor_get(v_outbox_435_, 2);
v_state_447_ = lean_ctor_get(v_outbox_435_, 3);
lean_inc(v_state_447_);
v_timer_448_ = lean_ctor_get(v_outbox_435_, 4);
lean_inc_ref(v_data_438_);
lean_inc(v_maxWriteBytes_446_);
v___x_449_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split(v_maxWriteBytes_446_, v_data_438_);
v_fst_450_ = lean_ctor_get(v___x_449_, 0);
v_snd_451_ = lean_ctor_get(v___x_449_, 1);
v_isSharedCheck_526_ = !lean_is_exclusive(v___x_449_);
if (v_isSharedCheck_526_ == 0)
{
v___x_453_ = v___x_449_;
v_isShared_454_ = v_isSharedCheck_526_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_snd_451_);
lean_inc(v_fst_450_);
lean_dec(v___x_449_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_526_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_455_; lean_object* v_fst_457_; lean_object* v_snd_458_; uint8_t v_failed_472_; 
v___x_455_ = lean_st_ref_take(v_state_447_);
v_failed_472_ = lean_ctor_get_uint8(v___x_455_, sizeof(void*)*4 + 1);
if (v_failed_472_ == 0)
{
uint8_t v_writing_473_; 
v_writing_473_ = lean_ctor_get_uint8(v___x_455_, sizeof(void*)*4);
if (v_writing_473_ == 0)
{
lean_object* v_error_474_; lean_object* v_idle_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_498_; 
lean_dec(v_size_439_);
lean_dec_ref(v_data_438_);
v_error_474_ = lean_ctor_get(v___x_455_, 2);
v_idle_475_ = lean_ctor_get(v___x_455_, 3);
v_isSharedCheck_498_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_498_ == 0)
{
lean_object* v_unused_499_; lean_object* v_unused_500_; 
v_unused_499_ = lean_ctor_get(v___x_455_, 1);
lean_dec(v_unused_499_);
v_unused_500_ = lean_ctor_get(v___x_455_, 0);
lean_dec(v_unused_500_);
v___x_477_ = v___x_455_;
v_isShared_478_ = v_isSharedCheck_498_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_idle_475_);
lean_inc(v_error_474_);
lean_dec(v___x_455_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_498_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
uint8_t v___x_479_; lean_object* v_queuedBytes_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_484_; 
v___x_479_ = 1;
v_queuedBytes_480_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize(v_snd_451_);
lean_inc(v_queuedBytes_480_);
v___x_481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_481_, 0, v_queuedBytes_480_);
v___x_482_ = lean_box(v___x_479_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 1, v___x_481_);
lean_ctor_set(v___x_453_, 0, v___x_482_);
v___x_484_ = v___x_453_;
goto v_reusejp_483_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v___x_482_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v___x_481_);
v___x_484_ = v_reuseFailAlloc_497_;
goto v_reusejp_483_;
}
v_reusejp_483_:
{
lean_object* v___y_486_; lean_object* v___x_490_; uint8_t v___x_491_; 
v___x_490_ = lean_array_get_size(v_snd_451_);
v___x_491_ = lean_nat_dec_eq(v___x_490_, v___x_443_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; lean_object* v___x_494_; 
v___x_492_ = lean_box(0);
if (v_isShared_442_ == 0)
{
lean_ctor_set_tag(v___x_441_, 1);
lean_ctor_set(v___x_441_, 1, v___x_492_);
lean_ctor_set(v___x_441_, 0, v_snd_451_);
v___x_494_ = v___x_441_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_495_; 
v_reuseFailAlloc_495_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_495_, 0, v_snd_451_);
lean_ctor_set(v_reuseFailAlloc_495_, 1, v___x_492_);
v___x_494_ = v_reuseFailAlloc_495_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
v___y_486_ = v___x_494_;
goto v___jp_485_;
}
}
else
{
lean_object* v___x_496_; 
lean_dec(v_snd_451_);
lean_del_object(v___x_441_);
v___x_496_ = lean_box(0);
v___y_486_ = v___x_496_;
goto v___jp_485_;
}
v___jp_485_:
{
lean_object* v___x_488_; 
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 1, v_queuedBytes_480_);
lean_ctor_set(v___x_477_, 0, v___y_486_);
v___x_488_ = v___x_477_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v___y_486_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_queuedBytes_480_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v_error_474_);
lean_ctor_set(v_reuseFailAlloc_489_, 3, v_idle_475_);
lean_ctor_set_uint8(v_reuseFailAlloc_489_, sizeof(void*)*4 + 1, v_failed_472_);
v___x_488_ = v_reuseFailAlloc_489_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
lean_ctor_set_uint8(v___x_488_, sizeof(void*)*4, v___x_479_);
v_fst_457_ = v___x_484_;
v_snd_458_ = v___x_488_;
goto v___jp_456_;
}
}
}
}
}
else
{
lean_object* v_queued_501_; lean_object* v_queuedBytes_502_; lean_object* v_error_503_; lean_object* v_idle_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_520_; 
lean_dec(v_snd_451_);
v_queued_501_ = lean_ctor_get(v___x_455_, 0);
v_queuedBytes_502_ = lean_ctor_get(v___x_455_, 1);
v_error_503_ = lean_ctor_get(v___x_455_, 2);
v_idle_504_ = lean_ctor_get(v___x_455_, 3);
v_isSharedCheck_520_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_520_ == 0)
{
v___x_506_ = v___x_455_;
v_isShared_507_ = v_isSharedCheck_520_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_idle_504_);
lean_inc(v_error_503_);
lean_inc(v_queuedBytes_502_);
lean_inc(v_queued_501_);
lean_dec(v___x_455_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_520_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v_queuedBytes_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_512_; 
v_queuedBytes_508_ = lean_nat_add(v_queuedBytes_502_, v_size_439_);
lean_dec(v_size_439_);
lean_dec(v_queuedBytes_502_);
lean_inc(v_queuedBytes_508_);
v___x_509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_509_, 0, v_queuedBytes_508_);
v___x_510_ = lean_box(v_failed_472_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 1, v___x_509_);
lean_ctor_set(v___x_453_, 0, v___x_510_);
v___x_512_ = v___x_453_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_510_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v___x_509_);
v___x_512_ = v_reuseFailAlloc_519_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
lean_object* v___x_514_; 
if (v_isShared_442_ == 0)
{
lean_ctor_set_tag(v___x_441_, 1);
lean_ctor_set(v___x_441_, 1, v_queued_501_);
v___x_514_ = v___x_441_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_data_438_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_queued_501_);
v___x_514_ = v_reuseFailAlloc_518_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
lean_object* v___x_516_; 
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 1, v_queuedBytes_508_);
lean_ctor_set(v___x_506_, 0, v___x_514_);
v___x_516_ = v___x_506_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_514_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v_queuedBytes_508_);
lean_ctor_set(v_reuseFailAlloc_517_, 2, v_error_503_);
lean_ctor_set(v_reuseFailAlloc_517_, 3, v_idle_504_);
lean_ctor_set_uint8(v_reuseFailAlloc_517_, sizeof(void*)*4, v_writing_473_);
lean_ctor_set_uint8(v_reuseFailAlloc_517_, sizeof(void*)*4 + 1, v_failed_472_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
v_fst_457_ = v___x_512_;
v_snd_458_ = v___x_516_;
goto v___jp_456_;
}
}
}
}
}
}
else
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_524_; 
lean_dec(v_snd_451_);
lean_del_object(v___x_441_);
lean_dec(v_size_439_);
lean_dec_ref(v_data_438_);
v___x_521_ = lean_box(0);
v___x_522_ = lean_box(v___x_444_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 1, v___x_521_);
lean_ctor_set(v___x_453_, 0, v___x_522_);
v___x_524_ = v___x_453_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_525_, 1, v___x_521_);
v___x_524_ = v_reuseFailAlloc_525_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
v_fst_457_ = v___x_524_;
v_snd_458_ = v___x_455_;
goto v___jp_456_;
}
}
v___jp_456_:
{
lean_object* v___x_459_; lean_object* v_fst_460_; uint8_t v___x_461_; 
v___x_459_ = lean_st_ref_put(v_state_447_, v_snd_458_);
v_fst_460_ = lean_ctor_get(v_fst_457_, 0);
v___x_461_ = lean_unbox(v_fst_460_);
if (v___x_461_ == 0)
{
lean_object* v_snd_462_; 
lean_dec(v_fst_450_);
lean_dec(v_state_447_);
lean_dec_ref(v_outbox_435_);
lean_dec_ref(v_inst_434_);
v_snd_462_ = lean_ctor_get(v_fst_457_, 1);
lean_inc(v_snd_462_);
lean_dec_ref(v_fst_457_);
return v_snd_462_;
}
else
{
lean_object* v_snd_463_; lean_object* v___x_464_; lean_object* v_watchdog_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v_failed_470_; 
v_snd_463_ = lean_ctor_get(v_fst_457_, 1);
lean_inc(v_snd_463_);
lean_dec_ref(v_fst_457_);
v___x_464_ = lean_st_ref_get(v_timer_448_);
v_watchdog_465_ = lean_ctor_get(v___x_464_, 1);
lean_inc_ref(v_watchdog_465_);
lean_dec(v___x_464_);
lean_inc(v_writeTimeout_445_);
v___x_466_ = lean_nat_to_int(v_writeTimeout_445_);
v___x_467_ = l_Std_Async_Watchdog_arm(v_watchdog_465_, v___x_466_);
lean_dec(v___x_466_);
lean_dec_ref(v_watchdog_465_);
v___x_468_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_434_, v_outbox_435_, v_fst_450_);
v___x_469_ = lean_st_ref_get(v_state_447_);
lean_dec(v_state_447_);
v_failed_470_ = lean_ctor_get_uint8(v___x_469_, sizeof(void*)*4 + 1);
lean_dec(v___x_469_);
if (v_failed_470_ == 0)
{
return v_snd_463_;
}
else
{
lean_object* v___x_471_; 
lean_dec(v_snd_463_);
v___x_471_ = lean_box(0);
return v___x_471_;
}
}
}
}
}
else
{
lean_object* v_state_527_; lean_object* v___x_528_; uint8_t v_failed_529_; 
lean_del_object(v___x_441_);
lean_dec(v_size_439_);
lean_dec_ref(v_data_438_);
lean_dec_ref(v_inst_434_);
v_state_527_ = lean_ctor_get(v_outbox_435_, 3);
lean_inc(v_state_527_);
lean_dec_ref(v_outbox_435_);
v___x_528_ = lean_st_ref_get(v_state_527_);
lean_dec(v_state_527_);
v_failed_529_ = lean_ctor_get_uint8(v___x_528_, sizeof(void*)*4 + 1);
lean_dec(v___x_528_);
if (v_failed_529_ == 0)
{
lean_object* v___x_530_; 
v___x_530_ = ((lean_object*)(l_Std_Http_Internal_Outbox_send___redArg___closed__0));
return v___x_530_;
}
else
{
lean_object* v___x_531_; 
v___x_531_ = lean_box(0);
return v___x_531_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___redArg___boxed(lean_object* v_inst_533_, lean_object* v_outbox_534_, lean_object* v_buffer_535_, lean_object* v_a_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_Std_Http_Internal_Outbox_send___redArg(v_inst_533_, v_outbox_534_, v_buffer_535_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send(lean_object* v_00_u03b1_538_, lean_object* v_inst_539_, lean_object* v_outbox_540_, lean_object* v_buffer_541_){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = l_Std_Http_Internal_Outbox_send___redArg(v_inst_539_, v_outbox_540_, v_buffer_541_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___boxed(lean_object* v_00_u03b1_544_, lean_object* v_inst_545_, lean_object* v_outbox_546_, lean_object* v_buffer_547_, lean_object* v_a_548_){
_start:
{
lean_object* v_res_549_; 
v_res_549_ = l_Std_Http_Internal_Outbox_send(v_00_u03b1_544_, v_inst_545_, v_outbox_546_, v_buffer_547_);
return v_res_549_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_writing___redArg(lean_object* v_outbox_550_){
_start:
{
lean_object* v_state_552_; lean_object* v___x_553_; uint8_t v_writing_554_; 
v_state_552_ = lean_ctor_get(v_outbox_550_, 3);
v___x_553_ = lean_st_ref_get(v_state_552_);
v_writing_554_ = lean_ctor_get_uint8(v___x_553_, sizeof(void*)*4);
lean_dec(v___x_553_);
return v_writing_554_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_writing___redArg___boxed(lean_object* v_outbox_555_, lean_object* v_a_556_){
_start:
{
uint8_t v_res_557_; lean_object* v_r_558_; 
v_res_557_ = l_Std_Http_Internal_Outbox_writing___redArg(v_outbox_555_);
lean_dec_ref(v_outbox_555_);
v_r_558_ = lean_box(v_res_557_);
return v_r_558_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_writing(lean_object* v_00_u03b1_559_, lean_object* v_outbox_560_){
_start:
{
uint8_t v___x_562_; 
v___x_562_ = l_Std_Http_Internal_Outbox_writing___redArg(v_outbox_560_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_writing___boxed(lean_object* v_00_u03b1_563_, lean_object* v_outbox_564_, lean_object* v_a_565_){
_start:
{
uint8_t v_res_566_; lean_object* v_r_567_; 
v_res_566_ = l_Std_Http_Internal_Outbox_writing(v_00_u03b1_563_, v_outbox_564_);
lean_dec_ref(v_outbox_564_);
v_r_567_ = lean_box(v_res_566_);
return v_r_567_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___redArg(lean_object* v_outbox_568_){
_start:
{
lean_object* v_state_570_; lean_object* v___x_571_; uint8_t v_writing_574_; 
v_state_570_ = lean_ctor_get(v_outbox_568_, 3);
v___x_571_ = lean_st_ref_get(v_state_570_);
v_writing_574_ = lean_ctor_get_uint8(v___x_571_, sizeof(void*)*4);
if (v_writing_574_ == 0)
{
lean_dec(v___x_571_);
goto v___jp_572_;
}
else
{
uint8_t v_failed_575_; 
v_failed_575_ = lean_ctor_get_uint8(v___x_571_, sizeof(void*)*4 + 1);
lean_dec(v___x_571_);
if (v_failed_575_ == 0)
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v_fst_579_; lean_object* v_snd_580_; uint8_t v_writing_584_; 
v___x_576_ = lean_io_promise_new();
v___x_577_ = lean_st_ref_take(v_state_570_);
v_writing_584_ = lean_ctor_get_uint8(v___x_577_, sizeof(void*)*4);
if (v_writing_584_ == 0)
{
lean_dec(v___x_576_);
goto v___jp_582_;
}
else
{
uint8_t v_failed_585_; 
v_failed_585_ = lean_ctor_get_uint8(v___x_577_, sizeof(void*)*4 + 1);
if (v_failed_585_ == 0)
{
lean_object* v_idle_586_; 
v_idle_586_ = lean_ctor_get(v___x_577_, 3);
lean_inc(v_idle_586_);
if (lean_obj_tag(v_idle_586_) == 0)
{
lean_object* v_queued_587_; lean_object* v_queuedBytes_588_; lean_object* v_error_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_599_; 
v_queued_587_ = lean_ctor_get(v___x_577_, 0);
v_queuedBytes_588_ = lean_ctor_get(v___x_577_, 1);
v_error_589_ = lean_ctor_get(v___x_577_, 2);
v_isSharedCheck_599_ = !lean_is_exclusive(v___x_577_);
if (v_isSharedCheck_599_ == 0)
{
lean_object* v_unused_600_; 
v_unused_600_ = lean_ctor_get(v___x_577_, 3);
lean_dec(v_unused_600_);
v___x_591_ = v___x_577_;
v_isShared_592_ = v_isSharedCheck_599_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_error_589_);
lean_inc(v_queuedBytes_588_);
lean_inc(v_queued_587_);
lean_dec(v___x_577_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_599_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_597_; 
v___x_593_ = lean_io_promise_result_opt(v___x_576_);
v___x_594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
v___x_595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_595_, 0, v___x_576_);
if (v_isShared_592_ == 0)
{
lean_ctor_set(v___x_591_, 3, v___x_595_);
v___x_597_ = v___x_591_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v_queued_587_);
lean_ctor_set(v_reuseFailAlloc_598_, 1, v_queuedBytes_588_);
lean_ctor_set(v_reuseFailAlloc_598_, 2, v_error_589_);
lean_ctor_set(v_reuseFailAlloc_598_, 3, v___x_595_);
lean_ctor_set_uint8(v_reuseFailAlloc_598_, sizeof(void*)*4, v_writing_584_);
lean_ctor_set_uint8(v_reuseFailAlloc_598_, sizeof(void*)*4 + 1, v_failed_585_);
v___x_597_ = v_reuseFailAlloc_598_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
v_fst_579_ = v___x_594_;
v_snd_580_ = v___x_597_;
goto v___jp_578_;
}
}
}
else
{
lean_object* v_val_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_609_; 
lean_dec(v___x_576_);
v_val_601_ = lean_ctor_get(v_idle_586_, 0);
v_isSharedCheck_609_ = !lean_is_exclusive(v_idle_586_);
if (v_isSharedCheck_609_ == 0)
{
v___x_603_ = v_idle_586_;
v_isShared_604_ = v_isSharedCheck_609_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_val_601_);
lean_dec(v_idle_586_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_609_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v___x_605_; lean_object* v___x_607_; 
v___x_605_ = lean_io_promise_result_opt(v_val_601_);
lean_dec(v_val_601_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 0, v___x_605_);
v___x_607_ = v___x_603_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_605_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
v_fst_579_ = v___x_607_;
v_snd_580_ = v___x_577_;
goto v___jp_578_;
}
}
}
}
else
{
lean_dec(v___x_576_);
goto v___jp_582_;
}
}
v___jp_578_:
{
lean_object* v___x_581_; 
v___x_581_ = lean_st_ref_put(v_state_570_, v_snd_580_);
return v_fst_579_;
}
v___jp_582_:
{
lean_object* v___x_583_; 
v___x_583_ = lean_box(0);
v_fst_579_ = v___x_583_;
v_snd_580_ = v___x_577_;
goto v___jp_578_;
}
}
else
{
goto v___jp_572_;
}
}
v___jp_572_:
{
lean_object* v___x_573_; 
v___x_573_ = lean_box(0);
return v___x_573_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___redArg___boxed(lean_object* v_outbox_610_, lean_object* v_a_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_610_);
lean_dec_ref(v_outbox_610_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f(lean_object* v_00_u03b1_613_, lean_object* v_outbox_614_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_614_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___boxed(lean_object* v_00_u03b1_617_, lean_object* v_outbox_618_, lean_object* v_a_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_Std_Http_Internal_Outbox_idle_x3f(v_00_u03b1_617_, v_outbox_618_);
lean_dec_ref(v_outbox_618_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(lean_object* v_outbox_623_){
_start:
{
lean_object* v_writeTimeout_625_; lean_object* v_state_626_; lean_object* v___x_627_; uint8_t v_failed_628_; 
v_writeTimeout_625_ = lean_ctor_get(v_outbox_623_, 1);
v_state_626_ = lean_ctor_get(v_outbox_623_, 3);
v___x_627_ = lean_st_ref_take(v_state_626_);
v_failed_628_ = lean_ctor_get_uint8(v___x_627_, sizeof(void*)*4 + 1);
if (v_failed_628_ == 0)
{
uint8_t v_writing_629_; lean_object* v_idle_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_648_; 
v_writing_629_ = lean_ctor_get_uint8(v___x_627_, sizeof(void*)*4);
v_idle_630_ = lean_ctor_get(v___x_627_, 3);
v_isSharedCheck_648_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_648_ == 0)
{
lean_object* v_unused_649_; lean_object* v_unused_650_; lean_object* v_unused_651_; 
v_unused_649_ = lean_ctor_get(v___x_627_, 2);
lean_dec(v_unused_649_);
v_unused_650_ = lean_ctor_get(v___x_627_, 1);
lean_dec(v_unused_650_);
v_unused_651_ = lean_ctor_get(v___x_627_, 0);
lean_dec(v_unused_651_);
v___x_632_ = v___x_627_;
v_isShared_633_ = v_isSharedCheck_648_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_idle_630_);
lean_dec(v___x_627_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_648_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
uint8_t v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_645_; 
v___x_634_ = 1;
v___x_635_ = lean_box(0);
v___x_636_ = lean_unsigned_to_nat(0u);
v___x_637_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__0));
v___x_638_ = l_Nat_reprFast(v_writeTimeout_625_);
v___x_639_ = lean_string_append(v___x_637_, v___x_638_);
lean_dec_ref(v___x_638_);
v___x_640_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__1));
v___x_641_ = lean_string_append(v___x_639_, v___x_640_);
v___x_642_ = lean_mk_io_user_error(v___x_641_);
v___x_643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_643_, 0, v___x_642_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 2, v___x_643_);
lean_ctor_set(v___x_632_, 1, v___x_636_);
lean_ctor_set(v___x_632_, 0, v___x_635_);
v___x_645_ = v___x_632_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v___x_635_);
lean_ctor_set(v_reuseFailAlloc_647_, 1, v___x_636_);
lean_ctor_set(v_reuseFailAlloc_647_, 2, v___x_643_);
lean_ctor_set(v_reuseFailAlloc_647_, 3, v_idle_630_);
lean_ctor_set_uint8(v_reuseFailAlloc_647_, sizeof(void*)*4, v_writing_629_);
v___x_645_ = v_reuseFailAlloc_647_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
lean_object* v___x_646_; 
lean_ctor_set_uint8(v___x_645_, sizeof(void*)*4 + 1, v___x_634_);
v___x_646_ = lean_st_ref_put(v_state_626_, v___x_645_);
return v___x_646_;
}
}
}
else
{
lean_object* v___x_652_; 
v___x_652_ = lean_st_ref_put(v_state_626_, v___x_627_);
return v___x_652_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___boxed(lean_object* v_outbox_653_, lean_object* v_a_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(v_outbox_653_);
lean_dec_ref(v_outbox_653_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire(lean_object* v_00_u03b1_656_, lean_object* v_outbox_657_){
_start:
{
lean_object* v___x_659_; 
v___x_659_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(v_outbox_657_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___boxed(lean_object* v_00_u03b1_660_, lean_object* v_outbox_661_, lean_object* v_a_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire(v_00_u03b1_660_, v_outbox_661_);
lean_dec_ref(v_outbox_661_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(lean_object* v_w_666_, lean_object* v_lose_667_){
_start:
{
lean_object* v_finished_669_; lean_object* v_promise_670_; lean_object* v___x_671_; uint8_t v___y_673_; uint8_t v___x_680_; 
v_finished_669_ = lean_ctor_get(v_w_666_, 0);
v_promise_670_ = lean_ctor_get(v_w_666_, 1);
v___x_671_ = lean_st_ref_take(v_finished_669_);
v___x_680_ = lean_unbox(v___x_671_);
lean_dec(v___x_671_);
if (v___x_680_ == 0)
{
uint8_t v___x_681_; 
v___x_681_ = 1;
v___y_673_ = v___x_681_;
goto v___jp_672_;
}
else
{
uint8_t v___x_682_; 
v___x_682_ = 0;
v___y_673_ = v___x_682_;
goto v___jp_672_;
}
v___jp_672_:
{
uint8_t v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_674_ = 1;
v___x_675_ = lean_box(v___x_674_);
v___x_676_ = lean_st_ref_put(v_finished_669_, v___x_675_);
if (v___y_673_ == 0)
{
lean_object* v___x_677_; 
v___x_677_ = lean_apply_1(v_lose_667_, lean_box(0));
return v___x_677_;
}
else
{
lean_object* v___x_678_; lean_object* v___x_679_; 
lean_dec_ref(v_lose_667_);
v___x_678_ = ((lean_object*)(l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___closed__0));
v___x_679_ = lean_io_promise_resolve(v___x_678_, v_promise_670_);
return v___x_679_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___boxed(lean_object* v_w_683_, lean_object* v_lose_684_, lean_object* v___y_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(v_w_683_, v_lose_684_);
lean_dec_ref(v_w_683_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0(lean_object* v_x_697_){
_start:
{
if (lean_obj_tag(v_x_697_) == 0)
{
lean_object* v_a_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_707_; 
v_a_699_ = lean_ctor_get(v_x_697_, 0);
v_isSharedCheck_707_ = !lean_is_exclusive(v_x_697_);
if (v_isSharedCheck_707_ == 0)
{
v___x_701_ = v_x_697_;
v_isShared_702_ = v_isSharedCheck_707_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_a_699_);
lean_dec(v_x_697_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_707_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_704_; 
if (v_isShared_702_ == 0)
{
v___x_704_ = v___x_701_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_a_699_);
v___x_704_ = v_reuseFailAlloc_706_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
lean_object* v___x_705_; 
v___x_705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_705_, 0, v___x_704_);
return v___x_705_;
}
}
}
else
{
lean_object* v_a_708_; uint8_t v___x_709_; 
v_a_708_ = lean_ctor_get(v_x_697_, 0);
lean_inc(v_a_708_);
lean_dec_ref_known(v_x_697_, 1);
v___x_709_ = lean_unbox(v_a_708_);
lean_dec(v_a_708_);
if (v___x_709_ == 0)
{
lean_object* v___x_710_; 
v___x_710_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__1));
return v___x_710_;
}
else
{
lean_object* v___x_711_; 
v___x_711_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__4));
return v___x_711_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___boxed(lean_object* v_x_712_, lean_object* v___y_713_){
_start:
{
lean_object* v_res_714_; 
v_res_714_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0(v_x_712_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1(lean_object* v___f_715_, lean_object* v_task_716_){
_start:
{
lean_object* v___x_718_; uint8_t v___x_719_; uint8_t v_a_721_; uint8_t v___x_726_; 
v___x_718_ = lean_unsigned_to_nat(0u);
v___x_719_ = 0;
v___x_726_ = lean_io_get_task_state(v_task_716_);
if (v___x_726_ == 2)
{
uint8_t v___x_727_; 
v___x_727_ = 1;
v_a_721_ = v___x_727_;
goto v___jp_720_;
}
else
{
v_a_721_ = v___x_719_;
goto v___jp_720_;
}
v___jp_720_:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_722_ = lean_box(v_a_721_);
v___x_723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
v___x_724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
v___x_725_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_718_, v___x_719_, v___x_724_, v___f_715_);
return v___x_725_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1___boxed(lean_object* v___f_728_, lean_object* v_task_729_, lean_object* v___y_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1(v___f_728_, v_task_729_);
lean_dec_ref(v_task_729_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2(lean_object* v___x_732_){
_start:
{
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2___boxed(lean_object* v___x_734_, lean_object* v___y_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2(v___x_734_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3(lean_object* v_waiter_739_, lean_object* v_x_740_){
_start:
{
lean_object* v___f_742_; lean_object* v___x_743_; 
v___f_742_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___closed__0));
v___x_743_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(v_waiter_739_, v___f_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___boxed(lean_object* v_waiter_744_, lean_object* v_x_745_, lean_object* v___y_746_){
_start:
{
lean_object* v_res_747_; 
v_res_747_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3(v_waiter_744_, v_x_745_);
lean_dec(v_x_745_);
lean_dec_ref(v_waiter_744_);
return v_res_747_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4(lean_object* v_task_748_, lean_object* v_waiter_749_){
_start:
{
lean_object* v___f_751_; lean_object* v___x_752_; uint8_t v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v___f_751_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___boxed), 3, 1);
lean_closure_set(v___f_751_, 0, v_waiter_749_);
v___x_752_ = lean_unsigned_to_nat(0u);
v___x_753_ = 1;
v___x_754_ = l_BaseIO_chainTask___redArg(v_task_748_, v___f_751_, v___x_752_, v___x_753_);
v___x_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_755_, 0, v___x_754_);
v___x_756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4___boxed(lean_object* v_task_757_, lean_object* v_waiter_758_, lean_object* v___y_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4(v_task_757_, v_waiter_758_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5(lean_object* v___x_761_){
_start:
{
lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_763_, 0, v___x_761_);
v___x_764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5___boxed(lean_object* v___x_765_, lean_object* v___y_766_){
_start:
{
lean_object* v_res_767_; 
v_res_767_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5(v___x_765_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector(lean_object* v_task_771_){
_start:
{
lean_object* v___f_772_; lean_object* v___f_773_; lean_object* v___f_774_; lean_object* v___f_775_; lean_object* v___x_776_; 
v___f_772_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__0));
lean_inc_ref(v_task_771_);
v___f_773_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1___boxed), 3, 2);
lean_closure_set(v___f_773_, 0, v___f_772_);
lean_closure_set(v___f_773_, 1, v_task_771_);
v___f_774_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4___boxed), 3, 1);
lean_closure_set(v___f_774_, 0, v_task_771_);
v___f_775_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__1));
v___x_776_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_776_, 0, v___f_773_);
lean_ctor_set(v___x_776_, 1, v___f_774_);
lean_ctor_set(v___x_776_, 2, v___f_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___redArg(lean_object* v_outbox_777_){
_start:
{
lean_object* v_timer_779_; lean_object* v___x_780_; lean_object* v_ctx_781_; lean_object* v_token_782_; lean_object* v___x_783_; 
v_timer_779_ = lean_ctor_get(v_outbox_777_, 4);
v___x_780_ = lean_st_ref_get(v_timer_779_);
v_ctx_781_ = lean_ctor_get(v___x_780_, 0);
lean_inc_ref(v_ctx_781_);
lean_dec(v___x_780_);
v_token_782_ = lean_ctor_get(v_ctx_781_, 1);
lean_inc_ref(v_token_782_);
lean_dec_ref(v_ctx_781_);
v___x_783_ = l_Std_CancellationToken_selector(v_token_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___redArg___boxed(lean_object* v_outbox_784_, lean_object* v_a_785_){
_start:
{
lean_object* v_res_786_; 
v_res_786_ = l_Std_Http_Internal_Outbox_lateSelector___redArg(v_outbox_784_);
lean_dec_ref(v_outbox_784_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector(lean_object* v_00_u03b1_787_, lean_object* v_outbox_788_){
_start:
{
lean_object* v___x_790_; 
v___x_790_ = l_Std_Http_Internal_Outbox_lateSelector___redArg(v_outbox_788_);
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___boxed(lean_object* v_00_u03b1_791_, lean_object* v_outbox_792_, lean_object* v_a_793_){
_start:
{
lean_object* v_res_794_; 
v_res_794_ = l_Std_Http_Internal_Outbox_lateSelector(v_00_u03b1_791_, v_outbox_792_);
lean_dec_ref(v_outbox_792_);
return v_res_794_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(lean_object* v_x_795_, lean_object* v_x_796_){
_start:
{
if (lean_obj_tag(v_x_795_) == 0)
{
if (lean_obj_tag(v_x_796_) == 0)
{
uint8_t v___x_797_; 
v___x_797_ = 1;
return v___x_797_;
}
else
{
uint8_t v___x_798_; 
v___x_798_ = 0;
return v___x_798_;
}
}
else
{
if (lean_obj_tag(v_x_796_) == 0)
{
uint8_t v___x_799_; 
v___x_799_ = 0;
return v___x_799_;
}
else
{
lean_object* v_val_800_; lean_object* v_val_801_; uint8_t v___x_802_; 
v_val_800_ = lean_ctor_get(v_x_795_, 0);
v_val_801_ = lean_ctor_get(v_x_796_, 0);
v___x_802_ = l_Std_instBEqCancellationReason_beq(v_val_800_, v_val_801_);
return v___x_802_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0___boxed(lean_object* v_x_803_, lean_object* v_x_804_){
_start:
{
uint8_t v_res_805_; lean_object* v_r_806_; 
v_res_805_ = l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(v_x_803_, v_x_804_);
lean_dec(v_x_804_);
lean_dec(v_x_803_);
v_r_806_ = lean_box(v_res_805_);
return v_r_806_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0(lean_object* v_x_809_){
_start:
{
if (lean_obj_tag(v_x_809_) == 0)
{
lean_object* v___x_811_; 
v___x_811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_811_, 0, v_x_809_);
return v___x_811_;
}
else
{
lean_object* v___x_812_; 
lean_dec_ref_known(v_x_809_, 1);
v___x_812_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_812_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___boxed(lean_object* v_x_813_, lean_object* v___y_814_){
_start:
{
lean_object* v_res_815_; 
v_res_815_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0(v_x_813_);
return v_res_815_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1(lean_object* v_a_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_817_, 0, v_a_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3(lean_object* v___x_818_, lean_object* v___y_819_){
_start:
{
if (lean_obj_tag(v___y_819_) == 0)
{
lean_object* v_a_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_827_; 
v_a_820_ = lean_ctor_get(v___y_819_, 0);
v_isSharedCheck_827_ = !lean_is_exclusive(v___y_819_);
if (v_isSharedCheck_827_ == 0)
{
v___x_822_ = v___y_819_;
v_isShared_823_ = v_isSharedCheck_827_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_a_820_);
lean_dec(v___y_819_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_827_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v___x_825_; 
if (v_isShared_823_ == 0)
{
v___x_825_ = v___x_822_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v_a_820_);
v___x_825_ = v_reuseFailAlloc_826_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
return v___x_825_;
}
}
}
else
{
lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_834_; 
v_isSharedCheck_834_ = !lean_is_exclusive(v___y_819_);
if (v_isSharedCheck_834_ == 0)
{
lean_object* v_unused_835_; 
v_unused_835_ = lean_ctor_get(v___y_819_, 0);
lean_dec(v_unused_835_);
v___x_829_ = v___y_819_;
v_isShared_830_ = v_isSharedCheck_834_;
goto v_resetjp_828_;
}
else
{
lean_dec(v___y_819_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_834_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v___x_832_; 
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 0, v___x_818_);
v___x_832_ = v___x_829_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v___x_818_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
return v___x_832_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6(lean_object* v_x_836_, lean_object* v_x_837_){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_839_, 0, v_x_836_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6___boxed(lean_object* v_x_840_, lean_object* v_x_841_, lean_object* v___y_842_){
_start:
{
lean_object* v_res_843_; 
v_res_843_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6(v_x_840_, v_x_841_);
return v_res_843_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7(lean_object* v_ctx_844_, lean_object* v_val_845_, lean_object* v___f_846_, lean_object* v___f_847_, lean_object* v_outbox_848_, uint8_t v_stopped_849_, lean_object* v___f_850_, lean_object* v_x_851_){
_start:
{
if (lean_obj_tag(v_x_851_) == 0)
{
lean_object* v_a_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_861_; 
lean_dec_ref(v___f_850_);
lean_dec_ref(v___f_847_);
lean_dec_ref(v___f_846_);
lean_dec_ref(v_val_845_);
lean_dec_ref(v_ctx_844_);
v_a_853_ = lean_ctor_get(v_x_851_, 0);
v_isSharedCheck_861_ = !lean_is_exclusive(v_x_851_);
if (v_isSharedCheck_861_ == 0)
{
v___x_855_ = v_x_851_;
v_isShared_856_ = v_isSharedCheck_861_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_a_853_);
lean_dec(v_x_851_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_861_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
lean_object* v___x_858_; 
if (v_isShared_856_ == 0)
{
v___x_858_ = v___x_855_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v_a_853_);
v___x_858_ = v_reuseFailAlloc_860_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
lean_object* v___x_859_; 
v___x_859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
return v___x_859_;
}
}
}
else
{
lean_object* v_a_862_; uint8_t v___x_863_; 
v_a_862_ = lean_ctor_get(v_x_851_, 0);
v___x_863_ = lean_unbox(v_a_862_);
if (v___x_863_ == 0)
{
lean_object* v_token_864_; lean_object* v___f_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; uint8_t v___x_876_; lean_object* v___x_877_; 
lean_inc(v_a_862_);
lean_dec_ref(v___f_850_);
v_token_864_ = lean_ctor_get(v_ctx_844_, 1);
lean_inc_ref(v_token_864_);
lean_dec_ref(v_ctx_844_);
v___f_865_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_865_, 0, v_x_851_);
v___x_866_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector(v_val_845_);
v___x_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_867_, 0, v___x_866_);
lean_ctor_set(v___x_867_, 1, v___f_846_);
v___x_868_ = l_Std_CancellationToken_selector(v_token_864_);
v___x_869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_869_, 0, v___x_868_);
lean_ctor_set(v___x_869_, 1, v___f_865_);
v___x_870_ = lean_unsigned_to_nat(2u);
v___x_871_ = lean_mk_empty_array_with_capacity(v___x_870_);
v___x_872_ = lean_array_push(v___x_871_, v___x_867_);
v___x_873_ = lean_array_push(v___x_872_, v___x_869_);
v___x_874_ = lean_unsigned_to_nat(0u);
v___x_875_ = l_Std_Async_Selectable_one___redArg(v___x_873_);
v___x_876_ = lean_unbox(v_a_862_);
lean_dec(v_a_862_);
v___x_877_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_874_, v___x_876_, v___x_875_, v___f_847_);
return v___x_877_;
}
else
{
lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_888_; 
lean_dec_ref(v___f_847_);
lean_dec_ref(v___f_846_);
lean_dec_ref(v_val_845_);
lean_dec_ref(v_ctx_844_);
v_isSharedCheck_888_ = !lean_is_exclusive(v_x_851_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; 
v_unused_889_ = lean_ctor_get(v_x_851_, 0);
lean_dec(v_unused_889_);
v___x_879_ = v_x_851_;
v_isShared_880_ = v_isSharedCheck_888_;
goto v_resetjp_878_;
}
else
{
lean_dec(v_x_851_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_888_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_884_; 
v___x_881_ = lean_unsigned_to_nat(0u);
v___x_882_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(v_outbox_848_);
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 0, v___x_882_);
v___x_884_ = v___x_879_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v___x_882_);
v___x_884_ = v_reuseFailAlloc_887_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_885_, 0, v___x_884_);
v___x_886_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_881_, v_stopped_849_, v___x_885_, v___f_850_);
return v___x_886_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7___boxed(lean_object* v_ctx_890_, lean_object* v_val_891_, lean_object* v___f_892_, lean_object* v___f_893_, lean_object* v_outbox_894_, lean_object* v_stopped_895_, lean_object* v___f_896_, lean_object* v_x_897_, lean_object* v___y_898_){
_start:
{
uint8_t v_stopped_boxed_899_; lean_object* v_res_900_; 
v_stopped_boxed_899_ = lean_unbox(v_stopped_895_);
v_res_900_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7(v_ctx_890_, v_val_891_, v___f_892_, v___f_893_, v_outbox_894_, v_stopped_boxed_899_, v___f_896_, v_x_897_);
lean_dec_ref(v_outbox_894_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5(uint8_t v___x_901_, lean_object* v_x_902_){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_904_ = lean_box(v___x_901_);
v___x_905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
v___x_906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_906_, 0, v___x_905_);
return v___x_906_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5___boxed(lean_object* v___x_907_, lean_object* v_x_908_, lean_object* v___y_909_){
_start:
{
uint8_t v___x_2907__boxed_910_; lean_object* v_res_911_; 
v___x_2907__boxed_910_ = lean_unbox(v___x_907_);
v_res_911_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5(v___x_2907__boxed_910_, v_x_908_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2(lean_object* v_outbox_918_, lean_object* v___f_919_, lean_object* v_val_920_, uint8_t v_a_921_, lean_object* v___f_922_, lean_object* v_x_923_){
_start:
{
if (lean_obj_tag(v_x_923_) == 0)
{
lean_object* v_a_925_; lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_933_; 
lean_dec_ref(v___f_922_);
lean_dec_ref(v_val_920_);
lean_dec_ref(v___f_919_);
lean_dec_ref(v_outbox_918_);
v_a_925_ = lean_ctor_get(v_x_923_, 0);
v_isSharedCheck_933_ = !lean_is_exclusive(v_x_923_);
if (v_isSharedCheck_933_ == 0)
{
v___x_927_ = v_x_923_;
v_isShared_928_ = v_isSharedCheck_933_;
goto v_resetjp_926_;
}
else
{
lean_inc(v_a_925_);
lean_dec(v_x_923_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_933_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v___x_930_; 
if (v_isShared_928_ == 0)
{
v___x_930_ = v___x_927_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v_a_925_);
v___x_930_ = v_reuseFailAlloc_932_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
lean_object* v___x_931_; 
v___x_931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_931_, 0, v___x_930_);
return v___x_931_;
}
}
}
else
{
lean_object* v_a_934_; lean_object* v___x_935_; uint8_t v___x_936_; 
v_a_934_ = lean_ctor_get(v_x_923_, 0);
lean_inc(v_a_934_);
lean_dec_ref_known(v_x_923_, 1);
v___x_935_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__0));
v___x_936_ = l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(v_a_934_, v___x_935_);
lean_dec(v_a_934_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; 
lean_dec_ref(v___f_922_);
lean_dec_ref(v_val_920_);
lean_dec_ref(v___f_919_);
v___x_937_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_918_);
return v___x_937_;
}
else
{
lean_object* v___f_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
lean_dec_ref(v_outbox_918_);
v___f_938_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__1));
v___x_939_ = lean_unsigned_to_nat(0u);
v___x_940_ = lean_task_map(v___f_919_, v_val_920_, v___x_939_, v___x_936_);
v___x_941_ = lean_task_map(v___f_938_, v___x_940_, v___x_939_, v_a_921_);
v___x_942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_942_, 0, v___x_941_);
v___x_943_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_939_, v_a_921_, v___x_942_, v___f_922_);
return v___x_943_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___boxed(lean_object* v_outbox_944_, lean_object* v___f_945_, lean_object* v_val_946_, lean_object* v_a_947_, lean_object* v___f_948_, lean_object* v_x_949_, lean_object* v___y_950_){
_start:
{
uint8_t v_a_2960__boxed_951_; lean_object* v_res_952_; 
v_a_2960__boxed_951_ = lean_unbox(v_a_947_);
v_res_952_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2(v_outbox_944_, v___f_945_, v_val_946_, v_a_2960__boxed_951_, v___f_948_, v_x_949_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4(lean_object* v_ctx_953_, lean_object* v_outbox_954_, lean_object* v___f_955_, lean_object* v_val_956_, lean_object* v___f_957_, lean_object* v_x_958_){
_start:
{
if (lean_obj_tag(v_x_958_) == 0)
{
lean_object* v_a_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_968_; 
lean_dec_ref(v___f_957_);
lean_dec_ref(v_val_956_);
lean_dec_ref(v___f_955_);
lean_dec_ref(v_outbox_954_);
lean_dec_ref(v_ctx_953_);
v_a_960_ = lean_ctor_get(v_x_958_, 0);
v_isSharedCheck_968_ = !lean_is_exclusive(v_x_958_);
if (v_isSharedCheck_968_ == 0)
{
v___x_962_ = v_x_958_;
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_a_960_);
lean_dec(v_x_958_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_968_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_965_; 
if (v_isShared_963_ == 0)
{
v___x_965_ = v___x_962_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_a_960_);
v___x_965_ = v_reuseFailAlloc_967_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
lean_object* v___x_966_; 
v___x_966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
return v___x_966_;
}
}
}
else
{
lean_object* v_a_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_985_; 
v_a_969_ = lean_ctor_get(v_x_958_, 0);
v_isSharedCheck_985_ = !lean_is_exclusive(v_x_958_);
if (v_isSharedCheck_985_ == 0)
{
v___x_971_ = v_x_958_;
v_isShared_972_ = v_isSharedCheck_985_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_a_969_);
lean_dec(v_x_958_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_985_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
uint8_t v___x_973_; 
v___x_973_ = lean_unbox(v_a_969_);
if (v___x_973_ == 0)
{
lean_object* v_token_974_; lean_object* v___f_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_979_; 
v_token_974_ = lean_ctor_get(v_ctx_953_, 1);
lean_inc_ref(v_token_974_);
lean_dec_ref(v_ctx_953_);
lean_inc(v_a_969_);
v___f_975_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_975_, 0, v_outbox_954_);
lean_closure_set(v___f_975_, 1, v___f_955_);
lean_closure_set(v___f_975_, 2, v_val_956_);
lean_closure_set(v___f_975_, 3, v_a_969_);
lean_closure_set(v___f_975_, 4, v___f_957_);
v___x_976_ = lean_unsigned_to_nat(0u);
v___x_977_ = l_Std_CancellationToken_getCancellationReason(v_token_974_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 0, v___x_977_);
v___x_979_ = v___x_971_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v___x_977_);
v___x_979_ = v_reuseFailAlloc_983_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
lean_object* v___x_980_; uint8_t v___x_981_; lean_object* v___x_982_; 
v___x_980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_980_, 0, v___x_979_);
v___x_981_ = lean_unbox(v_a_969_);
lean_dec(v_a_969_);
v___x_982_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_976_, v___x_981_, v___x_980_, v___f_975_);
return v___x_982_;
}
}
else
{
lean_object* v___x_984_; 
lean_del_object(v___x_971_);
lean_dec(v_a_969_);
lean_dec_ref(v___f_957_);
lean_dec_ref(v_val_956_);
lean_dec_ref(v___f_955_);
lean_dec_ref(v_outbox_954_);
lean_dec_ref(v_ctx_953_);
v___x_984_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_984_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4___boxed(lean_object* v_ctx_986_, lean_object* v_outbox_987_, lean_object* v___f_988_, lean_object* v_val_989_, lean_object* v___f_990_, lean_object* v_x_991_, lean_object* v___y_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4(v_ctx_986_, v_outbox_987_, v___f_988_, v_val_989_, v___f_990_, v_x_991_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8(lean_object* v_outbox_997_, lean_object* v___f_998_, lean_object* v_val_999_, lean_object* v___f_1000_, lean_object* v___f_1001_, lean_object* v_x_1002_){
_start:
{
if (lean_obj_tag(v_x_1002_) == 0)
{
lean_object* v_a_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1012_; 
lean_dec_ref(v___f_1001_);
lean_dec_ref(v___f_1000_);
lean_dec_ref(v_val_999_);
lean_dec_ref(v___f_998_);
lean_dec_ref(v_outbox_997_);
v_a_1004_ = lean_ctor_get(v_x_1002_, 0);
v_isSharedCheck_1012_ = !lean_is_exclusive(v_x_1002_);
if (v_isSharedCheck_1012_ == 0)
{
v___x_1006_ = v_x_1002_;
v_isShared_1007_ = v_isSharedCheck_1012_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_a_1004_);
lean_dec(v_x_1002_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1012_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1009_; 
if (v_isShared_1007_ == 0)
{
v___x_1009_ = v___x_1006_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_a_1004_);
v___x_1009_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
lean_object* v___x_1010_; 
v___x_1010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
return v___x_1010_;
}
}
}
else
{
lean_object* v_a_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1033_; 
v_a_1013_ = lean_ctor_get(v_x_1002_, 0);
v_isSharedCheck_1033_ = !lean_is_exclusive(v_x_1002_);
if (v_isSharedCheck_1033_ == 0)
{
v___x_1015_ = v_x_1002_;
v_isShared_1016_ = v_isSharedCheck_1033_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_a_1013_);
lean_dec(v_x_1002_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1033_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
uint8_t v_stopped_1017_; 
v_stopped_1017_ = lean_ctor_get_uint8(v_a_1013_, sizeof(void*)*2);
if (v_stopped_1017_ == 0)
{
lean_object* v_ctx_1018_; lean_object* v_watchdog_1019_; lean_object* v___f_1020_; lean_object* v___f_1021_; lean_object* v___x_1022_; lean_object* v___f_1023_; lean_object* v___x_1024_; uint8_t v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1028_; 
v_ctx_1018_ = lean_ctor_get(v_a_1013_, 0);
lean_inc_ref_n(v_ctx_1018_, 2);
v_watchdog_1019_ = lean_ctor_get(v_a_1013_, 1);
lean_inc_ref(v_watchdog_1019_);
lean_dec(v_a_1013_);
lean_inc_ref(v_val_999_);
lean_inc_ref(v_outbox_997_);
v___f_1020_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_1020_, 0, v_ctx_1018_);
lean_closure_set(v___f_1020_, 1, v_outbox_997_);
lean_closure_set(v___f_1020_, 2, v___f_998_);
lean_closure_set(v___f_1020_, 3, v_val_999_);
lean_closure_set(v___f_1020_, 4, v___f_1000_);
v___f_1021_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___closed__0));
v___x_1022_ = lean_box(v_stopped_1017_);
v___f_1023_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7___boxed), 9, 7);
lean_closure_set(v___f_1023_, 0, v_ctx_1018_);
lean_closure_set(v___f_1023_, 1, v_val_999_);
lean_closure_set(v___f_1023_, 2, v___f_1021_);
lean_closure_set(v___f_1023_, 3, v___f_1020_);
lean_closure_set(v___f_1023_, 4, v_outbox_997_);
lean_closure_set(v___f_1023_, 5, v___x_1022_);
lean_closure_set(v___f_1023_, 6, v___f_1001_);
v___x_1024_ = lean_unsigned_to_nat(0u);
v___x_1025_ = l_Std_Async_Watchdog_hasFired(v_watchdog_1019_);
v___x_1026_ = lean_box(v___x_1025_);
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 0, v___x_1026_);
v___x_1028_ = v___x_1015_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v___x_1026_);
v___x_1028_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1028_);
v___x_1030_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1024_, v_stopped_1017_, v___x_1029_, v___f_1023_);
return v___x_1030_;
}
}
else
{
lean_object* v___x_1032_; 
lean_del_object(v___x_1015_);
lean_dec(v_a_1013_);
lean_dec_ref(v___f_1001_);
lean_dec_ref(v___f_1000_);
lean_dec_ref(v_val_999_);
lean_dec_ref(v___f_998_);
lean_dec_ref(v_outbox_997_);
v___x_1032_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_1032_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___boxed(lean_object* v_outbox_1034_, lean_object* v___f_1035_, lean_object* v_val_1036_, lean_object* v___f_1037_, lean_object* v___f_1038_, lean_object* v_x_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8(v_outbox_1034_, v___f_1035_, v_val_1036_, v___f_1037_, v___f_1038_, v_x_1039_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9(lean_object* v_outbox_1042_, lean_object* v___f_1043_, lean_object* v___f_1044_, lean_object* v___f_1045_, lean_object* v_x_1046_){
_start:
{
if (lean_obj_tag(v_x_1046_) == 0)
{
lean_object* v_a_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1056_; 
lean_dec_ref(v___f_1045_);
lean_dec_ref(v___f_1044_);
lean_dec_ref(v___f_1043_);
lean_dec_ref(v_outbox_1042_);
v_a_1048_ = lean_ctor_get(v_x_1046_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_x_1046_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1050_ = v_x_1046_;
v_isShared_1051_ = v_isSharedCheck_1056_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_a_1048_);
lean_dec(v_x_1046_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1056_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v___x_1053_; 
if (v_isShared_1051_ == 0)
{
v___x_1053_ = v___x_1050_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_a_1048_);
v___x_1053_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
lean_object* v___x_1054_; 
v___x_1054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1054_, 0, v___x_1053_);
return v___x_1054_;
}
}
}
else
{
lean_object* v_a_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1079_; 
v_a_1057_ = lean_ctor_get(v_x_1046_, 0);
v_isSharedCheck_1079_ = !lean_is_exclusive(v_x_1046_);
if (v_isSharedCheck_1079_ == 0)
{
v___x_1059_ = v_x_1046_;
v_isShared_1060_ = v_isSharedCheck_1079_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_a_1057_);
lean_dec(v_x_1046_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1079_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
if (lean_obj_tag(v_a_1057_) == 1)
{
lean_object* v_val_1061_; lean_object* v___x_1063_; uint8_t v_isShared_1064_; uint8_t v_isSharedCheck_1077_; 
v_val_1061_ = lean_ctor_get(v_a_1057_, 0);
v_isSharedCheck_1077_ = !lean_is_exclusive(v_a_1057_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1063_ = v_a_1057_;
v_isShared_1064_ = v_isSharedCheck_1077_;
goto v_resetjp_1062_;
}
else
{
lean_inc(v_val_1061_);
lean_dec(v_a_1057_);
v___x_1063_ = lean_box(0);
v_isShared_1064_ = v_isSharedCheck_1077_;
goto v_resetjp_1062_;
}
v_resetjp_1062_:
{
lean_object* v_timer_1065_; lean_object* v___f_1066_; lean_object* v___x_1067_; uint8_t v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1071_; 
v_timer_1065_ = lean_ctor_get(v_outbox_1042_, 4);
lean_inc(v_timer_1065_);
v___f_1066_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___boxed), 7, 5);
lean_closure_set(v___f_1066_, 0, v_outbox_1042_);
lean_closure_set(v___f_1066_, 1, v___f_1043_);
lean_closure_set(v___f_1066_, 2, v_val_1061_);
lean_closure_set(v___f_1066_, 3, v___f_1044_);
lean_closure_set(v___f_1066_, 4, v___f_1045_);
v___x_1067_ = lean_unsigned_to_nat(0u);
v___x_1068_ = 0;
v___x_1069_ = lean_st_ref_get(v_timer_1065_);
lean_dec(v_timer_1065_);
if (v_isShared_1060_ == 0)
{
lean_ctor_set(v___x_1059_, 0, v___x_1069_);
v___x_1071_ = v___x_1059_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v___x_1069_);
v___x_1071_ = v_reuseFailAlloc_1076_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
lean_object* v___x_1073_; 
if (v_isShared_1064_ == 0)
{
lean_ctor_set_tag(v___x_1063_, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1071_);
v___x_1073_ = v___x_1063_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v___x_1071_);
v___x_1073_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
lean_object* v___x_1074_; 
v___x_1074_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1067_, v___x_1068_, v___x_1073_, v___f_1066_);
return v___x_1074_;
}
}
}
}
else
{
lean_object* v___x_1078_; 
lean_del_object(v___x_1059_);
lean_dec(v_a_1057_);
lean_dec_ref(v___f_1045_);
lean_dec_ref(v___f_1044_);
lean_dec_ref(v___f_1043_);
lean_dec_ref(v_outbox_1042_);
v___x_1078_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_1078_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9___boxed(lean_object* v_outbox_1080_, lean_object* v___f_1081_, lean_object* v___f_1082_, lean_object* v___f_1083_, lean_object* v_x_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_res_1086_; 
v_res_1086_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9(v_outbox_1080_, v___f_1081_, v___f_1082_, v___f_1083_, v_x_1084_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg(lean_object* v_outbox_1087_){
_start:
{
lean_object* v___f_1089_; lean_object* v___f_1090_; lean_object* v___f_1091_; lean_object* v___x_1092_; uint8_t v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___f_1089_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__0));
v___f_1090_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__1));
lean_inc_ref(v_outbox_1087_);
v___f_1091_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9___boxed), 6, 4);
lean_closure_set(v___f_1091_, 0, v_outbox_1087_);
lean_closure_set(v___f_1091_, 1, v___f_1090_);
lean_closure_set(v___f_1091_, 2, v___f_1089_);
lean_closure_set(v___f_1091_, 3, v___f_1089_);
v___x_1092_ = lean_unsigned_to_nat(0u);
v___x_1093_ = 0;
v___x_1094_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_1087_);
lean_dec_ref(v_outbox_1087_);
v___x_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1094_);
v___x_1096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1096_, 0, v___x_1095_);
v___x_1097_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1092_, v___x_1093_, v___x_1096_, v___f_1091_);
return v___x_1097_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___boxed(lean_object* v_outbox_1098_, lean_object* v_a_1099_){
_start:
{
lean_object* v_res_1100_; 
v_res_1100_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_1098_);
return v_res_1100_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle(lean_object* v_00_u03b1_1101_, lean_object* v_outbox_1102_){
_start:
{
lean_object* v___x_1104_; 
v___x_1104_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_1102_);
return v___x_1104_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___boxed(lean_object* v_00_u03b1_1105_, lean_object* v_outbox_1106_, lean_object* v_a_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l_Std_Http_Internal_Outbox_awaitIdle(v_00_u03b1_1105_, v_outbox_1106_);
return v_res_1108_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_failed___redArg(lean_object* v_outbox_1109_){
_start:
{
lean_object* v_state_1111_; lean_object* v___x_1112_; uint8_t v_failed_1113_; 
v_state_1111_ = lean_ctor_get(v_outbox_1109_, 3);
v___x_1112_ = lean_st_ref_get(v_state_1111_);
v_failed_1113_ = lean_ctor_get_uint8(v___x_1112_, sizeof(void*)*4 + 1);
lean_dec(v___x_1112_);
return v_failed_1113_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_failed___redArg___boxed(lean_object* v_outbox_1114_, lean_object* v_a_1115_){
_start:
{
uint8_t v_res_1116_; lean_object* v_r_1117_; 
v_res_1116_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_1114_);
lean_dec_ref(v_outbox_1114_);
v_r_1117_ = lean_box(v_res_1116_);
return v_r_1117_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_failed(lean_object* v_00_u03b1_1118_, lean_object* v_outbox_1119_){
_start:
{
uint8_t v___x_1121_; 
v___x_1121_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_1119_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_failed___boxed(lean_object* v_00_u03b1_1122_, lean_object* v_outbox_1123_, lean_object* v_a_1124_){
_start:
{
uint8_t v_res_1125_; lean_object* v_r_1126_; 
v_res_1125_ = l_Std_Http_Internal_Outbox_failed(v_00_u03b1_1122_, v_outbox_1123_);
lean_dec_ref(v_outbox_1123_);
v_r_1126_ = lean_box(v_res_1125_);
return v_r_1126_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0(lean_object* v_x_1127_){
_start:
{
uint8_t v___y_1130_; 
if (lean_obj_tag(v_x_1127_) == 0)
{
lean_object* v___x_1134_; 
v___x_1134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1134_, 0, v_x_1127_);
return v___x_1134_;
}
else
{
lean_object* v_a_1135_; uint8_t v___x_1136_; 
v_a_1135_ = lean_ctor_get(v_x_1127_, 0);
lean_inc(v_a_1135_);
lean_dec_ref_known(v_x_1127_, 1);
v___x_1136_ = lean_unbox(v_a_1135_);
lean_dec(v_a_1135_);
if (v___x_1136_ == 0)
{
uint8_t v___x_1137_; 
v___x_1137_ = 1;
v___y_1130_ = v___x_1137_;
goto v___jp_1129_;
}
else
{
uint8_t v___x_1138_; 
v___x_1138_ = 0;
v___y_1130_ = v___x_1138_;
goto v___jp_1129_;
}
}
v___jp_1129_:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1131_ = lean_box(v___y_1130_);
v___x_1132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1132_, 0, v___x_1131_);
v___x_1133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
return v___x_1133_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0___boxed(lean_object* v_x_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v_res_1141_; 
v_res_1141_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0(v_x_1139_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1(lean_object* v_outbox_1142_, lean_object* v___f_1143_, lean_object* v_x_1144_){
_start:
{
if (lean_obj_tag(v_x_1144_) == 0)
{
lean_object* v_a_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1154_; 
lean_dec_ref(v___f_1143_);
v_a_1146_ = lean_ctor_get(v_x_1144_, 0);
v_isSharedCheck_1154_ = !lean_is_exclusive(v_x_1144_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1148_ = v_x_1144_;
v_isShared_1149_ = v_isSharedCheck_1154_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_a_1146_);
lean_dec(v_x_1144_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1154_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1151_; 
if (v_isShared_1149_ == 0)
{
v___x_1151_ = v___x_1148_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v_a_1146_);
v___x_1151_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
lean_object* v___x_1152_; 
v___x_1152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1151_);
return v___x_1152_;
}
}
}
else
{
lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1167_; 
v_isSharedCheck_1167_ = !lean_is_exclusive(v_x_1144_);
if (v_isSharedCheck_1167_ == 0)
{
lean_object* v_unused_1168_; 
v_unused_1168_ = lean_ctor_get(v_x_1144_, 0);
lean_dec(v_unused_1168_);
v___x_1156_ = v_x_1144_;
v_isShared_1157_ = v_isSharedCheck_1167_;
goto v_resetjp_1155_;
}
else
{
lean_dec(v_x_1144_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1167_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1158_; uint8_t v___x_1159_; uint8_t v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1163_; 
v___x_1158_ = lean_unsigned_to_nat(0u);
v___x_1159_ = 0;
v___x_1160_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_1142_);
v___x_1161_ = lean_box(v___x_1160_);
if (v_isShared_1157_ == 0)
{
lean_ctor_set(v___x_1156_, 0, v___x_1161_);
v___x_1163_ = v___x_1156_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v___x_1161_);
v___x_1163_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; 
v___x_1164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1163_);
v___x_1165_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1158_, v___x_1159_, v___x_1164_, v___f_1143_);
return v___x_1165_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1___boxed(lean_object* v_outbox_1169_, lean_object* v___f_1170_, lean_object* v_x_1171_, lean_object* v___y_1172_){
_start:
{
lean_object* v_res_1173_; 
v_res_1173_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1(v_outbox_1169_, v___f_1170_, v_x_1171_);
lean_dec_ref(v_outbox_1169_);
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg(lean_object* v_outbox_1175_){
_start:
{
lean_object* v___f_1177_; lean_object* v___f_1178_; lean_object* v___x_1179_; uint8_t v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___f_1177_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitWritten___redArg___closed__0));
lean_inc_ref(v_outbox_1175_);
v___f_1178_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1178_, 0, v_outbox_1175_);
lean_closure_set(v___f_1178_, 1, v___f_1177_);
v___x_1179_ = lean_unsigned_to_nat(0u);
v___x_1180_ = 0;
v___x_1181_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_1175_);
v___x_1182_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1179_, v___x_1180_, v___x_1181_, v___f_1178_);
return v___x_1182_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___boxed(lean_object* v_outbox_1183_, lean_object* v_a_1184_){
_start:
{
lean_object* v_res_1185_; 
v_res_1185_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg(v_outbox_1183_);
return v_res_1185_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten(lean_object* v_00_u03b1_1186_, lean_object* v_outbox_1187_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg(v_outbox_1187_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___boxed(lean_object* v_00_u03b1_1190_, lean_object* v_outbox_1191_, lean_object* v_a_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l_Std_Http_Internal_Outbox_awaitWritten(v_00_u03b1_1190_, v_outbox_1191_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___redArg(lean_object* v_outbox_1194_){
_start:
{
lean_object* v_state_1196_; lean_object* v___x_1197_; lean_object* v_queued_1198_; lean_object* v_queuedBytes_1199_; uint8_t v_writing_1200_; uint8_t v_failed_1201_; lean_object* v_error_1202_; lean_object* v_idle_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1212_; 
v_state_1196_ = lean_ctor_get(v_outbox_1194_, 3);
v___x_1197_ = lean_st_ref_take(v_state_1196_);
v_queued_1198_ = lean_ctor_get(v___x_1197_, 0);
v_queuedBytes_1199_ = lean_ctor_get(v___x_1197_, 1);
v_writing_1200_ = lean_ctor_get_uint8(v___x_1197_, sizeof(void*)*4);
v_failed_1201_ = lean_ctor_get_uint8(v___x_1197_, sizeof(void*)*4 + 1);
v_error_1202_ = lean_ctor_get(v___x_1197_, 2);
v_idle_1203_ = lean_ctor_get(v___x_1197_, 3);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___x_1197_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1205_ = v___x_1197_;
v_isShared_1206_ = v_isSharedCheck_1212_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_idle_1203_);
lean_inc(v_error_1202_);
lean_inc(v_queuedBytes_1199_);
lean_inc(v_queued_1198_);
lean_dec(v___x_1197_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1212_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v___x_1207_; lean_object* v___x_1209_; 
v___x_1207_ = lean_box(0);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 2, v___x_1207_);
v___x_1209_ = v___x_1205_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v_queued_1198_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_queuedBytes_1199_);
lean_ctor_set(v_reuseFailAlloc_1211_, 2, v___x_1207_);
lean_ctor_set(v_reuseFailAlloc_1211_, 3, v_idle_1203_);
lean_ctor_set_uint8(v_reuseFailAlloc_1211_, sizeof(void*)*4, v_writing_1200_);
lean_ctor_set_uint8(v_reuseFailAlloc_1211_, sizeof(void*)*4 + 1, v_failed_1201_);
v___x_1209_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
lean_object* v___x_1210_; 
v___x_1210_ = lean_st_ref_put(v_state_1196_, v___x_1209_);
return v_error_1202_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___redArg___boxed(lean_object* v_outbox_1213_, lean_object* v_a_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = l_Std_Http_Internal_Outbox_takeError_x3f___redArg(v_outbox_1213_);
lean_dec_ref(v_outbox_1213_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f(lean_object* v_00_u03b1_1216_, lean_object* v_outbox_1217_){
_start:
{
lean_object* v___x_1219_; 
v___x_1219_ = l_Std_Http_Internal_Outbox_takeError_x3f___redArg(v_outbox_1217_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___boxed(lean_object* v_00_u03b1_1220_, lean_object* v_outbox_1221_, lean_object* v_a_1222_){
_start:
{
lean_object* v_res_1223_; 
v_res_1223_ = l_Std_Http_Internal_Outbox_takeError_x3f(v_00_u03b1_1220_, v_outbox_1221_);
lean_dec_ref(v_outbox_1221_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0(lean_object* v_limit_1229_, lean_object* v_outbox_1230_, lean_object* v_x_1231_){
_start:
{
if (lean_obj_tag(v_x_1231_) == 0)
{
lean_object* v_a_1233_; lean_object* v___x_1235_; uint8_t v_isShared_1236_; uint8_t v_isSharedCheck_1241_; 
lean_dec_ref(v_outbox_1230_);
v_a_1233_ = lean_ctor_get(v_x_1231_, 0);
v_isSharedCheck_1241_ = !lean_is_exclusive(v_x_1231_);
if (v_isSharedCheck_1241_ == 0)
{
v___x_1235_ = v_x_1231_;
v_isShared_1236_ = v_isSharedCheck_1241_;
goto v_resetjp_1234_;
}
else
{
lean_inc(v_a_1233_);
lean_dec(v_x_1231_);
v___x_1235_ = lean_box(0);
v_isShared_1236_ = v_isSharedCheck_1241_;
goto v_resetjp_1234_;
}
v_resetjp_1234_:
{
lean_object* v___x_1238_; 
if (v_isShared_1236_ == 0)
{
v___x_1238_ = v___x_1235_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1240_; 
v_reuseFailAlloc_1240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1240_, 0, v_a_1233_);
v___x_1238_ = v_reuseFailAlloc_1240_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
lean_object* v___x_1239_; 
v___x_1239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1238_);
return v___x_1239_;
}
}
}
else
{
lean_object* v_a_1242_; lean_object* v___x_1244_; uint8_t v_isShared_1245_; uint8_t v_isSharedCheck_1261_; 
v_a_1242_ = lean_ctor_get(v_x_1231_, 0);
v_isSharedCheck_1261_ = !lean_is_exclusive(v_x_1231_);
if (v_isSharedCheck_1261_ == 0)
{
v___x_1244_ = v_x_1231_;
v_isShared_1245_ = v_isSharedCheck_1261_;
goto v_resetjp_1243_;
}
else
{
lean_inc(v_a_1242_);
lean_dec(v_x_1231_);
v___x_1244_ = lean_box(0);
v_isShared_1245_ = v_isSharedCheck_1261_;
goto v_resetjp_1243_;
}
v_resetjp_1243_:
{
if (lean_obj_tag(v_a_1242_) == 0)
{
lean_object* v___x_1246_; 
lean_del_object(v___x_1244_);
lean_dec_ref(v_outbox_1230_);
v___x_1246_ = ((lean_object*)(l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__1));
return v___x_1246_;
}
else
{
lean_object* v_val_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1260_; 
v_val_1247_ = lean_ctor_get(v_a_1242_, 0);
v_isSharedCheck_1260_ = !lean_is_exclusive(v_a_1242_);
if (v_isSharedCheck_1260_ == 0)
{
v___x_1249_ = v_a_1242_;
v_isShared_1250_ = v_isSharedCheck_1260_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_val_1247_);
lean_dec(v_a_1242_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1260_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
uint8_t v___x_1251_; 
v___x_1251_ = lean_nat_dec_le(v_val_1247_, v_limit_1229_);
lean_dec(v_val_1247_);
if (v___x_1251_ == 0)
{
lean_object* v___x_1252_; 
lean_del_object(v___x_1249_);
lean_del_object(v___x_1244_);
v___x_1252_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg(v_outbox_1230_);
return v___x_1252_;
}
else
{
lean_object* v___x_1253_; lean_object* v___x_1255_; 
lean_dec_ref(v_outbox_1230_);
v___x_1253_ = lean_box(v___x_1251_);
if (v_isShared_1245_ == 0)
{
lean_ctor_set(v___x_1244_, 0, v___x_1253_);
v___x_1255_ = v___x_1244_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v___x_1253_);
v___x_1255_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
lean_object* v___x_1257_; 
if (v_isShared_1250_ == 0)
{
lean_ctor_set_tag(v___x_1249_, 0);
lean_ctor_set(v___x_1249_, 0, v___x_1255_);
v___x_1257_ = v___x_1249_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v___x_1255_);
v___x_1257_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
return v___x_1257_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0___boxed(lean_object* v_limit_1262_, lean_object* v_outbox_1263_, lean_object* v_x_1264_, lean_object* v___y_1265_){
_start:
{
lean_object* v_res_1266_; 
v_res_1266_ = l_Std_Http_Internal_Outbox_push___redArg___lam__0(v_limit_1262_, v_outbox_1263_, v_x_1264_);
lean_dec(v_limit_1262_);
return v_res_1266_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg(lean_object* v_inst_1267_, lean_object* v_outbox_1268_, lean_object* v_buffer_1269_, lean_object* v_limit_1270_){
_start:
{
lean_object* v___f_1272_; lean_object* v___x_1273_; uint8_t v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; 
lean_inc_ref(v_outbox_1268_);
v___f_1272_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_push___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1272_, 0, v_limit_1270_);
lean_closure_set(v___f_1272_, 1, v_outbox_1268_);
v___x_1273_ = lean_unsigned_to_nat(0u);
v___x_1274_ = 0;
v___x_1275_ = l_Std_Http_Internal_Outbox_send___redArg(v_inst_1267_, v_outbox_1268_, v_buffer_1269_);
v___x_1276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1275_);
v___x_1277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1277_, 0, v___x_1276_);
v___x_1278_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1273_, v___x_1274_, v___x_1277_, v___f_1272_);
return v___x_1278_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___boxed(lean_object* v_inst_1279_, lean_object* v_outbox_1280_, lean_object* v_buffer_1281_, lean_object* v_limit_1282_, lean_object* v_a_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l_Std_Http_Internal_Outbox_push___redArg(v_inst_1279_, v_outbox_1280_, v_buffer_1281_, v_limit_1282_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push(lean_object* v_00_u03b1_1285_, lean_object* v_inst_1286_, lean_object* v_outbox_1287_, lean_object* v_buffer_1288_, lean_object* v_limit_1289_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = l_Std_Http_Internal_Outbox_push___redArg(v_inst_1286_, v_outbox_1287_, v_buffer_1288_, v_limit_1289_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___boxed(lean_object* v_00_u03b1_1292_, lean_object* v_inst_1293_, lean_object* v_outbox_1294_, lean_object* v_buffer_1295_, lean_object* v_limit_1296_, lean_object* v_a_1297_){
_start:
{
lean_object* v_res_1298_; 
v_res_1298_ = l_Std_Http_Internal_Outbox_push(v_00_u03b1_1292_, v_inst_1293_, v_outbox_1294_, v_buffer_1295_, v_limit_1296_);
return v_res_1298_;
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
