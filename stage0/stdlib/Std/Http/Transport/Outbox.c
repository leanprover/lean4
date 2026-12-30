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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_Async_Watchdog_new(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new___boxed(lean_object*);
static const lean_ctor_object l_Std_Http_Internal_Outbox_new___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Std_Http_Internal_Outbox_new___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_new___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Outbox_new___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Outbox_new(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__0_value;
static const lean_closure_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__1 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__1_value;
static const lean_ctor_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__0 = (const lean_object*)&l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__0_value;
static const lean_closure_object l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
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
LEAN_EXPORT struct lean_results_1 l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new(){
_start:
{
lean_object* v___x_2_; lean_object* v___y_3_; uint8_t v___y_4_; 
v___x_2_ = l_Std_CancellationContext_new();
lean_inc_ref(v___x_2_);
{
struct lean_results_1 _res = l_Std_Async_Watchdog_new(v___x_2_);
v___y_3_ = _res.v0;
v___y_4_ = _res.v1;
}
if (v___y_4_ == 0)
{
uint8_t v___x_5_; lean_object* v___x_6_; uint8_t v_tag_7_; 
v___x_5_ = 0;
v___x_6_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_6_, 0, v___x_2_);
lean_ctor_set(v___x_6_, 1, v___y_3_);
lean_ctor_set_uint8(v___x_6_, sizeof(void*)*2, v___x_5_);
v_tag_7_ = 0;
struct lean_results_1 _res = {v___x_6_, v_tag_7_};
return _res;
}
else
{
uint8_t v_tag_8_; 
lean_dec_ref(v___x_2_);
v_tag_8_ = 1;
struct lean_results_1 _res = {v___y_3_, v_tag_8_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new___boxed(lean_object* v_a_9_){
_start:
{
lean_object* v_res_10_; 
{
struct lean_results_1 _res = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
v_res_10_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_10_, 0, _res.v0);
}
return v_res_10_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Outbox_new___redArg(lean_object* v_socket_16_, lean_object* v_writeTimeout_17_, lean_object* v_maxWriteBytes_18_){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___y_22_; uint8_t v___y_23_; 
v___x_20_ = ((lean_object*)(l_Std_Http_Internal_Outbox_new___redArg___closed__0));
v___x_21_ = lean_st_mk_ref(v___x_20_);
{
struct lean_results_1 _res = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
v___y_22_ = _res.v0;
v___y_23_ = _res.v1;
}
if (v___y_23_ == 0)
{
lean_object* v___x_24_; lean_object* v___x_25_; uint8_t v_tag_26_; 
v___x_24_ = lean_st_mk_ref(v___y_22_);
v___x_25_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_25_, 0, v_socket_16_);
lean_ctor_set(v___x_25_, 1, v_writeTimeout_17_);
lean_ctor_set(v___x_25_, 2, v_maxWriteBytes_18_);
lean_ctor_set(v___x_25_, 3, v___x_21_);
lean_ctor_set(v___x_25_, 4, v___x_24_);
v_tag_26_ = 0;
struct lean_results_1 _res = {v___x_25_, v_tag_26_};
return _res;
}
else
{
uint8_t v_tag_27_; 
lean_dec(v___x_21_);
lean_dec(v_maxWriteBytes_18_);
lean_dec(v_writeTimeout_17_);
lean_dec(v_socket_16_);
v_tag_27_ = 1;
struct lean_results_1 _res = {v___y_22_, v_tag_27_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___redArg___boxed(lean_object* v_socket_28_, lean_object* v_writeTimeout_29_, lean_object* v_maxWriteBytes_30_, lean_object* v_a_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l_Std_Http_Internal_Outbox_new___redArg(v_socket_28_, v_writeTimeout_29_, v_maxWriteBytes_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Outbox_new(lean_object* v_00_u03b1_33_, lean_object* v_socket_34_, lean_object* v_writeTimeout_35_, lean_object* v_maxWriteBytes_36_){
_start:
{
return l_Std_Http_Internal_Outbox_new___redArg(v_socket_34_, v_writeTimeout_35_, v_maxWriteBytes_36_);
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_new___boxed(lean_object* v_00_u03b1_40_, lean_object* v_socket_41_, lean_object* v_writeTimeout_42_, lean_object* v_maxWriteBytes_43_, lean_object* v_a_44_){
_start:
{
lean_object* v_res_45_; 
{
struct lean_results_1 _res = l_Std_Http_Internal_Outbox_new(v_00_u03b1_40_, v_socket_41_, v_writeTimeout_42_, v_maxWriteBytes_43_);
v_res_45_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_45_, 0, _res.v0);
}
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___redArg(lean_object* v_outbox_46_){
_start:
{
lean_object* v_timer_48_; lean_object* v___x_49_; lean_object* v_ctx_50_; lean_object* v_watchdog_51_; lean_object* v___x_53_; uint8_t v_isShared_54_; uint8_t v_isSharedCheck_62_; 
v_timer_48_ = lean_ctor_get(v_outbox_46_, 4);
v___x_49_ = lean_st_ref_take(v_timer_48_);
v_ctx_50_ = lean_ctor_get(v___x_49_, 0);
v_watchdog_51_ = lean_ctor_get(v___x_49_, 1);
v_isSharedCheck_62_ = !lean_is_exclusive(v___x_49_);
if (v_isSharedCheck_62_ == 0)
{
v___x_53_ = v___x_49_;
v_isShared_54_ = v_isSharedCheck_62_;
goto v_resetjp_52_;
}
else
{
lean_inc(v_watchdog_51_);
lean_inc(v_ctx_50_);
lean_dec(v___x_49_);
v___x_53_ = lean_box(0);
v_isShared_54_ = v_isSharedCheck_62_;
goto v_resetjp_52_;
}
v_resetjp_52_:
{
uint8_t v___x_55_; lean_object* v___x_57_; 
v___x_55_ = 1;
lean_inc_ref(v_ctx_50_);
if (v_isShared_54_ == 0)
{
v___x_57_ = v___x_53_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v_ctx_50_);
lean_ctor_set(v_reuseFailAlloc_61_, 1, v_watchdog_51_);
v___x_57_ = v_reuseFailAlloc_61_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
lean_ctor_set_uint8(v___x_57_, sizeof(void*)*2, v___x_55_);
v___x_58_ = lean_st_ref_put(v_timer_48_, v___x_57_);
v___x_59_ = lean_box(2);
v___x_60_ = l_Std_CancellationContext_cancel(v_ctx_50_, v___x_59_);
return v___x_60_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___redArg___boxed(lean_object* v_outbox_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Std_Http_Internal_Outbox_stop___redArg(v_outbox_63_);
lean_dec_ref(v_outbox_63_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop(lean_object* v_00_u03b1_66_, lean_object* v_outbox_67_){
_start:
{
lean_object* v___x_69_; 
v___x_69_ = l_Std_Http_Internal_Outbox_stop___redArg(v_outbox_67_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_stop___boxed(lean_object* v_00_u03b1_70_, lean_object* v_outbox_71_, lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l_Std_Http_Internal_Outbox_stop(v_00_u03b1_70_, v_outbox_71_);
lean_dec_ref(v_outbox_71_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(lean_object* v_outbox_74_){
_start:
{
lean_object* v___y_76_; uint8_t v___y_77_; 
{
struct lean_results_1 _res = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_Timer_new();
v___y_76_ = _res.v0;
v___y_77_ = _res.v1;
}
if (v___y_77_ == 0)
{
lean_object* v_timer_78_; lean_object* v___x_79_; uint8_t v_fst_81_; lean_object* v_snd_82_; uint8_t v_stopped_88_; 
v_timer_78_ = lean_ctor_get(v_outbox_74_, 4);
v___x_79_ = lean_st_ref_take(v_timer_78_);
v_stopped_88_ = lean_ctor_get_uint8(v___x_79_, sizeof(void*)*2);
if (v_stopped_88_ == 0)
{
uint8_t v___x_89_; 
lean_dec(v___x_79_);
v___x_89_ = 1;
lean_inc(v___y_76_);
v_fst_81_ = v___x_89_;
v_snd_82_ = v___y_76_;
goto v___jp_80_;
}
else
{
uint8_t v___x_90_; 
v___x_90_ = 0;
v_fst_81_ = v___x_90_;
v_snd_82_ = v___x_79_;
goto v___jp_80_;
}
v___jp_80_:
{
lean_object* v___x_83_; 
v___x_83_ = lean_st_ref_put(v_timer_78_, v_snd_82_);
if (v_fst_81_ == 0)
{
lean_object* v_ctx_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v_ctx_84_ = lean_ctor_get(v___y_76_, 0);
lean_inc_ref(v_ctx_84_);
lean_dec(v___y_76_);
v___x_85_ = lean_box(2);
v___x_86_ = l_Std_CancellationContext_cancel(v_ctx_84_, v___x_85_);
return v___x_86_;
}
else
{
lean_object* v___x_87_; 
lean_dec(v___y_76_);
v___x_87_ = lean_box(0);
return v___x_87_;
}
}
}
else
{
lean_object* v___x_91_; 
lean_dec(v___y_76_);
v___x_91_ = lean_box(0);
return v___x_91_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg___boxed(lean_object* v_outbox_92_, lean_object* v_a_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(v_outbox_92_);
lean_dec_ref(v_outbox_92_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew(lean_object* v_00_u03b1_95_, lean_object* v_outbox_96_){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(v_outbox_96_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___boxed(lean_object* v_00_u03b1_99_, lean_object* v_outbox_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew(v_00_u03b1_99_, v_outbox_100_);
lean_dec_ref(v_outbox_100_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(lean_object* v_as_103_, size_t v_i_104_, size_t v_stop_105_, lean_object* v_b_106_){
_start:
{
uint8_t v___x_107_; 
v___x_107_ = lean_usize_dec_eq(v_i_104_, v_stop_105_);
if (v___x_107_ == 0)
{
size_t v___x_108_; size_t v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_108_ = ((size_t)1ULL);
v___x_109_ = lean_usize_sub(v_i_104_, v___x_108_);
v___x_110_ = lean_array_uget_borrowed(v_as_103_, v___x_109_);
v___x_111_ = l_Array_append___redArg(v_b_106_, v___x_110_);
v_i_104_ = v___x_109_;
v_b_106_ = v___x_111_;
goto _start;
}
else
{
return v_b_106_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0___boxed(lean_object* v_as_113_, lean_object* v_i_114_, lean_object* v_stop_115_, lean_object* v_b_116_){
_start:
{
size_t v_i_boxed_117_; size_t v_stop_boxed_118_; lean_object* v_res_119_; 
v_i_boxed_117_ = lean_unbox_usize(v_i_114_);
lean_dec(v_i_114_);
v_stop_boxed_118_ = lean_unbox_usize(v_stop_115_);
lean_dec(v_stop_115_);
v_res_119_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(v_as_113_, v_i_boxed_117_, v_stop_boxed_118_, v_b_116_);
lean_dec_ref(v_as_113_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0(lean_object* v_init_120_, lean_object* v_l_121_){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_122_ = lean_array_mk(v_l_121_);
v___x_123_ = lean_array_get_size(v___x_122_);
v___x_124_ = lean_unsigned_to_nat(0u);
v___x_125_ = lean_nat_dec_lt(v___x_124_, v___x_123_);
if (v___x_125_ == 0)
{
lean_dec_ref(v___x_122_);
return v_init_120_;
}
else
{
size_t v___x_126_; size_t v___x_127_; lean_object* v___x_128_; 
v___x_126_ = lean_usize_of_nat(v___x_123_);
v___x_127_ = ((size_t)0ULL);
v___x_128_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0_spec__0(v___x_122_, v___x_126_, v___x_127_, v_init_120_);
lean_dec_ref(v___x_122_);
return v___x_128_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued(lean_object* v_x_131_){
_start:
{
lean_object* v_batches_133_; 
if (lean_obj_tag(v_x_131_) == 1)
{
lean_object* v_tail_136_; 
v_tail_136_ = lean_ctor_get(v_x_131_, 1);
if (lean_obj_tag(v_tail_136_) == 0)
{
lean_object* v_head_137_; 
v_head_137_ = lean_ctor_get(v_x_131_, 0);
lean_inc(v_head_137_);
lean_dec_ref_known(v_x_131_, 2);
return v_head_137_;
}
else
{
v_batches_133_ = v_x_131_;
goto v___jp_132_;
}
}
else
{
v_batches_133_ = v_x_131_;
goto v___jp_132_;
}
v___jp_132_:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_135_ = l_List_foldrTR___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued_spec__0(v___x_134_, v_batches_133_);
return v___x_135_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0(lean_object* v_val_138_, lean_object* v_as_139_, size_t v_i_140_, size_t v_stop_141_, lean_object* v_b_142_){
_start:
{
lean_object* v___y_144_; uint8_t v___x_148_; 
v___x_148_ = lean_usize_dec_eq(v_i_140_, v_stop_141_);
if (v___x_148_ == 0)
{
lean_object* v_snd_149_; lean_object* v_fst_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_186_; 
v_snd_149_ = lean_ctor_get(v_b_142_, 1);
v_fst_150_ = lean_ctor_get(v_b_142_, 0);
v_isSharedCheck_186_ = !lean_is_exclusive(v_b_142_);
if (v_isSharedCheck_186_ == 0)
{
v___x_152_ = v_b_142_;
v_isShared_153_ = v_isSharedCheck_186_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_snd_149_);
lean_inc(v_fst_150_);
lean_dec(v_b_142_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_186_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v_fst_154_; lean_object* v_snd_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_185_; 
v_fst_154_ = lean_ctor_get(v_snd_149_, 0);
v_snd_155_ = lean_ctor_get(v_snd_149_, 1);
v_isSharedCheck_185_ = !lean_is_exclusive(v_snd_149_);
if (v_isSharedCheck_185_ == 0)
{
v___x_157_ = v_snd_149_;
v_isShared_158_ = v_isSharedCheck_185_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_snd_155_);
lean_inc(v_fst_154_);
lean_dec(v_snd_149_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_185_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_159_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_159_ = lean_array_uget_borrowed(v_as_139_, v_i_140_);
v___x_168_ = lean_array_get_size(v_fst_154_);
v___x_169_ = lean_unsigned_to_nat(0u);
v___x_170_ = lean_nat_dec_eq(v___x_168_, v___x_169_);
if (v___x_170_ == 0)
{
goto v___jp_160_;
}
else
{
uint8_t v___x_171_; 
v___x_171_ = lean_nat_dec_le(v_val_138_, v_snd_155_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
lean_del_object(v___x_157_);
lean_del_object(v___x_152_);
v___x_172_ = lean_byte_array_size(v___x_159_);
v___x_173_ = lean_nat_add(v_snd_155_, v___x_172_);
v___x_174_ = lean_nat_dec_le(v___x_173_, v_val_138_);
if (v___x_174_ == 0)
{
lean_object* v_cut_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
lean_dec(v___x_173_);
v_cut_175_ = lean_nat_sub(v_val_138_, v_snd_155_);
lean_dec(v_snd_155_);
v___x_176_ = l_ByteArray_extract(v___x_159_, v___x_169_, v_cut_175_);
v___x_177_ = lean_array_push(v_fst_150_, v___x_176_);
v___x_178_ = l_ByteArray_extract(v___x_159_, v_cut_175_, v___x_172_);
lean_dec(v_cut_175_);
v___x_179_ = lean_array_push(v_fst_154_, v___x_178_);
lean_inc(v_val_138_);
v___x_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
lean_ctor_set(v___x_180_, 1, v_val_138_);
v___x_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_181_, 0, v___x_177_);
lean_ctor_set(v___x_181_, 1, v___x_180_);
v___y_144_ = v___x_181_;
goto v___jp_143_;
}
else
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
lean_dec(v_snd_155_);
lean_inc(v___x_159_);
v___x_182_ = lean_array_push(v_fst_150_, v___x_159_);
v___x_183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_183_, 0, v_fst_154_);
lean_ctor_set(v___x_183_, 1, v___x_173_);
v___x_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_184_, 0, v___x_182_);
lean_ctor_set(v___x_184_, 1, v___x_183_);
v___y_144_ = v___x_184_;
goto v___jp_143_;
}
}
else
{
goto v___jp_160_;
}
}
v___jp_160_:
{
lean_object* v___x_161_; lean_object* v___x_163_; 
lean_inc(v___x_159_);
v___x_161_ = lean_array_push(v_fst_154_, v___x_159_);
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 0, v___x_161_);
v___x_163_ = v___x_157_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v___x_161_);
lean_ctor_set(v_reuseFailAlloc_167_, 1, v_snd_155_);
v___x_163_ = v_reuseFailAlloc_167_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
lean_object* v___x_165_; 
if (v_isShared_153_ == 0)
{
lean_ctor_set(v___x_152_, 1, v___x_163_);
v___x_165_ = v___x_152_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_fst_150_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v___x_163_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
v___y_144_ = v___x_165_;
goto v___jp_143_;
}
}
}
}
}
}
else
{
lean_dec(v_val_138_);
return v_b_142_;
}
v___jp_143_:
{
size_t v___x_145_; size_t v___x_146_; 
v___x_145_ = ((size_t)1ULL);
v___x_146_ = lean_usize_add(v_i_140_, v___x_145_);
v_i_140_ = v___x_146_;
v_b_142_ = v___y_144_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0___boxed(lean_object* v_val_187_, lean_object* v_as_188_, lean_object* v_i_189_, lean_object* v_stop_190_, lean_object* v_b_191_){
_start:
{
size_t v_i_boxed_192_; size_t v_stop_boxed_193_; lean_object* v_res_194_; 
v_i_boxed_192_ = lean_unbox_usize(v_i_189_);
lean_dec(v_i_189_);
v_stop_boxed_193_ = lean_unbox_usize(v_stop_190_);
lean_dec(v_stop_190_);
v_res_194_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0(v_val_187_, v_as_188_, v_i_boxed_192_, v_stop_boxed_193_, v_b_191_);
lean_dec_ref(v_as_188_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split(lean_object* v_limit_203_, lean_object* v_data_204_){
_start:
{
if (!lean_is_scalar(v_limit_203_))
{
lean_object* v_val_207_; lean_object* v___x_208_; lean_object* v___x_209_; uint8_t v___x_210_; 
v_val_207_ = lean_ctor_get(v_limit_203_, 0);
lean_inc(v_val_207_);
lean_dec_ref_known(v_limit_203_, 1);
v___x_208_ = lean_unsigned_to_nat(0u);
v___x_209_ = lean_array_get_size(v_data_204_);
v___x_210_ = lean_nat_dec_lt(v___x_208_, v___x_209_);
if (v___x_210_ == 0)
{
lean_object* v___x_211_; 
lean_dec(v_val_207_);
lean_dec_ref(v_data_204_);
v___x_211_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__0));
return v___x_211_;
}
else
{
lean_object* v___x_212_; size_t v___x_213_; size_t v___x_214_; lean_object* v___x_215_; lean_object* v_snd_216_; lean_object* v_fst_217_; lean_object* v_fst_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_225_; 
v___x_212_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split___closed__2));
v___x_213_ = ((size_t)0ULL);
v___x_214_ = lean_usize_of_nat(v___x_209_);
v___x_215_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split_spec__0(v_val_207_, v_data_204_, v___x_213_, v___x_214_, v___x_212_);
lean_dec_ref(v_data_204_);
v_snd_216_ = lean_ctor_get(v___x_215_, 1);
lean_inc(v_snd_216_);
v_fst_217_ = lean_ctor_get(v___x_215_, 0);
lean_inc(v_fst_217_);
lean_dec_ref(v___x_215_);
v_fst_218_ = lean_ctor_get(v_snd_216_, 0);
v_isSharedCheck_225_ = !lean_is_exclusive(v_snd_216_);
if (v_isSharedCheck_225_ == 0)
{
lean_object* v_unused_226_; 
v_unused_226_ = lean_ctor_get(v_snd_216_, 1);
lean_dec(v_unused_226_);
v___x_220_ = v_snd_216_;
v_isShared_221_ = v_isSharedCheck_225_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_fst_218_);
lean_dec(v_snd_216_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_225_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_223_; 
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 1, v_fst_218_);
lean_ctor_set(v___x_220_, 0, v_fst_217_);
v___x_223_ = v___x_220_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v_fst_217_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_fst_218_);
v___x_223_ = v_reuseFailAlloc_224_;
goto v_reusejp_222_;
}
v_reusejp_222_:
{
return v___x_223_;
}
}
}
}
else
{
lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_205_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_206_, 0, v_data_204_);
lean_ctor_set(v___x_206_, 1, v___x_205_);
return v___x_206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0(lean_object* v_as_227_, size_t v_i_228_, size_t v_stop_229_, lean_object* v_b_230_){
_start:
{
uint8_t v___x_231_; 
v___x_231_ = lean_usize_dec_eq(v_i_228_, v_stop_229_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; size_t v___x_235_; size_t v___x_236_; 
v___x_232_ = lean_array_uget_borrowed(v_as_227_, v_i_228_);
v___x_233_ = lean_byte_array_size(v___x_232_);
v___x_234_ = lean_nat_add(v_b_230_, v___x_233_);
lean_dec(v_b_230_);
v___x_235_ = ((size_t)1ULL);
v___x_236_ = lean_usize_add(v_i_228_, v___x_235_);
v_i_228_ = v___x_236_;
v_b_230_ = v___x_234_;
goto _start;
}
else
{
return v_b_230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0___boxed(lean_object* v_as_238_, lean_object* v_i_239_, lean_object* v_stop_240_, lean_object* v_b_241_){
_start:
{
size_t v_i_boxed_242_; size_t v_stop_boxed_243_; lean_object* v_res_244_; 
v_i_boxed_242_ = lean_unbox_usize(v_i_239_);
lean_dec(v_i_239_);
v_stop_boxed_243_ = lean_unbox_usize(v_stop_240_);
lean_dec(v_stop_240_);
v_res_244_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0(v_as_238_, v_i_boxed_242_, v_stop_boxed_243_, v_b_241_);
lean_dec_ref(v_as_238_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize(lean_object* v_data_245_){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_246_ = lean_unsigned_to_nat(0u);
v___x_247_ = lean_array_get_size(v_data_245_);
v___x_248_ = lean_nat_dec_lt(v___x_246_, v___x_247_);
if (v___x_248_ == 0)
{
return v___x_246_;
}
else
{
size_t v___x_249_; size_t v___x_250_; lean_object* v___x_251_; 
v___x_249_ = ((size_t)0ULL);
v___x_250_ = lean_usize_of_nat(v___x_247_);
v___x_251_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize_spec__0(v_data_245_, v___x_249_, v___x_250_, v___x_246_);
return v___x_251_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize___boxed(lean_object* v_data_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize(v_data_252_);
lean_dec_ref(v_data_252_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0(lean_object* v_timer_254_, lean_object* v_writeTimeout_255_, lean_object* v_inst_256_, lean_object* v_outbox_257_, lean_object* v_state_258_, lean_object* v_maxWriteBytes_259_, lean_object* v_result_260_){
_start:
{
lean_object* v___y_263_; lean_object* v_fst_274_; lean_object* v_snd_275_; uint8_t v___y_284_; lean_object* v___y_285_; lean_object* v___y_286_; lean_object* v___y_287_; uint8_t v___y_288_; lean_object* v___y_289_; lean_object* v___y_290_; lean_object* v___x_357_; lean_object* v_watchdog_358_; uint8_t v___x_359_; 
v___x_357_ = lean_st_ref_get(v_timer_254_);
v_watchdog_358_ = lean_ctor_get(v___x_357_, 1);
lean_inc_ref(v_watchdog_358_);
lean_dec(v___x_357_);
v___x_359_ = l_Std_Async_Watchdog_disarm(v_watchdog_358_);
if (v___x_359_ == 0)
{
goto v___jp_293_;
}
else
{
lean_object* v___x_360_; 
v___x_360_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_renew___redArg(v_outbox_257_);
goto v___jp_293_;
}
v___jp_262_:
{
lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v___x_264_ = lean_array_get_size(v___y_263_);
v___x_265_ = lean_unsigned_to_nat(0u);
v___x_266_ = lean_nat_dec_eq(v___x_264_, v___x_265_);
if (v___x_266_ == 0)
{
lean_object* v___x_267_; lean_object* v_watchdog_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_267_ = lean_st_ref_get(v_timer_254_);
v_watchdog_268_ = lean_ctor_get(v___x_267_, 1);
lean_inc_ref(v_watchdog_268_);
lean_dec(v___x_267_);
v___x_269_ = lean_nat_to_int(v_writeTimeout_255_);
v___x_270_ = l_Std_Async_Watchdog_arm(v_watchdog_268_, v___x_269_);
lean_dec(v___x_269_);
lean_dec_ref(v_watchdog_268_);
v___x_271_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_256_, v_outbox_257_, v___y_263_);
return v___x_271_;
}
else
{
lean_object* v___x_272_; 
lean_dec_ref(v___y_263_);
lean_dec_ref(v_outbox_257_);
lean_dec_ref(v_inst_256_);
lean_dec(v_writeTimeout_255_);
v___x_272_ = lean_box(0);
return v___x_272_;
}
}
v___jp_273_:
{
lean_object* v___x_276_; lean_object* v_snd_277_; 
v___x_276_ = lean_st_ref_put(v_state_258_, v_snd_275_);
v_snd_277_ = lean_ctor_get(v_fst_274_, 1);
if (lean_obj_tag(v_snd_277_) == 1)
{
lean_object* v_fst_278_; lean_object* v_val_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
lean_inc_ref(v_snd_277_);
v_fst_278_ = lean_ctor_get(v_fst_274_, 0);
lean_inc(v_fst_278_);
lean_dec_ref(v_fst_274_);
v_val_279_ = lean_ctor_get(v_snd_277_, 0);
lean_inc(v_val_279_);
lean_dec_ref_known(v_snd_277_, 1);
v___x_280_ = lean_box(0);
v___x_281_ = lean_io_promise_resolve(v___x_280_, v_val_279_);
lean_dec(v_val_279_);
v___y_263_ = v_fst_278_;
goto v___jp_262_;
}
else
{
lean_object* v_fst_282_; 
v_fst_282_ = lean_ctor_get(v_fst_274_, 0);
lean_inc(v_fst_282_);
lean_dec_ref(v_fst_274_);
v___y_263_ = v_fst_282_;
goto v___jp_262_;
}
}
v___jp_283_:
{
lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_291_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize(v___y_285_);
lean_dec_ref(v___y_285_);
v___x_292_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_292_, 0, v___y_290_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
lean_ctor_set(v___x_292_, 2, v___y_289_);
lean_ctor_set(v___x_292_, 3, v___y_287_);
lean_ctor_set_uint8(v___x_292_, sizeof(void*)*4, v___y_288_);
lean_ctor_set_uint8(v___x_292_, sizeof(void*)*4 + 1, v___y_284_);
v_fst_274_ = v___y_286_;
v_snd_275_ = v___x_292_;
goto v___jp_273_;
}
v___jp_293_:
{
lean_object* v___x_294_; 
v___x_294_ = lean_st_ref_take(v_state_258_);
if (lean_ptr_tag(v_result_260_) == 0)
{
lean_object* v_a_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_320_; 
lean_dec(v_maxWriteBytes_259_);
v_a_295_ = lean_ctor_get(v_result_260_, 0);
v_isSharedCheck_320_ = !lean_is_exclusive(v_result_260_);
if (v_isSharedCheck_320_ == 0)
{
v___x_297_ = v_result_260_;
v_isShared_298_ = v_isSharedCheck_320_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_a_295_);
lean_dec(v_result_260_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_320_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v_idle_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_316_; 
v_idle_299_ = lean_ctor_get(v___x_294_, 3);
v_isSharedCheck_316_ = !lean_is_exclusive(v___x_294_);
if (v_isSharedCheck_316_ == 0)
{
lean_object* v_unused_317_; lean_object* v_unused_318_; lean_object* v_unused_319_; 
v_unused_317_ = lean_ctor_get(v___x_294_, 2);
lean_dec(v_unused_317_);
v_unused_318_ = lean_ctor_get(v___x_294_, 1);
lean_dec(v_unused_318_);
v_unused_319_ = lean_ctor_get(v___x_294_, 0);
lean_dec(v_unused_319_);
v___x_301_ = v___x_294_;
v_isShared_302_ = v_isSharedCheck_316_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_idle_299_);
lean_dec(v___x_294_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_316_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; uint8_t v___x_307_; uint8_t v___x_308_; lean_object* v___x_310_; 
v___x_303_ = lean_unsigned_to_nat(0u);
v___x_304_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
lean_ctor_set(v___x_305_, 1, v_idle_299_);
v___x_306_ = lean_box(0);
v___x_307_ = 0;
v___x_308_ = 1;
if (v_isShared_298_ == 0)
{
lean_ctor_set_tag(v___x_297_, 1);
v___x_310_ = v___x_297_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_a_295_);
v___x_310_ = v_reuseFailAlloc_315_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
lean_object* v___x_311_; lean_object* v___x_313_; 
v___x_311_ = lean_box(0);
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 3, v___x_311_);
lean_ctor_set(v___x_301_, 2, v___x_310_);
lean_ctor_set(v___x_301_, 1, v___x_303_);
lean_ctor_set(v___x_301_, 0, v___x_306_);
v___x_313_ = v___x_301_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_306_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v___x_303_);
lean_ctor_set(v_reuseFailAlloc_314_, 2, v___x_310_);
lean_ctor_set(v_reuseFailAlloc_314_, 3, v___x_311_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
lean_ctor_set_uint8(v___x_313_, sizeof(void*)*4, v___x_307_);
lean_ctor_set_uint8(v___x_313_, sizeof(void*)*4 + 1, v___x_308_);
v_fst_274_ = v___x_305_;
v_snd_275_ = v___x_313_;
goto v___jp_273_;
}
}
}
}
}
else
{
lean_object* v_queued_321_; lean_object* v_queuedBytes_322_; uint8_t v_writing_323_; uint8_t v_failed_324_; lean_object* v_error_325_; lean_object* v_idle_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_356_; 
lean_dec_ref_known(v_result_260_, 1);
v_queued_321_ = lean_ctor_get(v___x_294_, 0);
v_queuedBytes_322_ = lean_ctor_get(v___x_294_, 1);
v_writing_323_ = lean_ctor_get_uint8(v___x_294_, sizeof(void*)*4);
v_failed_324_ = lean_ctor_get_uint8(v___x_294_, sizeof(void*)*4 + 1);
v_error_325_ = lean_ctor_get(v___x_294_, 2);
v_idle_326_ = lean_ctor_get(v___x_294_, 3);
v_isSharedCheck_356_ = !lean_is_exclusive(v___x_294_);
if (v_isSharedCheck_356_ == 0)
{
v___x_328_ = v___x_294_;
v_isShared_329_ = v_isSharedCheck_356_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_idle_326_);
lean_inc(v_error_325_);
lean_inc(v_queuedBytes_322_);
lean_inc(v_queued_321_);
lean_dec(v___x_294_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_356_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
uint8_t v___x_330_; 
v___x_330_ = l_List_isEmpty___redArg(v_queued_321_);
if (v___x_330_ == 0)
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v_fst_333_; lean_object* v_snd_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_348_; 
lean_del_object(v___x_328_);
lean_dec(v_queuedBytes_322_);
v___x_331_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued(v_queued_321_);
v___x_332_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split(v_maxWriteBytes_259_, v___x_331_);
v_fst_333_ = lean_ctor_get(v___x_332_, 0);
v_snd_334_ = lean_ctor_get(v___x_332_, 1);
v_isSharedCheck_348_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_348_ == 0)
{
v___x_336_ = v___x_332_;
v_isShared_337_ = v_isSharedCheck_348_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_snd_334_);
lean_inc(v_fst_333_);
lean_dec(v___x_332_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_348_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; lean_object* v___x_340_; 
v___x_338_ = lean_box(0);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 1, v___x_338_);
v___x_340_ = v___x_336_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_fst_333_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v___x_338_);
v___x_340_ = v_reuseFailAlloc_347_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_341_ = lean_array_get_size(v_snd_334_);
v___x_342_ = lean_unsigned_to_nat(0u);
v___x_343_ = lean_nat_dec_eq(v___x_341_, v___x_342_);
if (v___x_343_ == 0)
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = lean_box(0);
lean_inc(v_snd_334_);
v___x_345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_345_, 0, v_snd_334_);
lean_ctor_set(v___x_345_, 1, v___x_344_);
v___y_284_ = v_failed_324_;
v___y_285_ = v_snd_334_;
v___y_286_ = v___x_340_;
v___y_287_ = v_idle_326_;
v___y_288_ = v_writing_323_;
v___y_289_ = v_error_325_;
v___y_290_ = v___x_345_;
goto v___jp_283_;
}
else
{
lean_object* v___x_346_; 
v___x_346_ = lean_box(0);
v___y_284_ = v_failed_324_;
v___y_285_ = v_snd_334_;
v___y_286_ = v___x_340_;
v___y_287_ = v_idle_326_;
v___y_288_ = v_writing_323_;
v___y_289_ = v_error_325_;
v___y_290_ = v___x_346_;
goto v___jp_283_;
}
}
}
}
else
{
lean_object* v___x_349_; lean_object* v___x_350_; uint8_t v___x_351_; lean_object* v___x_352_; lean_object* v___x_354_; 
lean_dec(v_maxWriteBytes_259_);
v___x_349_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_joinQueued___closed__0));
v___x_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
lean_ctor_set(v___x_350_, 1, v_idle_326_);
v___x_351_ = 0;
v___x_352_ = lean_box(0);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 3, v___x_352_);
v___x_354_ = v___x_328_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_queued_321_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v_queuedBytes_322_);
lean_ctor_set(v_reuseFailAlloc_355_, 2, v_error_325_);
lean_ctor_set(v_reuseFailAlloc_355_, 3, v___x_352_);
lean_ctor_set_uint8(v_reuseFailAlloc_355_, sizeof(void*)*4 + 1, v_failed_324_);
v___x_354_ = v_reuseFailAlloc_355_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
lean_ctor_set_uint8(v___x_354_, sizeof(void*)*4, v___x_351_);
v_fst_274_ = v___x_350_;
v_snd_275_ = v___x_354_;
goto v___jp_273_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0___boxed(lean_object* v_timer_361_, lean_object* v_writeTimeout_362_, lean_object* v_inst_363_, lean_object* v_outbox_364_, lean_object* v_state_365_, lean_object* v_maxWriteBytes_366_, lean_object* v_result_367_, lean_object* v___y_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0(v_timer_361_, v_writeTimeout_362_, v_inst_363_, v_outbox_364_, v_state_365_, v_maxWriteBytes_366_, v_result_367_);
lean_dec(v_state_365_);
lean_dec(v_timer_361_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(lean_object* v_inst_370_, lean_object* v_outbox_371_, lean_object* v_data_372_){
_start:
{
lean_object* v_sendAll_374_; lean_object* v_socket_375_; lean_object* v_writeTimeout_376_; lean_object* v_maxWriteBytes_377_; lean_object* v_state_378_; lean_object* v_timer_379_; lean_object* v___f_380_; lean_object* v_val_382_; lean_object* v___x_386_; 
v_sendAll_374_ = lean_ctor_get(v_inst_370_, 1);
lean_inc_ref(v_sendAll_374_);
v_socket_375_ = lean_ctor_get(v_outbox_371_, 0);
lean_inc(v_socket_375_);
v_writeTimeout_376_ = lean_ctor_get(v_outbox_371_, 1);
lean_inc(v_writeTimeout_376_);
v_maxWriteBytes_377_ = lean_ctor_get(v_outbox_371_, 2);
lean_inc(v_maxWriteBytes_377_);
v_state_378_ = lean_ctor_get(v_outbox_371_, 3);
lean_inc(v_state_378_);
v_timer_379_ = lean_ctor_get(v_outbox_371_, 4);
lean_inc(v_timer_379_);
v___f_380_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___lam__0___boxed), 8, 6);
lean_closure_set(v___f_380_, 0, v_timer_379_);
lean_closure_set(v___f_380_, 1, v_writeTimeout_376_);
lean_closure_set(v___f_380_, 2, v_inst_370_);
lean_closure_set(v___f_380_, 3, v_outbox_371_);
lean_closure_set(v___f_380_, 4, v_state_378_);
lean_closure_set(v___f_380_, 5, v_maxWriteBytes_377_);
v___x_386_ = lean_apply_3(v_sendAll_374_, v_socket_375_, v_data_372_, lean_box(0));
if (lean_ptr_tag(v___x_386_) == 0)
{
lean_object* v_a_387_; lean_object* v___x_388_; 
v_a_387_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_a_387_);
lean_dec_ref_known(v___x_386_, 1);
v___x_388_ = lean_task_pure(v_a_387_);
v_val_382_ = v___x_388_;
goto v___jp_381_;
}
else
{
lean_object* v_a_389_; 
v_a_389_ = lean_ctor_get(v___x_386_, 0);
lean_inc_ref(v_a_389_);
lean_dec_ref_known(v___x_386_, 1);
v_val_382_ = v_a_389_;
goto v___jp_381_;
}
v___jp_381_:
{
lean_object* v___x_383_; uint8_t v___x_384_; lean_object* v___x_385_; 
v___x_383_ = lean_unsigned_to_nat(0u);
v___x_384_ = 1;
v___x_385_ = l_BaseIO_chainTask___redArg(v_val_382_, v___f_380_, v___x_383_, v___x_384_);
return v___x_385_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg___boxed(lean_object* v_inst_390_, lean_object* v_outbox_391_, lean_object* v_data_392_, lean_object* v_a_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_390_, v_outbox_391_, v_data_392_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write(lean_object* v_00_u03b1_395_, lean_object* v_inst_396_, lean_object* v_outbox_397_, lean_object* v_data_398_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_396_, v_outbox_397_, v_data_398_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___boxed(lean_object* v_00_u03b1_401_, lean_object* v_inst_402_, lean_object* v_outbox_403_, lean_object* v_data_404_, lean_object* v_a_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write(v_00_u03b1_401_, v_inst_402_, v_outbox_403_, v_data_404_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___redArg(lean_object* v_inst_409_, lean_object* v_outbox_410_, lean_object* v_buffer_411_){
_start:
{
lean_object* v_data_413_; lean_object* v_size_414_; lean_object* v___x_416_; uint8_t v_isShared_417_; uint8_t v_isSharedCheck_507_; 
v_data_413_ = lean_ctor_get(v_buffer_411_, 0);
v_size_414_ = lean_ctor_get(v_buffer_411_, 1);
v_isSharedCheck_507_ = !lean_is_exclusive(v_buffer_411_);
if (v_isSharedCheck_507_ == 0)
{
v___x_416_ = v_buffer_411_;
v_isShared_417_ = v_isSharedCheck_507_;
goto v_resetjp_415_;
}
else
{
lean_inc(v_size_414_);
lean_inc(v_data_413_);
lean_dec(v_buffer_411_);
v___x_416_ = lean_box(0);
v_isShared_417_ = v_isSharedCheck_507_;
goto v_resetjp_415_;
}
v_resetjp_415_:
{
lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_418_ = lean_unsigned_to_nat(0u);
v___x_419_ = lean_nat_dec_eq(v_size_414_, v___x_418_);
if (v___x_419_ == 0)
{
lean_object* v_writeTimeout_420_; lean_object* v_maxWriteBytes_421_; lean_object* v_state_422_; lean_object* v_timer_423_; lean_object* v___x_424_; lean_object* v_fst_425_; lean_object* v_snd_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_501_; 
v_writeTimeout_420_ = lean_ctor_get(v_outbox_410_, 1);
v_maxWriteBytes_421_ = lean_ctor_get(v_outbox_410_, 2);
v_state_422_ = lean_ctor_get(v_outbox_410_, 3);
lean_inc(v_state_422_);
v_timer_423_ = lean_ctor_get(v_outbox_410_, 4);
lean_inc_ref(v_data_413_);
lean_inc(v_maxWriteBytes_421_);
v___x_424_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_split(v_maxWriteBytes_421_, v_data_413_);
v_fst_425_ = lean_ctor_get(v___x_424_, 0);
v_snd_426_ = lean_ctor_get(v___x_424_, 1);
v_isSharedCheck_501_ = !lean_is_exclusive(v___x_424_);
if (v_isSharedCheck_501_ == 0)
{
v___x_428_ = v___x_424_;
v_isShared_429_ = v_isSharedCheck_501_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_snd_426_);
lean_inc(v_fst_425_);
lean_dec(v___x_424_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_501_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; lean_object* v_fst_432_; lean_object* v_snd_433_; uint8_t v_failed_447_; 
v___x_430_ = lean_st_ref_take(v_state_422_);
v_failed_447_ = lean_ctor_get_uint8(v___x_430_, sizeof(void*)*4 + 1);
if (v_failed_447_ == 0)
{
uint8_t v_writing_448_; 
v_writing_448_ = lean_ctor_get_uint8(v___x_430_, sizeof(void*)*4);
if (v_writing_448_ == 0)
{
lean_object* v_error_449_; lean_object* v_idle_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_473_; 
lean_dec(v_size_414_);
lean_dec_ref(v_data_413_);
v_error_449_ = lean_ctor_get(v___x_430_, 2);
v_idle_450_ = lean_ctor_get(v___x_430_, 3);
v_isSharedCheck_473_ = !lean_is_exclusive(v___x_430_);
if (v_isSharedCheck_473_ == 0)
{
lean_object* v_unused_474_; lean_object* v_unused_475_; 
v_unused_474_ = lean_ctor_get(v___x_430_, 1);
lean_dec(v_unused_474_);
v_unused_475_ = lean_ctor_get(v___x_430_, 0);
lean_dec(v_unused_475_);
v___x_452_ = v___x_430_;
v_isShared_453_ = v_isSharedCheck_473_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_idle_450_);
lean_inc(v_error_449_);
lean_dec(v___x_430_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_473_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
uint8_t v___x_454_; lean_object* v_queuedBytes_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_459_; 
v___x_454_ = 1;
v_queuedBytes_455_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_byteSize(v_snd_426_);
lean_inc(v_queuedBytes_455_);
v___x_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_456_, 0, v_queuedBytes_455_);
v___x_457_ = lean_box(v___x_454_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 1, v___x_456_);
lean_ctor_set(v___x_428_, 0, v___x_457_);
v___x_459_ = v___x_428_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v___x_457_);
lean_ctor_set(v_reuseFailAlloc_472_, 1, v___x_456_);
v___x_459_ = v_reuseFailAlloc_472_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
lean_object* v___y_461_; lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_465_ = lean_array_get_size(v_snd_426_);
v___x_466_ = lean_nat_dec_eq(v___x_465_, v___x_418_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; lean_object* v___x_469_; 
v___x_467_ = lean_box(0);
if (v_isShared_417_ == 0)
{
lean_ctor_set_tag(v___x_416_, 1);
lean_ctor_set(v___x_416_, 1, v___x_467_);
lean_ctor_set(v___x_416_, 0, v_snd_426_);
v___x_469_ = v___x_416_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_snd_426_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v___x_467_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
v___y_461_ = v___x_469_;
goto v___jp_460_;
}
}
else
{
lean_object* v___x_471_; 
lean_dec(v_snd_426_);
lean_del_object(v___x_416_);
v___x_471_ = lean_box(0);
v___y_461_ = v___x_471_;
goto v___jp_460_;
}
v___jp_460_:
{
lean_object* v___x_463_; 
if (v_isShared_453_ == 0)
{
lean_ctor_set(v___x_452_, 1, v_queuedBytes_455_);
lean_ctor_set(v___x_452_, 0, v___y_461_);
v___x_463_ = v___x_452_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___y_461_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_queuedBytes_455_);
lean_ctor_set(v_reuseFailAlloc_464_, 2, v_error_449_);
lean_ctor_set(v_reuseFailAlloc_464_, 3, v_idle_450_);
lean_ctor_set_uint8(v_reuseFailAlloc_464_, sizeof(void*)*4 + 1, v_failed_447_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
lean_ctor_set_uint8(v___x_463_, sizeof(void*)*4, v___x_454_);
v_fst_432_ = v___x_459_;
v_snd_433_ = v___x_463_;
goto v___jp_431_;
}
}
}
}
}
else
{
lean_object* v_queued_476_; lean_object* v_queuedBytes_477_; lean_object* v_error_478_; lean_object* v_idle_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_495_; 
lean_dec(v_snd_426_);
v_queued_476_ = lean_ctor_get(v___x_430_, 0);
v_queuedBytes_477_ = lean_ctor_get(v___x_430_, 1);
v_error_478_ = lean_ctor_get(v___x_430_, 2);
v_idle_479_ = lean_ctor_get(v___x_430_, 3);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_430_);
if (v_isSharedCheck_495_ == 0)
{
v___x_481_ = v___x_430_;
v_isShared_482_ = v_isSharedCheck_495_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_idle_479_);
lean_inc(v_error_478_);
lean_inc(v_queuedBytes_477_);
lean_inc(v_queued_476_);
lean_dec(v___x_430_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_495_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v_queuedBytes_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_487_; 
v_queuedBytes_483_ = lean_nat_add(v_queuedBytes_477_, v_size_414_);
lean_dec(v_size_414_);
lean_dec(v_queuedBytes_477_);
lean_inc(v_queuedBytes_483_);
v___x_484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_484_, 0, v_queuedBytes_483_);
v___x_485_ = lean_box(v_failed_447_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 1, v___x_484_);
lean_ctor_set(v___x_428_, 0, v___x_485_);
v___x_487_ = v___x_428_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v___x_484_);
v___x_487_ = v_reuseFailAlloc_494_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
lean_object* v___x_489_; 
if (v_isShared_417_ == 0)
{
lean_ctor_set_tag(v___x_416_, 1);
lean_ctor_set(v___x_416_, 1, v_queued_476_);
v___x_489_ = v___x_416_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_data_413_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_queued_476_);
v___x_489_ = v_reuseFailAlloc_493_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
lean_object* v___x_491_; 
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 1, v_queuedBytes_483_);
lean_ctor_set(v___x_481_, 0, v___x_489_);
v___x_491_ = v___x_481_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v___x_489_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_queuedBytes_483_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v_error_478_);
lean_ctor_set(v_reuseFailAlloc_492_, 3, v_idle_479_);
lean_ctor_set_uint8(v_reuseFailAlloc_492_, sizeof(void*)*4, v_writing_448_);
lean_ctor_set_uint8(v_reuseFailAlloc_492_, sizeof(void*)*4 + 1, v_failed_447_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
v_fst_432_ = v___x_487_;
v_snd_433_ = v___x_491_;
goto v___jp_431_;
}
}
}
}
}
}
else
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_499_; 
lean_dec(v_snd_426_);
lean_del_object(v___x_416_);
lean_dec(v_size_414_);
lean_dec_ref(v_data_413_);
v___x_496_ = lean_box(0);
v___x_497_ = lean_box(v___x_419_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 1, v___x_496_);
lean_ctor_set(v___x_428_, 0, v___x_497_);
v___x_499_ = v___x_428_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v___x_496_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
v_fst_432_ = v___x_499_;
v_snd_433_ = v___x_430_;
goto v___jp_431_;
}
}
v___jp_431_:
{
lean_object* v___x_434_; lean_object* v_fst_435_; uint8_t v___x_436_; 
v___x_434_ = lean_st_ref_put(v_state_422_, v_snd_433_);
v_fst_435_ = lean_ctor_get(v_fst_432_, 0);
v___x_436_ = lean_unbox(v_fst_435_);
if (v___x_436_ == 0)
{
lean_object* v_snd_437_; 
lean_dec(v_fst_425_);
lean_dec(v_state_422_);
lean_dec_ref(v_outbox_410_);
lean_dec_ref(v_inst_409_);
v_snd_437_ = lean_ctor_get(v_fst_432_, 1);
lean_inc(v_snd_437_);
lean_dec_ref(v_fst_432_);
return v_snd_437_;
}
else
{
lean_object* v_snd_438_; lean_object* v___x_439_; lean_object* v_watchdog_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; uint8_t v_failed_445_; 
v_snd_438_ = lean_ctor_get(v_fst_432_, 1);
lean_inc(v_snd_438_);
lean_dec_ref(v_fst_432_);
v___x_439_ = lean_st_ref_get(v_timer_423_);
v_watchdog_440_ = lean_ctor_get(v___x_439_, 1);
lean_inc_ref(v_watchdog_440_);
lean_dec(v___x_439_);
lean_inc(v_writeTimeout_420_);
v___x_441_ = lean_nat_to_int(v_writeTimeout_420_);
v___x_442_ = l_Std_Async_Watchdog_arm(v_watchdog_440_, v___x_441_);
lean_dec(v___x_441_);
lean_dec_ref(v_watchdog_440_);
v___x_443_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_write___redArg(v_inst_409_, v_outbox_410_, v_fst_425_);
v___x_444_ = lean_st_ref_get(v_state_422_);
lean_dec(v_state_422_);
v_failed_445_ = lean_ctor_get_uint8(v___x_444_, sizeof(void*)*4 + 1);
lean_dec(v___x_444_);
if (v_failed_445_ == 0)
{
return v_snd_438_;
}
else
{
lean_object* v___x_446_; 
lean_dec(v_snd_438_);
v___x_446_ = lean_box(0);
return v___x_446_;
}
}
}
}
}
else
{
lean_object* v_state_502_; lean_object* v___x_503_; uint8_t v_failed_504_; 
lean_del_object(v___x_416_);
lean_dec(v_size_414_);
lean_dec_ref(v_data_413_);
lean_dec_ref(v_inst_409_);
v_state_502_ = lean_ctor_get(v_outbox_410_, 3);
lean_inc(v_state_502_);
lean_dec_ref(v_outbox_410_);
v___x_503_ = lean_st_ref_get(v_state_502_);
lean_dec(v_state_502_);
v_failed_504_ = lean_ctor_get_uint8(v___x_503_, sizeof(void*)*4 + 1);
lean_dec(v___x_503_);
if (v_failed_504_ == 0)
{
lean_object* v___x_505_; 
v___x_505_ = ((lean_object*)(l_Std_Http_Internal_Outbox_send___redArg___closed__0));
return v___x_505_;
}
else
{
lean_object* v___x_506_; 
v___x_506_ = lean_box(0);
return v___x_506_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___redArg___boxed(lean_object* v_inst_508_, lean_object* v_outbox_509_, lean_object* v_buffer_510_, lean_object* v_a_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = l_Std_Http_Internal_Outbox_send___redArg(v_inst_508_, v_outbox_509_, v_buffer_510_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send(lean_object* v_00_u03b1_513_, lean_object* v_inst_514_, lean_object* v_outbox_515_, lean_object* v_buffer_516_){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = l_Std_Http_Internal_Outbox_send___redArg(v_inst_514_, v_outbox_515_, v_buffer_516_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_send___boxed(lean_object* v_00_u03b1_519_, lean_object* v_inst_520_, lean_object* v_outbox_521_, lean_object* v_buffer_522_, lean_object* v_a_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_Std_Http_Internal_Outbox_send(v_00_u03b1_519_, v_inst_520_, v_outbox_521_, v_buffer_522_);
return v_res_524_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_writing___redArg(lean_object* v_outbox_525_){
_start:
{
lean_object* v_state_527_; lean_object* v___x_528_; uint8_t v_writing_529_; 
v_state_527_ = lean_ctor_get(v_outbox_525_, 3);
v___x_528_ = lean_st_ref_get(v_state_527_);
v_writing_529_ = lean_ctor_get_uint8(v___x_528_, sizeof(void*)*4);
lean_dec(v___x_528_);
return v_writing_529_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_writing___redArg___boxed(lean_object* v_outbox_530_, lean_object* v_a_531_){
_start:
{
uint8_t v_res_532_; lean_object* v_r_533_; 
v_res_532_ = l_Std_Http_Internal_Outbox_writing___redArg(v_outbox_530_);
lean_dec_ref(v_outbox_530_);
v_r_533_ = lean_box(v_res_532_);
return v_r_533_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_writing(lean_object* v_00_u03b1_534_, lean_object* v_outbox_535_){
_start:
{
uint8_t v___x_537_; 
v___x_537_ = l_Std_Http_Internal_Outbox_writing___redArg(v_outbox_535_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_writing___boxed(lean_object* v_00_u03b1_538_, lean_object* v_outbox_539_, lean_object* v_a_540_){
_start:
{
uint8_t v_res_541_; lean_object* v_r_542_; 
v_res_541_ = l_Std_Http_Internal_Outbox_writing(v_00_u03b1_538_, v_outbox_539_);
lean_dec_ref(v_outbox_539_);
v_r_542_ = lean_box(v_res_541_);
return v_r_542_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___redArg(lean_object* v_outbox_543_){
_start:
{
lean_object* v_state_545_; lean_object* v___x_546_; uint8_t v_writing_549_; 
v_state_545_ = lean_ctor_get(v_outbox_543_, 3);
v___x_546_ = lean_st_ref_get(v_state_545_);
v_writing_549_ = lean_ctor_get_uint8(v___x_546_, sizeof(void*)*4);
if (v_writing_549_ == 0)
{
lean_dec(v___x_546_);
goto v___jp_547_;
}
else
{
uint8_t v_failed_550_; 
v_failed_550_ = lean_ctor_get_uint8(v___x_546_, sizeof(void*)*4 + 1);
lean_dec(v___x_546_);
if (v_failed_550_ == 0)
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v_fst_554_; lean_object* v_snd_555_; uint8_t v_writing_559_; 
v___x_551_ = lean_io_promise_new();
v___x_552_ = lean_st_ref_take(v_state_545_);
v_writing_559_ = lean_ctor_get_uint8(v___x_552_, sizeof(void*)*4);
if (v_writing_559_ == 0)
{
lean_dec(v___x_551_);
goto v___jp_557_;
}
else
{
uint8_t v_failed_560_; 
v_failed_560_ = lean_ctor_get_uint8(v___x_552_, sizeof(void*)*4 + 1);
if (v_failed_560_ == 0)
{
lean_object* v_idle_561_; 
v_idle_561_ = lean_ctor_get(v___x_552_, 3);
lean_inc(v_idle_561_);
if (!lean_is_scalar(v_idle_561_))
{
lean_object* v_val_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_584_; 
lean_dec(v___x_551_);
v_val_576_ = lean_ctor_get(v_idle_561_, 0);
v_isSharedCheck_584_ = !lean_is_exclusive(v_idle_561_);
if (v_isSharedCheck_584_ == 0)
{
v___x_578_ = v_idle_561_;
v_isShared_579_ = v_isSharedCheck_584_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_val_576_);
lean_dec(v_idle_561_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_584_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_580_; lean_object* v___x_582_; 
v___x_580_ = lean_io_promise_result_opt(v_val_576_);
lean_dec(v_val_576_);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 0, v___x_580_);
v___x_582_ = v___x_578_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_580_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
v_fst_554_ = v___x_582_;
v_snd_555_ = v___x_552_;
goto v___jp_553_;
}
}
}
else
{
lean_object* v_queued_562_; lean_object* v_queuedBytes_563_; lean_object* v_error_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_574_; 
v_queued_562_ = lean_ctor_get(v___x_552_, 0);
v_queuedBytes_563_ = lean_ctor_get(v___x_552_, 1);
v_error_564_ = lean_ctor_get(v___x_552_, 2);
v_isSharedCheck_574_ = !lean_is_exclusive(v___x_552_);
if (v_isSharedCheck_574_ == 0)
{
lean_object* v_unused_575_; 
v_unused_575_ = lean_ctor_get(v___x_552_, 3);
lean_dec(v_unused_575_);
v___x_566_ = v___x_552_;
v_isShared_567_ = v_isSharedCheck_574_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_error_564_);
lean_inc(v_queuedBytes_563_);
lean_inc(v_queued_562_);
lean_dec(v___x_552_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_574_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_572_; 
v___x_568_ = lean_io_promise_result_opt(v___x_551_);
v___x_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
v___x_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_570_, 0, v___x_551_);
if (v_isShared_567_ == 0)
{
lean_ctor_set(v___x_566_, 3, v___x_570_);
v___x_572_ = v___x_566_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_queued_562_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_queuedBytes_563_);
lean_ctor_set(v_reuseFailAlloc_573_, 2, v_error_564_);
lean_ctor_set(v_reuseFailAlloc_573_, 3, v___x_570_);
lean_ctor_set_uint8(v_reuseFailAlloc_573_, sizeof(void*)*4, v_writing_559_);
lean_ctor_set_uint8(v_reuseFailAlloc_573_, sizeof(void*)*4 + 1, v_failed_560_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
v_fst_554_ = v___x_569_;
v_snd_555_ = v___x_572_;
goto v___jp_553_;
}
}
}
}
else
{
lean_dec(v___x_551_);
goto v___jp_557_;
}
}
v___jp_553_:
{
lean_object* v___x_556_; 
v___x_556_ = lean_st_ref_put(v_state_545_, v_snd_555_);
return v_fst_554_;
}
v___jp_557_:
{
lean_object* v___x_558_; 
v___x_558_ = lean_box(0);
v_fst_554_ = v___x_558_;
v_snd_555_ = v___x_552_;
goto v___jp_553_;
}
}
else
{
goto v___jp_547_;
}
}
v___jp_547_:
{
lean_object* v___x_548_; 
v___x_548_ = lean_box(0);
return v___x_548_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___redArg___boxed(lean_object* v_outbox_585_, lean_object* v_a_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_585_);
lean_dec_ref(v_outbox_585_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f(lean_object* v_00_u03b1_588_, lean_object* v_outbox_589_){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_589_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_idle_x3f___boxed(lean_object* v_00_u03b1_592_, lean_object* v_outbox_593_, lean_object* v_a_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l_Std_Http_Internal_Outbox_idle_x3f(v_00_u03b1_592_, v_outbox_593_);
lean_dec_ref(v_outbox_593_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(lean_object* v_outbox_598_){
_start:
{
lean_object* v_writeTimeout_600_; lean_object* v_state_601_; lean_object* v___x_602_; uint8_t v_failed_603_; 
v_writeTimeout_600_ = lean_ctor_get(v_outbox_598_, 1);
v_state_601_ = lean_ctor_get(v_outbox_598_, 3);
v___x_602_ = lean_st_ref_take(v_state_601_);
v_failed_603_ = lean_ctor_get_uint8(v___x_602_, sizeof(void*)*4 + 1);
if (v_failed_603_ == 0)
{
uint8_t v_writing_604_; lean_object* v_idle_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_623_; 
v_writing_604_ = lean_ctor_get_uint8(v___x_602_, sizeof(void*)*4);
v_idle_605_ = lean_ctor_get(v___x_602_, 3);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_623_ == 0)
{
lean_object* v_unused_624_; lean_object* v_unused_625_; lean_object* v_unused_626_; 
v_unused_624_ = lean_ctor_get(v___x_602_, 2);
lean_dec(v_unused_624_);
v_unused_625_ = lean_ctor_get(v___x_602_, 1);
lean_dec(v_unused_625_);
v_unused_626_ = lean_ctor_get(v___x_602_, 0);
lean_dec(v_unused_626_);
v___x_607_ = v___x_602_;
v_isShared_608_ = v_isSharedCheck_623_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_idle_605_);
lean_dec(v___x_602_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_623_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
uint8_t v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_620_; 
v___x_609_ = 1;
v___x_610_ = lean_box(0);
v___x_611_ = lean_unsigned_to_nat(0u);
v___x_612_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__0));
v___x_613_ = l_Nat_reprFast(v_writeTimeout_600_);
v___x_614_ = lean_string_append(v___x_612_, v___x_613_);
lean_dec_ref(v___x_613_);
v___x_615_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___closed__1));
v___x_616_ = lean_string_append(v___x_614_, v___x_615_);
v___x_617_ = lean_mk_io_user_error(v___x_616_);
v___x_618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 2, v___x_618_);
lean_ctor_set(v___x_607_, 1, v___x_611_);
lean_ctor_set(v___x_607_, 0, v___x_610_);
v___x_620_ = v___x_607_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v___x_618_);
lean_ctor_set(v_reuseFailAlloc_622_, 3, v_idle_605_);
lean_ctor_set_uint8(v_reuseFailAlloc_622_, sizeof(void*)*4, v_writing_604_);
v___x_620_ = v_reuseFailAlloc_622_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
lean_object* v___x_621_; 
lean_ctor_set_uint8(v___x_620_, sizeof(void*)*4 + 1, v___x_609_);
v___x_621_ = lean_st_ref_put(v_state_601_, v___x_620_);
return v___x_621_;
}
}
}
else
{
lean_object* v___x_627_; 
v___x_627_ = lean_st_ref_put(v_state_601_, v___x_602_);
return v___x_627_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg___boxed(lean_object* v_outbox_628_, lean_object* v_a_629_){
_start:
{
lean_object* v_res_630_; 
v_res_630_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(v_outbox_628_);
lean_dec_ref(v_outbox_628_);
return v_res_630_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire(lean_object* v_00_u03b1_631_, lean_object* v_outbox_632_){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(v_outbox_632_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___boxed(lean_object* v_00_u03b1_635_, lean_object* v_outbox_636_, lean_object* v_a_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire(v_00_u03b1_635_, v_outbox_636_);
lean_dec_ref(v_outbox_636_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(lean_object* v_w_641_, lean_object* v_lose_642_){
_start:
{
lean_object* v_finished_644_; lean_object* v_promise_645_; lean_object* v___x_646_; uint8_t v___y_648_; uint8_t v___x_655_; 
v_finished_644_ = lean_ctor_get(v_w_641_, 0);
v_promise_645_ = lean_ctor_get(v_w_641_, 1);
v___x_646_ = lean_st_ref_take(v_finished_644_);
v___x_655_ = lean_unbox(v___x_646_);
lean_dec(v___x_646_);
if (v___x_655_ == 0)
{
uint8_t v___x_656_; 
v___x_656_ = 1;
v___y_648_ = v___x_656_;
goto v___jp_647_;
}
else
{
uint8_t v___x_657_; 
v___x_657_ = 0;
v___y_648_ = v___x_657_;
goto v___jp_647_;
}
v___jp_647_:
{
uint8_t v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_649_ = 1;
v___x_650_ = lean_box(v___x_649_);
v___x_651_ = lean_st_ref_put(v_finished_644_, v___x_650_);
if (v___y_648_ == 0)
{
lean_object* v___x_652_; 
v___x_652_ = lean_apply_1(v_lose_642_, lean_box(0));
return v___x_652_;
}
else
{
lean_object* v___x_653_; lean_object* v___x_654_; 
lean_dec_ref(v_lose_642_);
v___x_653_ = ((lean_object*)(l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___closed__0));
v___x_654_ = lean_io_promise_resolve(v___x_653_, v_promise_645_);
return v___x_654_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0___boxed(lean_object* v_w_658_, lean_object* v_lose_659_, lean_object* v___y_660_){
_start:
{
lean_object* v_res_661_; 
v_res_661_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(v_w_658_, v_lose_659_);
lean_dec_ref(v_w_658_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0(lean_object* v_x_672_){
_start:
{
if (lean_ptr_tag(v_x_672_) == 0)
{
lean_object* v_a_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_682_; 
v_a_674_ = lean_ctor_get(v_x_672_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v_x_672_);
if (v_isSharedCheck_682_ == 0)
{
v___x_676_ = v_x_672_;
v_isShared_677_ = v_isSharedCheck_682_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_a_674_);
lean_dec(v_x_672_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_682_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v___x_679_; 
if (v_isShared_677_ == 0)
{
v___x_679_ = v___x_676_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_a_674_);
v___x_679_ = v_reuseFailAlloc_681_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
lean_object* v___x_680_; 
v___x_680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_680_, 0, v___x_679_);
return v___x_680_;
}
}
}
else
{
lean_object* v_a_683_; uint8_t v___x_684_; 
v_a_683_ = lean_ctor_get(v_x_672_, 0);
lean_inc(v_a_683_);
lean_dec_ref_known(v_x_672_, 1);
v___x_684_ = lean_unbox(v_a_683_);
lean_dec(v_a_683_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; 
v___x_685_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__1));
return v___x_685_;
}
else
{
lean_object* v___x_686_; 
v___x_686_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___closed__4));
return v___x_686_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0___boxed(lean_object* v_x_687_, lean_object* v___y_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__0(v_x_687_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1(lean_object* v___f_690_, lean_object* v_task_691_){
_start:
{
lean_object* v___x_693_; uint8_t v___x_694_; uint8_t v_a_696_; uint8_t v___x_701_; 
v___x_693_ = lean_unsigned_to_nat(0u);
v___x_694_ = 0;
v___x_701_ = lean_io_get_task_state(v_task_691_);
if (v___x_701_ == 2)
{
uint8_t v___x_702_; 
v___x_702_ = 1;
v_a_696_ = v___x_702_;
goto v___jp_695_;
}
else
{
v_a_696_ = v___x_694_;
goto v___jp_695_;
}
v___jp_695_:
{
lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_697_ = lean_box(v_a_696_);
v___x_698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
v___x_699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_699_, 0, v___x_698_);
v___x_700_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_693_, v___x_694_, v___x_699_, v___f_690_);
return v___x_700_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1___boxed(lean_object* v___f_703_, lean_object* v_task_704_, lean_object* v___y_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1(v___f_703_, v_task_704_);
lean_dec_ref(v_task_704_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2(lean_object* v___x_707_){
_start:
{
return v___x_707_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2___boxed(lean_object* v___x_709_, lean_object* v___y_710_){
_start:
{
lean_object* v_res_711_; 
v_res_711_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__2(v___x_709_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3(lean_object* v_waiter_714_, lean_object* v_x_715_){
_start:
{
lean_object* v___f_717_; lean_object* v___x_718_; 
v___f_717_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___closed__0));
v___x_718_ = l_Std_Async_Waiter_race___at___00__private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector_spec__0(v_waiter_714_, v___f_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___boxed(lean_object* v_waiter_719_, lean_object* v_x_720_, lean_object* v___y_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3(v_waiter_719_, v_x_720_);
lean_dec(v_x_720_);
lean_dec_ref(v_waiter_719_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4(lean_object* v_task_723_, lean_object* v_waiter_724_){
_start:
{
lean_object* v___f_726_; lean_object* v___x_727_; uint8_t v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; 
v___f_726_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__3___boxed), 3, 1);
lean_closure_set(v___f_726_, 0, v_waiter_724_);
v___x_727_ = lean_unsigned_to_nat(0u);
v___x_728_ = 1;
v___x_729_ = l_BaseIO_chainTask___redArg(v_task_723_, v___f_726_, v___x_727_, v___x_728_);
v___x_730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_730_, 0, v___x_729_);
v___x_731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_731_, 0, v___x_730_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4___boxed(lean_object* v_task_732_, lean_object* v_waiter_733_, lean_object* v___y_734_){
_start:
{
lean_object* v_res_735_; 
v_res_735_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4(v_task_732_, v_waiter_733_);
return v_res_735_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5(lean_object* v___x_736_){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_738_, 0, v___x_736_);
v___x_739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_739_, 0, v___x_738_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5___boxed(lean_object* v___x_740_, lean_object* v___y_741_){
_start:
{
lean_object* v_res_742_; 
v_res_742_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__5(v___x_740_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector(lean_object* v_task_746_){
_start:
{
lean_object* v___f_747_; lean_object* v___f_748_; lean_object* v___f_749_; lean_object* v___f_750_; lean_object* v___x_751_; 
v___f_747_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__0));
lean_inc_ref(v_task_746_);
v___f_748_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__1___boxed), 3, 2);
lean_closure_set(v___f_748_, 0, v___f_747_);
lean_closure_set(v___f_748_, 1, v_task_746_);
v___f_749_ = lean_alloc_closure((void*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___lam__4___boxed), 3, 1);
lean_closure_set(v___f_749_, 0, v_task_746_);
v___f_750_ = ((lean_object*)(l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector___closed__1));
v___x_751_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_751_, 0, v___f_748_);
lean_ctor_set(v___x_751_, 1, v___f_749_);
lean_ctor_set(v___x_751_, 2, v___f_750_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___redArg(lean_object* v_outbox_752_){
_start:
{
lean_object* v_timer_754_; lean_object* v___x_755_; lean_object* v_ctx_756_; lean_object* v_token_757_; lean_object* v___x_758_; 
v_timer_754_ = lean_ctor_get(v_outbox_752_, 4);
v___x_755_ = lean_st_ref_get(v_timer_754_);
v_ctx_756_ = lean_ctor_get(v___x_755_, 0);
lean_inc_ref(v_ctx_756_);
lean_dec(v___x_755_);
v_token_757_ = lean_ctor_get(v_ctx_756_, 1);
lean_inc_ref(v_token_757_);
lean_dec_ref(v_ctx_756_);
v___x_758_ = l_Std_CancellationToken_selector(v_token_757_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___redArg___boxed(lean_object* v_outbox_759_, lean_object* v_a_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_Std_Http_Internal_Outbox_lateSelector___redArg(v_outbox_759_);
lean_dec_ref(v_outbox_759_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector(lean_object* v_00_u03b1_762_, lean_object* v_outbox_763_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_Std_Http_Internal_Outbox_lateSelector___redArg(v_outbox_763_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_lateSelector___boxed(lean_object* v_00_u03b1_766_, lean_object* v_outbox_767_, lean_object* v_a_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l_Std_Http_Internal_Outbox_lateSelector(v_00_u03b1_766_, v_outbox_767_);
lean_dec_ref(v_outbox_767_);
return v_res_769_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(lean_object* v_x_770_, lean_object* v_x_771_){
_start:
{
if (!lean_is_scalar(v_x_770_))
{
if (!lean_is_scalar(v_x_771_))
{
lean_object* v_val_775_; lean_object* v_val_776_; uint8_t v___x_777_; 
v_val_775_ = lean_ctor_get(v_x_770_, 0);
v_val_776_ = lean_ctor_get(v_x_771_, 0);
v___x_777_ = l_Std_instBEqCancellationReason_beq(v_val_775_, v_val_776_);
return v___x_777_;
}
else
{
uint8_t v___x_774_; 
v___x_774_ = 0;
return v___x_774_;
}
}
else
{
if (!lean_is_scalar(v_x_771_))
{
uint8_t v___x_773_; 
v___x_773_ = 0;
return v___x_773_;
}
else
{
uint8_t v___x_772_; 
v___x_772_ = 1;
return v___x_772_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0___boxed(lean_object* v_x_778_, lean_object* v_x_779_){
_start:
{
uint8_t v_res_780_; lean_object* v_r_781_; 
v_res_780_ = l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(v_x_778_, v_x_779_);
lean_dec(v_x_779_);
lean_dec(v_x_778_);
v_r_781_ = lean_box(v_res_780_);
return v_r_781_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0(lean_object* v_x_784_){
_start:
{
if (lean_ptr_tag(v_x_784_) == 0)
{
lean_object* v___x_786_; 
v___x_786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_786_, 0, v_x_784_);
return v___x_786_;
}
else
{
lean_object* v___x_787_; 
lean_dec_ref_known(v_x_784_, 1);
v___x_787_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_787_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___boxed(lean_object* v_x_788_, lean_object* v___y_789_){
_start:
{
lean_object* v_res_790_; 
v_res_790_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0(v_x_788_);
return v_res_790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1(lean_object* v_a_791_){
_start:
{
uint8_t v_tag_792_; 
v_tag_792_ = 1;
struct lean_results_1 _res = {v_a_791_, v_tag_792_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1___boxed(lean_object* v_a_793_){
_start:
{
lean_object* v_res_794_; 
{
struct lean_results_1 _res = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__1(v_a_793_);
v_res_794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_794_, 0, _res.v0);
}
return v_res_794_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3(lean_object* v___x_795_, lean_object* v___y_796_){
_start:
{
if (lean_ptr_tag(v___y_796_) == 0)
{
lean_object* v_a_797_; uint8_t v_tag_798_; 
v_a_797_ = lean_ctor_get(v___y_796_, 0);
v_tag_798_ = 0;
lean_inc(v_a_797_);
struct lean_results_1 _res = {v_a_797_, v_tag_798_};
return _res;
}
else
{
uint8_t v_tag_799_; 
v_tag_799_ = 1;
struct lean_results_1 _res = {v___x_795_, v_tag_799_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3___boxed(lean_object* v___x_800_, lean_object* v___y_801_){
_start:
{
lean_object* v_res_802_; 
{
struct lean_results_1 _res = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__3(v___x_800_, v___y_801_);
v_res_802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_802_, 0, _res.v0);
}
lean_dec_ref(v___y_801_);
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6(lean_object* v_x_803_, lean_object* v_x_804_){
_start:
{
lean_object* v___x_806_; 
v___x_806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_806_, 0, v_x_803_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6___boxed(lean_object* v_x_807_, lean_object* v_x_808_, lean_object* v___y_809_){
_start:
{
lean_object* v_res_810_; 
v_res_810_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6(v_x_807_, v_x_808_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7(lean_object* v_ctx_811_, lean_object* v_val_812_, lean_object* v___f_813_, lean_object* v___f_814_, lean_object* v_outbox_815_, uint8_t v_stopped_816_, lean_object* v___f_817_, lean_object* v_x_818_){
_start:
{
if (lean_ptr_tag(v_x_818_) == 0)
{
lean_object* v_a_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_828_; 
lean_dec_ref(v___f_817_);
lean_dec_ref(v___f_814_);
lean_dec_ref(v___f_813_);
lean_dec_ref(v_val_812_);
lean_dec_ref(v_ctx_811_);
v_a_820_ = lean_ctor_get(v_x_818_, 0);
v_isSharedCheck_828_ = !lean_is_exclusive(v_x_818_);
if (v_isSharedCheck_828_ == 0)
{
v___x_822_ = v_x_818_;
v_isShared_823_ = v_isSharedCheck_828_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_a_820_);
lean_dec(v_x_818_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_828_;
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
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v_a_820_);
v___x_825_ = v_reuseFailAlloc_827_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
lean_object* v___x_826_; 
v___x_826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_826_, 0, v___x_825_);
return v___x_826_;
}
}
}
else
{
lean_object* v_a_829_; uint8_t v___x_830_; 
v_a_829_ = lean_ctor_get(v_x_818_, 0);
v___x_830_ = lean_unbox(v_a_829_);
if (v___x_830_ == 0)
{
lean_object* v_token_831_; lean_object* v___f_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v___x_843_; lean_object* v___x_844_; 
lean_inc(v_a_829_);
lean_dec_ref(v___f_817_);
v_token_831_ = lean_ctor_get(v_ctx_811_, 1);
lean_inc_ref(v_token_831_);
lean_dec_ref(v_ctx_811_);
v___f_832_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_832_, 0, v_x_818_);
v___x_833_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_taskSelector(v_val_812_);
v___x_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_834_, 0, v___x_833_);
lean_ctor_set(v___x_834_, 1, v___f_813_);
v___x_835_ = l_Std_CancellationToken_selector(v_token_831_);
v___x_836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
lean_ctor_set(v___x_836_, 1, v___f_832_);
v___x_837_ = lean_unsigned_to_nat(2u);
v___x_838_ = lean_mk_empty_array_with_capacity(v___x_837_);
v___x_839_ = lean_array_push(v___x_838_, v___x_834_);
v___x_840_ = lean_array_push(v___x_839_, v___x_836_);
v___x_841_ = lean_unsigned_to_nat(0u);
v___x_842_ = l_Std_Async_Selectable_one___redArg(v___x_840_);
v___x_843_ = lean_unbox(v_a_829_);
lean_dec(v_a_829_);
v___x_844_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_841_, v___x_843_, v___x_842_, v___f_814_);
return v___x_844_;
}
else
{
lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_855_; 
lean_dec_ref(v___f_814_);
lean_dec_ref(v___f_813_);
lean_dec_ref(v_val_812_);
lean_dec_ref(v_ctx_811_);
v_isSharedCheck_855_ = !lean_is_exclusive(v_x_818_);
if (v_isSharedCheck_855_ == 0)
{
lean_object* v_unused_856_; 
v_unused_856_ = lean_ctor_get(v_x_818_, 0);
lean_dec(v_unused_856_);
v___x_846_ = v_x_818_;
v_isShared_847_ = v_isSharedCheck_855_;
goto v_resetjp_845_;
}
else
{
lean_dec(v_x_818_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_855_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_851_; 
v___x_848_ = lean_unsigned_to_nat(0u);
v___x_849_ = l___private_Std_Http_Transport_Outbox_0__Std_Http_Internal_Outbox_expire___redArg(v_outbox_815_);
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 0, v___x_849_);
v___x_851_ = v___x_846_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_849_);
v___x_851_ = v_reuseFailAlloc_854_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_852_, 0, v___x_851_);
v___x_853_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_848_, v_stopped_816_, v___x_852_, v___f_817_);
return v___x_853_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7___boxed(lean_object* v_ctx_857_, lean_object* v_val_858_, lean_object* v___f_859_, lean_object* v___f_860_, lean_object* v_outbox_861_, lean_object* v_stopped_862_, lean_object* v___f_863_, lean_object* v_x_864_, lean_object* v___y_865_){
_start:
{
uint8_t v_stopped_boxed_866_; lean_object* v_res_867_; 
v_stopped_boxed_866_ = lean_unbox(v_stopped_862_);
v_res_867_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7(v_ctx_857_, v_val_858_, v___f_859_, v___f_860_, v_outbox_861_, v_stopped_boxed_866_, v___f_863_, v_x_864_);
lean_dec_ref(v_outbox_861_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5(uint8_t v___x_868_, lean_object* v_x_869_){
_start:
{
lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_871_ = lean_box(v___x_868_);
v___x_872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_872_, 0, v___x_871_);
v___x_873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_873_, 0, v___x_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5___boxed(lean_object* v___x_874_, lean_object* v_x_875_, lean_object* v___y_876_){
_start:
{
uint8_t v___x_2096__boxed_877_; lean_object* v_res_878_; 
v___x_2096__boxed_877_ = lean_unbox(v___x_874_);
v_res_878_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__5(v___x_2096__boxed_877_, v_x_875_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2(lean_object* v_outbox_885_, lean_object* v___f_886_, lean_object* v_val_887_, uint8_t v_a_888_, lean_object* v___f_889_, lean_object* v_x_890_){
_start:
{
if (lean_ptr_tag(v_x_890_) == 0)
{
lean_object* v_a_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_900_; 
lean_dec_ref(v___f_889_);
lean_dec_ref(v_val_887_);
lean_dec_ref(v___f_886_);
lean_dec_ref(v_outbox_885_);
v_a_892_ = lean_ctor_get(v_x_890_, 0);
v_isSharedCheck_900_ = !lean_is_exclusive(v_x_890_);
if (v_isSharedCheck_900_ == 0)
{
v___x_894_ = v_x_890_;
v_isShared_895_ = v_isSharedCheck_900_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_a_892_);
lean_dec(v_x_890_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_900_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v___x_897_; 
if (v_isShared_895_ == 0)
{
v___x_897_ = v___x_894_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v_a_892_);
v___x_897_ = v_reuseFailAlloc_899_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
lean_object* v___x_898_; 
v___x_898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_898_, 0, v___x_897_);
return v___x_898_;
}
}
}
else
{
lean_object* v_a_901_; lean_object* v___x_902_; uint8_t v___x_903_; 
v_a_901_ = lean_ctor_get(v_x_890_, 0);
lean_inc(v_a_901_);
lean_dec_ref_known(v_x_890_, 1);
v___x_902_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__0));
v___x_903_ = l_instBEqOption_beq___at___00Std_Http_Internal_Outbox_awaitIdle_spec__0(v_a_901_, v___x_902_);
lean_dec(v_a_901_);
if (v___x_903_ == 0)
{
lean_object* v___x_904_; 
lean_dec_ref(v___f_889_);
lean_dec_ref(v_val_887_);
lean_dec_ref(v___f_886_);
v___x_904_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_885_);
return v___x_904_;
}
else
{
lean_object* v___f_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
lean_dec_ref(v_outbox_885_);
v___f_905_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___closed__1));
v___x_906_ = lean_unsigned_to_nat(0u);
v___x_907_ = lean_task_map(v___f_886_, v_val_887_, v___x_906_, v___x_903_);
v___x_908_ = lean_task_map(v___f_905_, v___x_907_, v___x_906_, v_a_888_);
v___x_909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
v___x_910_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_906_, v_a_888_, v___x_909_, v___f_889_);
return v___x_910_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___boxed(lean_object* v_outbox_911_, lean_object* v___f_912_, lean_object* v_val_913_, lean_object* v_a_914_, lean_object* v___f_915_, lean_object* v_x_916_, lean_object* v___y_917_){
_start:
{
uint8_t v_a_2149__boxed_918_; lean_object* v_res_919_; 
v_a_2149__boxed_918_ = lean_unbox(v_a_914_);
v_res_919_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2(v_outbox_911_, v___f_912_, v_val_913_, v_a_2149__boxed_918_, v___f_915_, v_x_916_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4(lean_object* v_ctx_920_, lean_object* v_outbox_921_, lean_object* v___f_922_, lean_object* v_val_923_, lean_object* v___f_924_, lean_object* v_x_925_){
_start:
{
if (lean_ptr_tag(v_x_925_) == 0)
{
lean_object* v_a_927_; lean_object* v___x_929_; uint8_t v_isShared_930_; uint8_t v_isSharedCheck_935_; 
lean_dec_ref(v___f_924_);
lean_dec_ref(v_val_923_);
lean_dec_ref(v___f_922_);
lean_dec_ref(v_outbox_921_);
lean_dec_ref(v_ctx_920_);
v_a_927_ = lean_ctor_get(v_x_925_, 0);
v_isSharedCheck_935_ = !lean_is_exclusive(v_x_925_);
if (v_isSharedCheck_935_ == 0)
{
v___x_929_ = v_x_925_;
v_isShared_930_ = v_isSharedCheck_935_;
goto v_resetjp_928_;
}
else
{
lean_inc(v_a_927_);
lean_dec(v_x_925_);
v___x_929_ = lean_box(0);
v_isShared_930_ = v_isSharedCheck_935_;
goto v_resetjp_928_;
}
v_resetjp_928_:
{
lean_object* v___x_932_; 
if (v_isShared_930_ == 0)
{
v___x_932_ = v___x_929_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_a_927_);
v___x_932_ = v_reuseFailAlloc_934_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
lean_object* v___x_933_; 
v___x_933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
return v___x_933_;
}
}
}
else
{
lean_object* v_a_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_952_; 
v_a_936_ = lean_ctor_get(v_x_925_, 0);
v_isSharedCheck_952_ = !lean_is_exclusive(v_x_925_);
if (v_isSharedCheck_952_ == 0)
{
v___x_938_ = v_x_925_;
v_isShared_939_ = v_isSharedCheck_952_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_a_936_);
lean_dec(v_x_925_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_952_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
uint8_t v___x_940_; 
v___x_940_ = lean_unbox(v_a_936_);
if (v___x_940_ == 0)
{
lean_object* v_token_941_; lean_object* v___f_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_946_; 
v_token_941_ = lean_ctor_get(v_ctx_920_, 1);
lean_inc_ref(v_token_941_);
lean_dec_ref(v_ctx_920_);
lean_inc(v_a_936_);
v___f_942_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_942_, 0, v_outbox_921_);
lean_closure_set(v___f_942_, 1, v___f_922_);
lean_closure_set(v___f_942_, 2, v_val_923_);
lean_closure_set(v___f_942_, 3, v_a_936_);
lean_closure_set(v___f_942_, 4, v___f_924_);
v___x_943_ = lean_unsigned_to_nat(0u);
v___x_944_ = l_Std_CancellationToken_getCancellationReason(v_token_941_);
if (v_isShared_939_ == 0)
{
lean_ctor_set(v___x_938_, 0, v___x_944_);
v___x_946_ = v___x_938_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v___x_944_);
v___x_946_ = v_reuseFailAlloc_950_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
lean_object* v___x_947_; uint8_t v___x_948_; lean_object* v___x_949_; 
v___x_947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_947_, 0, v___x_946_);
v___x_948_ = lean_unbox(v_a_936_);
lean_dec(v_a_936_);
v___x_949_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_943_, v___x_948_, v___x_947_, v___f_942_);
return v___x_949_;
}
}
else
{
lean_object* v___x_951_; 
lean_del_object(v___x_938_);
lean_dec(v_a_936_);
lean_dec_ref(v___f_924_);
lean_dec_ref(v_val_923_);
lean_dec_ref(v___f_922_);
lean_dec_ref(v_outbox_921_);
lean_dec_ref(v_ctx_920_);
v___x_951_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_951_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4___boxed(lean_object* v_ctx_953_, lean_object* v_outbox_954_, lean_object* v___f_955_, lean_object* v_val_956_, lean_object* v___f_957_, lean_object* v_x_958_, lean_object* v___y_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4(v_ctx_953_, v_outbox_954_, v___f_955_, v_val_956_, v___f_957_, v_x_958_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8(lean_object* v_outbox_964_, lean_object* v___f_965_, lean_object* v_val_966_, lean_object* v___f_967_, lean_object* v___f_968_, lean_object* v_x_969_){
_start:
{
if (lean_ptr_tag(v_x_969_) == 0)
{
lean_object* v_a_971_; lean_object* v___x_973_; uint8_t v_isShared_974_; uint8_t v_isSharedCheck_979_; 
lean_dec_ref(v___f_968_);
lean_dec_ref(v___f_967_);
lean_dec_ref(v_val_966_);
lean_dec_ref(v___f_965_);
lean_dec_ref(v_outbox_964_);
v_a_971_ = lean_ctor_get(v_x_969_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v_x_969_);
if (v_isSharedCheck_979_ == 0)
{
v___x_973_ = v_x_969_;
v_isShared_974_ = v_isSharedCheck_979_;
goto v_resetjp_972_;
}
else
{
lean_inc(v_a_971_);
lean_dec(v_x_969_);
v___x_973_ = lean_box(0);
v_isShared_974_ = v_isSharedCheck_979_;
goto v_resetjp_972_;
}
v_resetjp_972_:
{
lean_object* v___x_976_; 
if (v_isShared_974_ == 0)
{
v___x_976_ = v___x_973_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_971_);
v___x_976_ = v_reuseFailAlloc_978_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
lean_object* v___x_977_; 
v___x_977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_977_, 0, v___x_976_);
return v___x_977_;
}
}
}
else
{
lean_object* v_a_980_; lean_object* v___x_982_; uint8_t v_isShared_983_; uint8_t v_isSharedCheck_1000_; 
v_a_980_ = lean_ctor_get(v_x_969_, 0);
v_isSharedCheck_1000_ = !lean_is_exclusive(v_x_969_);
if (v_isSharedCheck_1000_ == 0)
{
v___x_982_ = v_x_969_;
v_isShared_983_ = v_isSharedCheck_1000_;
goto v_resetjp_981_;
}
else
{
lean_inc(v_a_980_);
lean_dec(v_x_969_);
v___x_982_ = lean_box(0);
v_isShared_983_ = v_isSharedCheck_1000_;
goto v_resetjp_981_;
}
v_resetjp_981_:
{
uint8_t v_stopped_984_; 
v_stopped_984_ = lean_ctor_get_uint8(v_a_980_, sizeof(void*)*2);
if (v_stopped_984_ == 0)
{
lean_object* v_ctx_985_; lean_object* v_watchdog_986_; lean_object* v___f_987_; lean_object* v___f_988_; lean_object* v___x_989_; lean_object* v___f_990_; lean_object* v___x_991_; uint8_t v___x_992_; lean_object* v___x_993_; lean_object* v___x_995_; 
v_ctx_985_ = lean_ctor_get(v_a_980_, 0);
lean_inc_ref_n(v_ctx_985_, 2);
v_watchdog_986_ = lean_ctor_get(v_a_980_, 1);
lean_inc_ref(v_watchdog_986_);
lean_dec(v_a_980_);
lean_inc_ref(v_val_966_);
lean_inc_ref(v_outbox_964_);
v___f_987_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_987_, 0, v_ctx_985_);
lean_closure_set(v___f_987_, 1, v_outbox_964_);
lean_closure_set(v___f_987_, 2, v___f_965_);
lean_closure_set(v___f_987_, 3, v_val_966_);
lean_closure_set(v___f_987_, 4, v___f_967_);
v___f_988_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___closed__0));
v___x_989_ = lean_box(v_stopped_984_);
v___f_990_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__7___boxed), 9, 7);
lean_closure_set(v___f_990_, 0, v_ctx_985_);
lean_closure_set(v___f_990_, 1, v_val_966_);
lean_closure_set(v___f_990_, 2, v___f_988_);
lean_closure_set(v___f_990_, 3, v___f_987_);
lean_closure_set(v___f_990_, 4, v_outbox_964_);
lean_closure_set(v___f_990_, 5, v___x_989_);
lean_closure_set(v___f_990_, 6, v___f_968_);
v___x_991_ = lean_unsigned_to_nat(0u);
v___x_992_ = l_Std_Async_Watchdog_hasFired(v_watchdog_986_);
v___x_993_ = lean_box(v___x_992_);
if (v_isShared_983_ == 0)
{
lean_ctor_set(v___x_982_, 0, v___x_993_);
v___x_995_ = v___x_982_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v___x_993_);
v___x_995_ = v_reuseFailAlloc_998_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
v___x_997_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_991_, v_stopped_984_, v___x_996_, v___f_990_);
return v___x_997_;
}
}
else
{
lean_object* v___x_999_; 
lean_del_object(v___x_982_);
lean_dec(v_a_980_);
lean_dec_ref(v___f_968_);
lean_dec_ref(v___f_967_);
lean_dec_ref(v_val_966_);
lean_dec_ref(v___f_965_);
lean_dec_ref(v_outbox_964_);
v___x_999_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_999_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___boxed(lean_object* v_outbox_1001_, lean_object* v___f_1002_, lean_object* v_val_1003_, lean_object* v___f_1004_, lean_object* v___f_1005_, lean_object* v_x_1006_, lean_object* v___y_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8(v_outbox_1001_, v___f_1002_, v_val_1003_, v___f_1004_, v___f_1005_, v_x_1006_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9(lean_object* v_outbox_1009_, lean_object* v___f_1010_, lean_object* v___f_1011_, lean_object* v___f_1012_, lean_object* v_x_1013_){
_start:
{
if (lean_ptr_tag(v_x_1013_) == 0)
{
lean_object* v_a_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1023_; 
lean_dec_ref(v___f_1012_);
lean_dec_ref(v___f_1011_);
lean_dec_ref(v___f_1010_);
lean_dec_ref(v_outbox_1009_);
v_a_1015_ = lean_ctor_get(v_x_1013_, 0);
v_isSharedCheck_1023_ = !lean_is_exclusive(v_x_1013_);
if (v_isSharedCheck_1023_ == 0)
{
v___x_1017_ = v_x_1013_;
v_isShared_1018_ = v_isSharedCheck_1023_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_a_1015_);
lean_dec(v_x_1013_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1023_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v___x_1020_; 
if (v_isShared_1018_ == 0)
{
v___x_1020_ = v___x_1017_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v_a_1015_);
v___x_1020_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
lean_object* v___x_1021_; 
v___x_1021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1020_);
return v___x_1021_;
}
}
}
else
{
lean_object* v_a_1024_; lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1046_; 
v_a_1024_ = lean_ctor_get(v_x_1013_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v_x_1013_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1026_ = v_x_1013_;
v_isShared_1027_ = v_isSharedCheck_1046_;
goto v_resetjp_1025_;
}
else
{
lean_inc(v_a_1024_);
lean_dec(v_x_1013_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1046_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
if (lean_obj_tag(v_a_1024_) == 1)
{
lean_object* v_val_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1044_; 
v_val_1028_ = lean_ctor_get(v_a_1024_, 0);
v_isSharedCheck_1044_ = !lean_is_exclusive(v_a_1024_);
if (v_isSharedCheck_1044_ == 0)
{
v___x_1030_ = v_a_1024_;
v_isShared_1031_ = v_isSharedCheck_1044_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_val_1028_);
lean_dec(v_a_1024_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1044_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v_timer_1032_; lean_object* v___f_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1038_; 
v_timer_1032_ = lean_ctor_get(v_outbox_1009_, 4);
lean_inc(v_timer_1032_);
v___f_1033_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__8___boxed), 7, 5);
lean_closure_set(v___f_1033_, 0, v_outbox_1009_);
lean_closure_set(v___f_1033_, 1, v___f_1010_);
lean_closure_set(v___f_1033_, 2, v_val_1028_);
lean_closure_set(v___f_1033_, 3, v___f_1011_);
lean_closure_set(v___f_1033_, 4, v___f_1012_);
v___x_1034_ = lean_unsigned_to_nat(0u);
v___x_1035_ = 0;
v___x_1036_ = lean_st_ref_get(v_timer_1032_);
lean_dec(v_timer_1032_);
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 0, v___x_1036_);
v___x_1038_ = v___x_1026_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v___x_1036_);
v___x_1038_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
lean_object* v___x_1040_; 
if (v_isShared_1031_ == 0)
{
lean_ctor_set_tag(v___x_1030_, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1038_);
v___x_1040_ = v___x_1030_;
goto v_reusejp_1039_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v___x_1038_);
v___x_1040_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1039_;
}
v_reusejp_1039_:
{
lean_object* v___x_1041_; 
v___x_1041_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1034_, v___x_1035_, v___x_1040_, v___f_1033_);
return v___x_1041_;
}
}
}
}
else
{
lean_object* v___x_1045_; 
lean_del_object(v___x_1026_);
lean_dec(v_a_1024_);
lean_dec_ref(v___f_1012_);
lean_dec_ref(v___f_1011_);
lean_dec_ref(v___f_1010_);
lean_dec_ref(v_outbox_1009_);
v___x_1045_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__0___closed__0));
return v___x_1045_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9___boxed(lean_object* v_outbox_1047_, lean_object* v___f_1048_, lean_object* v___f_1049_, lean_object* v___f_1050_, lean_object* v_x_1051_, lean_object* v___y_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9(v_outbox_1047_, v___f_1048_, v___f_1049_, v___f_1050_, v_x_1051_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg(lean_object* v_outbox_1054_){
_start:
{
lean_object* v___f_1056_; lean_object* v___f_1057_; lean_object* v___f_1058_; lean_object* v___x_1059_; uint8_t v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___f_1056_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__0));
v___f_1057_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___closed__1));
lean_inc_ref(v_outbox_1054_);
v___f_1058_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitIdle___redArg___lam__9___boxed), 6, 4);
lean_closure_set(v___f_1058_, 0, v_outbox_1054_);
lean_closure_set(v___f_1058_, 1, v___f_1057_);
lean_closure_set(v___f_1058_, 2, v___f_1056_);
lean_closure_set(v___f_1058_, 3, v___f_1056_);
v___x_1059_ = lean_unsigned_to_nat(0u);
v___x_1060_ = 0;
v___x_1061_ = l_Std_Http_Internal_Outbox_idle_x3f___redArg(v_outbox_1054_);
lean_dec_ref(v_outbox_1054_);
v___x_1062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1061_);
v___x_1063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
v___x_1064_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1059_, v___x_1060_, v___x_1063_, v___f_1058_);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___redArg___boxed(lean_object* v_outbox_1065_, lean_object* v_a_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_1065_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle(lean_object* v_00_u03b1_1068_, lean_object* v_outbox_1069_){
_start:
{
lean_object* v___x_1071_; 
v___x_1071_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_1069_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitIdle___boxed(lean_object* v_00_u03b1_1072_, lean_object* v_outbox_1073_, lean_object* v_a_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l_Std_Http_Internal_Outbox_awaitIdle(v_00_u03b1_1072_, v_outbox_1073_);
return v_res_1075_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_failed___redArg(lean_object* v_outbox_1076_){
_start:
{
lean_object* v_state_1078_; lean_object* v___x_1079_; uint8_t v_failed_1080_; 
v_state_1078_ = lean_ctor_get(v_outbox_1076_, 3);
v___x_1079_ = lean_st_ref_get(v_state_1078_);
v_failed_1080_ = lean_ctor_get_uint8(v___x_1079_, sizeof(void*)*4 + 1);
lean_dec(v___x_1079_);
return v_failed_1080_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_failed___redArg___boxed(lean_object* v_outbox_1081_, lean_object* v_a_1082_){
_start:
{
uint8_t v_res_1083_; lean_object* v_r_1084_; 
v_res_1083_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_1081_);
lean_dec_ref(v_outbox_1081_);
v_r_1084_ = lean_box(v_res_1083_);
return v_r_1084_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Outbox_failed(lean_object* v_00_u03b1_1085_, lean_object* v_outbox_1086_){
_start:
{
uint8_t v___x_1088_; 
v___x_1088_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_1086_);
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_failed___boxed(lean_object* v_00_u03b1_1089_, lean_object* v_outbox_1090_, lean_object* v_a_1091_){
_start:
{
uint8_t v_res_1092_; lean_object* v_r_1093_; 
v_res_1092_ = l_Std_Http_Internal_Outbox_failed(v_00_u03b1_1089_, v_outbox_1090_);
lean_dec_ref(v_outbox_1090_);
v_r_1093_ = lean_box(v_res_1092_);
return v_r_1093_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0(lean_object* v_x_1094_){
_start:
{
uint8_t v___y_1097_; 
if (lean_ptr_tag(v_x_1094_) == 0)
{
lean_object* v___x_1101_; 
v___x_1101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1101_, 0, v_x_1094_);
return v___x_1101_;
}
else
{
lean_object* v_a_1102_; uint8_t v___x_1103_; 
v_a_1102_ = lean_ctor_get(v_x_1094_, 0);
lean_inc(v_a_1102_);
lean_dec_ref_known(v_x_1094_, 1);
v___x_1103_ = lean_unbox(v_a_1102_);
lean_dec(v_a_1102_);
if (v___x_1103_ == 0)
{
uint8_t v___x_1104_; 
v___x_1104_ = 1;
v___y_1097_ = v___x_1104_;
goto v___jp_1096_;
}
else
{
uint8_t v___x_1105_; 
v___x_1105_ = 0;
v___y_1097_ = v___x_1105_;
goto v___jp_1096_;
}
}
v___jp_1096_:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1098_ = lean_box(v___y_1097_);
v___x_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
v___x_1100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
return v___x_1100_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0___boxed(lean_object* v_x_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__0(v_x_1106_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1(lean_object* v_outbox_1109_, lean_object* v___f_1110_, lean_object* v_x_1111_){
_start:
{
if (lean_ptr_tag(v_x_1111_) == 0)
{
lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1121_; 
lean_dec_ref(v___f_1110_);
v_a_1113_ = lean_ctor_get(v_x_1111_, 0);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_x_1111_);
if (v_isSharedCheck_1121_ == 0)
{
v___x_1115_ = v_x_1111_;
v_isShared_1116_ = v_isSharedCheck_1121_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v_x_1111_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1121_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v_a_1113_);
v___x_1118_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
lean_object* v___x_1119_; 
v___x_1119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1118_);
return v___x_1119_;
}
}
}
else
{
lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1134_; 
v_isSharedCheck_1134_ = !lean_is_exclusive(v_x_1111_);
if (v_isSharedCheck_1134_ == 0)
{
lean_object* v_unused_1135_; 
v_unused_1135_ = lean_ctor_get(v_x_1111_, 0);
lean_dec(v_unused_1135_);
v___x_1123_ = v_x_1111_;
v_isShared_1124_ = v_isSharedCheck_1134_;
goto v_resetjp_1122_;
}
else
{
lean_dec(v_x_1111_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1134_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v___x_1125_; uint8_t v___x_1126_; uint8_t v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1130_; 
v___x_1125_ = lean_unsigned_to_nat(0u);
v___x_1126_ = 0;
v___x_1127_ = l_Std_Http_Internal_Outbox_failed___redArg(v_outbox_1109_);
v___x_1128_ = lean_box(v___x_1127_);
if (v_isShared_1124_ == 0)
{
lean_ctor_set(v___x_1123_, 0, v___x_1128_);
v___x_1130_ = v___x_1123_;
goto v_reusejp_1129_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v___x_1128_);
v___x_1130_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1129_;
}
v_reusejp_1129_:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; 
v___x_1131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
v___x_1132_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1125_, v___x_1126_, v___x_1131_, v___f_1110_);
return v___x_1132_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1___boxed(lean_object* v_outbox_1136_, lean_object* v___f_1137_, lean_object* v_x_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1(v_outbox_1136_, v___f_1137_, v_x_1138_);
lean_dec_ref(v_outbox_1136_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg(lean_object* v_outbox_1142_){
_start:
{
lean_object* v___f_1144_; lean_object* v___f_1145_; lean_object* v___x_1146_; uint8_t v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___f_1144_ = ((lean_object*)(l_Std_Http_Internal_Outbox_awaitWritten___redArg___closed__0));
lean_inc_ref(v_outbox_1142_);
v___f_1145_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_awaitWritten___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1145_, 0, v_outbox_1142_);
lean_closure_set(v___f_1145_, 1, v___f_1144_);
v___x_1146_ = lean_unsigned_to_nat(0u);
v___x_1147_ = 0;
v___x_1148_ = l_Std_Http_Internal_Outbox_awaitIdle___redArg(v_outbox_1142_);
v___x_1149_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1146_, v___x_1147_, v___x_1148_, v___f_1145_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___redArg___boxed(lean_object* v_outbox_1150_, lean_object* v_a_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg(v_outbox_1150_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten(lean_object* v_00_u03b1_1153_, lean_object* v_outbox_1154_){
_start:
{
lean_object* v___x_1156_; 
v___x_1156_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg(v_outbox_1154_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_awaitWritten___boxed(lean_object* v_00_u03b1_1157_, lean_object* v_outbox_1158_, lean_object* v_a_1159_){
_start:
{
lean_object* v_res_1160_; 
v_res_1160_ = l_Std_Http_Internal_Outbox_awaitWritten(v_00_u03b1_1157_, v_outbox_1158_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___redArg(lean_object* v_outbox_1161_){
_start:
{
lean_object* v_state_1163_; lean_object* v___x_1164_; lean_object* v_queued_1165_; lean_object* v_queuedBytes_1166_; uint8_t v_writing_1167_; uint8_t v_failed_1168_; lean_object* v_error_1169_; lean_object* v_idle_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1179_; 
v_state_1163_ = lean_ctor_get(v_outbox_1161_, 3);
v___x_1164_ = lean_st_ref_take(v_state_1163_);
v_queued_1165_ = lean_ctor_get(v___x_1164_, 0);
v_queuedBytes_1166_ = lean_ctor_get(v___x_1164_, 1);
v_writing_1167_ = lean_ctor_get_uint8(v___x_1164_, sizeof(void*)*4);
v_failed_1168_ = lean_ctor_get_uint8(v___x_1164_, sizeof(void*)*4 + 1);
v_error_1169_ = lean_ctor_get(v___x_1164_, 2);
v_idle_1170_ = lean_ctor_get(v___x_1164_, 3);
v_isSharedCheck_1179_ = !lean_is_exclusive(v___x_1164_);
if (v_isSharedCheck_1179_ == 0)
{
v___x_1172_ = v___x_1164_;
v_isShared_1173_ = v_isSharedCheck_1179_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_idle_1170_);
lean_inc(v_error_1169_);
lean_inc(v_queuedBytes_1166_);
lean_inc(v_queued_1165_);
lean_dec(v___x_1164_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1179_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v___x_1174_; lean_object* v___x_1176_; 
v___x_1174_ = lean_box(0);
if (v_isShared_1173_ == 0)
{
lean_ctor_set(v___x_1172_, 2, v___x_1174_);
v___x_1176_ = v___x_1172_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v_queued_1165_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v_queuedBytes_1166_);
lean_ctor_set(v_reuseFailAlloc_1178_, 2, v___x_1174_);
lean_ctor_set(v_reuseFailAlloc_1178_, 3, v_idle_1170_);
lean_ctor_set_uint8(v_reuseFailAlloc_1178_, sizeof(void*)*4, v_writing_1167_);
lean_ctor_set_uint8(v_reuseFailAlloc_1178_, sizeof(void*)*4 + 1, v_failed_1168_);
v___x_1176_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
lean_object* v___x_1177_; 
v___x_1177_ = lean_st_ref_put(v_state_1163_, v___x_1176_);
return v_error_1169_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___redArg___boxed(lean_object* v_outbox_1180_, lean_object* v_a_1181_){
_start:
{
lean_object* v_res_1182_; 
v_res_1182_ = l_Std_Http_Internal_Outbox_takeError_x3f___redArg(v_outbox_1180_);
lean_dec_ref(v_outbox_1180_);
return v_res_1182_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f(lean_object* v_00_u03b1_1183_, lean_object* v_outbox_1184_){
_start:
{
lean_object* v___x_1186_; 
v___x_1186_ = l_Std_Http_Internal_Outbox_takeError_x3f___redArg(v_outbox_1184_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_takeError_x3f___boxed(lean_object* v_00_u03b1_1187_, lean_object* v_outbox_1188_, lean_object* v_a_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l_Std_Http_Internal_Outbox_takeError_x3f(v_00_u03b1_1187_, v_outbox_1188_);
lean_dec_ref(v_outbox_1188_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0(lean_object* v_limit_1196_, lean_object* v_outbox_1197_, lean_object* v_x_1198_){
_start:
{
if (lean_ptr_tag(v_x_1198_) == 0)
{
lean_object* v_a_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1208_; 
lean_dec_ref(v_outbox_1197_);
v_a_1200_ = lean_ctor_get(v_x_1198_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v_x_1198_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1202_ = v_x_1198_;
v_isShared_1203_ = v_isSharedCheck_1208_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_a_1200_);
lean_dec(v_x_1198_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1208_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1205_; 
if (v_isShared_1203_ == 0)
{
v___x_1205_ = v___x_1202_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_a_1200_);
v___x_1205_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
lean_object* v___x_1206_; 
v___x_1206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1206_, 0, v___x_1205_);
return v___x_1206_;
}
}
}
else
{
lean_object* v_a_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1228_; 
v_a_1209_ = lean_ctor_get(v_x_1198_, 0);
v_isSharedCheck_1228_ = !lean_is_exclusive(v_x_1198_);
if (v_isSharedCheck_1228_ == 0)
{
v___x_1211_ = v_x_1198_;
v_isShared_1212_ = v_isSharedCheck_1228_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_a_1209_);
lean_dec(v_x_1198_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1228_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
if (!lean_is_scalar(v_a_1209_))
{
lean_object* v_val_1214_; lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1227_; 
v_val_1214_ = lean_ctor_get(v_a_1209_, 0);
v_isSharedCheck_1227_ = !lean_is_exclusive(v_a_1209_);
if (v_isSharedCheck_1227_ == 0)
{
v___x_1216_ = v_a_1209_;
v_isShared_1217_ = v_isSharedCheck_1227_;
goto v_resetjp_1215_;
}
else
{
lean_inc(v_val_1214_);
lean_dec(v_a_1209_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1227_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
uint8_t v___x_1218_; 
v___x_1218_ = lean_nat_dec_le(v_val_1214_, v_limit_1196_);
lean_dec(v_val_1214_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1219_; 
lean_del_object(v___x_1216_);
lean_del_object(v___x_1211_);
v___x_1219_ = l_Std_Http_Internal_Outbox_awaitWritten___redArg(v_outbox_1197_);
return v___x_1219_;
}
else
{
lean_object* v___x_1220_; lean_object* v___x_1222_; 
lean_dec_ref(v_outbox_1197_);
v___x_1220_ = lean_box(v___x_1218_);
if (v_isShared_1212_ == 0)
{
lean_ctor_set(v___x_1211_, 0, v___x_1220_);
v___x_1222_ = v___x_1211_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v___x_1220_);
v___x_1222_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
lean_object* v___x_1224_; 
if (v_isShared_1217_ == 0)
{
lean_ctor_set_tag(v___x_1216_, 0);
lean_ctor_set(v___x_1216_, 0, v___x_1222_);
v___x_1224_ = v___x_1216_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v___x_1222_);
v___x_1224_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
return v___x_1224_;
}
}
}
}
}
else
{
lean_object* v___x_1213_; 
lean_del_object(v___x_1211_);
lean_dec_ref(v_outbox_1197_);
v___x_1213_ = ((lean_object*)(l_Std_Http_Internal_Outbox_push___redArg___lam__0___closed__1));
return v___x_1213_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___lam__0___boxed(lean_object* v_limit_1229_, lean_object* v_outbox_1230_, lean_object* v_x_1231_, lean_object* v___y_1232_){
_start:
{
lean_object* v_res_1233_; 
v_res_1233_ = l_Std_Http_Internal_Outbox_push___redArg___lam__0(v_limit_1229_, v_outbox_1230_, v_x_1231_);
lean_dec(v_limit_1229_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg(lean_object* v_inst_1234_, lean_object* v_outbox_1235_, lean_object* v_buffer_1236_, lean_object* v_limit_1237_){
_start:
{
lean_object* v___f_1239_; lean_object* v___x_1240_; uint8_t v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
lean_inc_ref(v_outbox_1235_);
v___f_1239_ = lean_alloc_closure((void*)(l_Std_Http_Internal_Outbox_push___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1239_, 0, v_limit_1237_);
lean_closure_set(v___f_1239_, 1, v_outbox_1235_);
v___x_1240_ = lean_unsigned_to_nat(0u);
v___x_1241_ = 0;
v___x_1242_ = l_Std_Http_Internal_Outbox_send___redArg(v_inst_1234_, v_outbox_1235_, v_buffer_1236_);
v___x_1243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1243_, 0, v___x_1242_);
v___x_1244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1244_, 0, v___x_1243_);
v___x_1245_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1240_, v___x_1241_, v___x_1244_, v___f_1239_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___redArg___boxed(lean_object* v_inst_1246_, lean_object* v_outbox_1247_, lean_object* v_buffer_1248_, lean_object* v_limit_1249_, lean_object* v_a_1250_){
_start:
{
lean_object* v_res_1251_; 
v_res_1251_ = l_Std_Http_Internal_Outbox_push___redArg(v_inst_1246_, v_outbox_1247_, v_buffer_1248_, v_limit_1249_);
return v_res_1251_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push(lean_object* v_00_u03b1_1252_, lean_object* v_inst_1253_, lean_object* v_outbox_1254_, lean_object* v_buffer_1255_, lean_object* v_limit_1256_){
_start:
{
lean_object* v___x_1258_; 
v___x_1258_ = l_Std_Http_Internal_Outbox_push___redArg(v_inst_1253_, v_outbox_1254_, v_buffer_1255_, v_limit_1256_);
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Outbox_push___boxed(lean_object* v_00_u03b1_1259_, lean_object* v_inst_1260_, lean_object* v_outbox_1261_, lean_object* v_buffer_1262_, lean_object* v_limit_1263_, lean_object* v_a_1264_){
_start:
{
lean_object* v_res_1265_; 
v_res_1265_ = l_Std_Http_Internal_Outbox_push(v_00_u03b1_1259_, v_inst_1260_, v_outbox_1261_, v_buffer_1262_, v_limit_1263_);
return v_res_1265_;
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
