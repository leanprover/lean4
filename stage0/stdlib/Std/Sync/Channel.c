// Lean compiler output
// Module: Std.Sync.Channel
// Imports: public import Init.Data.Queue public import Std.Sync.Mutex public import Std.Async.IO import Init.Data.Vector.Basic import Init.Data.Option.BasicAux import Init.Omega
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
lean_object* l_Std_Queue_dequeue_x3f___redArg(lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* lean_io_promise_new();
lean_object* l_Std_Queue_enqueue___redArg(lean_object*, lean_object*);
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_io_basemutex_lock(lean_object*);
lean_object* lean_io_basemutex_unlock(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_io_bind_task(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_io_wait(lean_object*);
lean_object* l_Std_Queue_empty___redArg();
lean_object* l_Std_Mutex_new___redArg(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Array_range(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Std_Queue_isEmpty___redArg(lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_set___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_IO_Promise_resolve___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_swap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Queue_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Async_EAsync_instMonad___redArg();
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_EIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Function_comp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_mapError___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_closed_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_closed_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_closed_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_closed_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_alreadyClosed_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_alreadyClosed_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_alreadyClosed_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_alreadyClosed_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_CloseableChannel_instReprError_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Std.CloseableChannel.Error.closed"};
static const lean_object* l_Std_CloseableChannel_instReprError_repr___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instReprError_repr___closed__0_value;
static const lean_ctor_object l_Std_CloseableChannel_instReprError_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_CloseableChannel_instReprError_repr___closed__0_value)}};
static const lean_object* l_Std_CloseableChannel_instReprError_repr___closed__1 = (const lean_object*)&l_Std_CloseableChannel_instReprError_repr___closed__1_value;
static const lean_string_object l_Std_CloseableChannel_instReprError_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Std.CloseableChannel.Error.alreadyClosed"};
static const lean_object* l_Std_CloseableChannel_instReprError_repr___closed__2 = (const lean_object*)&l_Std_CloseableChannel_instReprError_repr___closed__2_value;
static const lean_ctor_object l_Std_CloseableChannel_instReprError_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_CloseableChannel_instReprError_repr___closed__2_value)}};
static const lean_object* l_Std_CloseableChannel_instReprError_repr___closed__3 = (const lean_object*)&l_Std_CloseableChannel_instReprError_repr___closed__3_value;
static lean_once_cell_t l_Std_CloseableChannel_instReprError_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_CloseableChannel_instReprError_repr___closed__4;
static lean_once_cell_t l_Std_CloseableChannel_instReprError_repr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_CloseableChannel_instReprError_repr___closed__5;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instReprError_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instReprError_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_CloseableChannel_instReprError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instReprError_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_CloseableChannel_instReprError___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instReprError___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_CloseableChannel_instReprError = (const lean_object*)&l_Std_CloseableChannel_instReprError___closed__0_value;
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Error_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_CloseableChannel_instDecidableEqError(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instDecidableEqError___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_CloseableChannel_instHashableError_hash(uint8_t);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instHashableError_hash___boxed(lean_object*);
static const lean_closure_object l_Std_CloseableChannel_instHashableError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instHashableError_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_CloseableChannel_instHashableError___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instHashableError___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_CloseableChannel_instHashableError = (const lean_object*)&l_Std_CloseableChannel_instHashableError___closed__0_value;
static const lean_string_object l_Std_CloseableChannel_instToStringError___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "trying to send on an already closed channel"};
static const lean_object* l_Std_CloseableChannel_instToStringError___lam__0___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instToStringError___lam__0___closed__0_value;
static const lean_string_object l_Std_CloseableChannel_instToStringError___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "trying to close an already closed channel"};
static const lean_object* l_Std_CloseableChannel_instToStringError___lam__0___closed__1 = (const lean_object*)&l_Std_CloseableChannel_instToStringError___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instToStringError___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instToStringError___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_CloseableChannel_instToStringError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instToStringError___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_CloseableChannel_instToStringError___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instToStringError___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_CloseableChannel_instToStringError = (const lean_object*)&l_Std_CloseableChannel_instToStringError___closed__0_value;
static const lean_ctor_object l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_CloseableChannel_instToStringError___lam__0___closed__0_value)}};
static const lean_object* l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__0_value;
static const lean_ctor_object l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_CloseableChannel_instToStringError___lam__0___closed__1_value)}};
static const lean_object* l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__1 = (const lean_object*)&l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_CloseableChannel_instMonadLiftEIOErrorIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_CloseableChannel_instMonadLiftEIOErrorIO___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instMonadLiftEIOErrorIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_CloseableChannel_instMonadLiftEIOErrorIO = (const lean_object*)&l_Std_CloseableChannel_instMonadLiftEIOErrorIO___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_normal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_normal_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_select_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_select_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___lam__0(uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___closed__0_value;
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0;
static lean_once_cell_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg();
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__0_value;
static lean_once_cell_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1;
static const lean_ctor_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__2 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__2_value;
static lean_once_cell_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__0_value)}};
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__1_value;
static const lean_ctor_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__2 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__2_value;
static const lean_ctor_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__2_value)}};
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___closed__0 = (const lean_object*)&l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__0_value;
static const lean_ctor_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__0_value)}};
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__1 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__0 = (const lean_object*)&l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__0_value;
static const lean_ctor_object l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__0_value)}};
static const lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__1 = (const lean_object*)&l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__1_value;
static const lean_closure_object l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__2 = (const lean_object*)&l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___closed__0 = (const lean_object*)&l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__10(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__10___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__1 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__1_value;
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__6___boxed, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__0_value),((lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__1_value)} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__2 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__2_value;
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__10___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__3 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__3_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg();
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__8(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__8___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__4___boxed, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__0_value),((lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__0_value)} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__1 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__1_value;
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__8___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__2 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__0_value;
static const lean_array_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__1 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_incMod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_incMod___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___closed__0 = (const lean_object*)&l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__6(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__6___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__0_value)} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__6___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__1 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_unbounded_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_unbounded_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_zero_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_zero_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_bounded_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_bounded_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_CloseableChannel_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_CloseableChannel_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_CloseableChannel_isClosed___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_isClosed___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_CloseableChannel_isClosed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_isClosed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recvSelector___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recvSelector(lean_object*, lean_object*);
static lean_once_cell_t l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_recvSelector___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__1 = (const lean_object*)&l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__1_value;
static const lean_ctor_object l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__0_value),((lean_object*)&l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__1_value)}};
static const lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__2 = (const lean_object*)&l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__0_value)} };
static const lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__1 = (const lean_object*)&l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__1_value;
static const lean_closure_object l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__1_value)} };
static const lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__2 = (const lean_object*)&l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lean_mk_io_user_error, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_CloseableChannel_instToStringError___closed__0_value)} };
static const lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__0 = (const lean_object*)&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__0_value)} };
static const lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__1 = (const lean_object*)&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__1_value;
static const lean_closure_object l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__2 = (const lean_object*)&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__2_value;
static lean_once_cell_t l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3;
static lean_once_cell_t l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4;
static lean_once_cell_t l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_Sync_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_Sync_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_Sync_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_Sync_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_isClosed___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_isClosed___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_isClosed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_isClosed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_new___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_new(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_new___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Channel_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Channel_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Channel_recvSelector___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Std_Channel_recvSelector___redArg___lam__1___closed__0 = (const lean_object*)&l_Std_Channel_recvSelector___redArg___lam__1___closed__0_value;
static const lean_string_object l_Std_Channel_recvSelector___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Std_Channel_recvSelector___redArg___lam__1___closed__1 = (const lean_object*)&l_Std_Channel_recvSelector___redArg___lam__1___closed__1_value;
static const lean_string_object l_Std_Channel_recvSelector___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Std_Channel_recvSelector___redArg___lam__1___closed__2 = (const lean_object*)&l_Std_Channel_recvSelector___redArg___lam__1___closed__2_value;
static lean_once_cell_t l_Std_Channel_recvSelector___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Channel_recvSelector___redArg___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Std_Channel_recvSelector___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__0 = (const lean_object*)&l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__0_value)} };
static const lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__1 = (const lean_object*)&l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__1_value;
static const lean_closure_object l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__1_value)} };
static const lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__2 = (const lean_object*)&l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Channel_instAsyncReadOfInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Channel_instAsyncReadOfInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__0 = (const lean_object*)&l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__0_value)} };
static const lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__1 = (const lean_object*)&l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__1_value;
static const lean_closure_object l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__1_value)} };
static const lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__2 = (const lean_object*)&l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__2_value;
static lean_once_cell_t l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3;
static lean_once_cell_t l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4;
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Channel_instAsyncWriteOfInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Channel_instAsyncWriteOfInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_sync___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_sync___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_sync(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_sync___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Channel_Sync_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Channel_Sync_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Std_CloseableChannel_Error_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Std_CloseableChannel_Error_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Std_CloseableChannel_Error_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_closed_elim___redArg(lean_object* v_closed_22_){
_start:
{
lean_inc(v_closed_22_);
return v_closed_22_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_closed_elim___redArg___boxed(lean_object* v_closed_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Std_CloseableChannel_Error_closed_elim___redArg(v_closed_23_);
lean_dec(v_closed_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_closed_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_closed_28_){
_start:
{
lean_inc(v_closed_28_);
return v_closed_28_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_closed_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_closed_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Std_CloseableChannel_Error_closed_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_closed_32_);
lean_dec(v_closed_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_alreadyClosed_elim___redArg(lean_object* v_alreadyClosed_35_){
_start:
{
lean_inc(v_alreadyClosed_35_);
return v_alreadyClosed_35_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_alreadyClosed_elim___redArg___boxed(lean_object* v_alreadyClosed_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Std_CloseableChannel_Error_alreadyClosed_elim___redArg(v_alreadyClosed_36_);
lean_dec(v_alreadyClosed_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_alreadyClosed_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_alreadyClosed_41_){
_start:
{
lean_inc(v_alreadyClosed_41_);
return v_alreadyClosed_41_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_alreadyClosed_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_alreadyClosed_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Std_CloseableChannel_Error_alreadyClosed_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_alreadyClosed_45_);
lean_dec(v_alreadyClosed_45_);
return v_res_47_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instReprError_repr___closed__4(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_unsigned_to_nat(2u);
v___x_55_ = lean_nat_to_int(v___x_54_);
return v___x_55_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instReprError_repr___closed__5(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lean_unsigned_to_nat(1u);
v___x_57_ = lean_nat_to_int(v___x_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instReprError_repr(uint8_t v_x_58_, lean_object* v_prec_59_){
_start:
{
lean_object* v___y_61_; lean_object* v___y_68_; 
if (v_x_58_ == 0)
{
lean_object* v___x_74_; uint8_t v___x_75_; 
v___x_74_ = lean_unsigned_to_nat(1024u);
v___x_75_ = lean_nat_dec_le(v___x_74_, v_prec_59_);
if (v___x_75_ == 0)
{
lean_object* v___x_76_; 
v___x_76_ = lean_obj_once(&l_Std_CloseableChannel_instReprError_repr___closed__4, &l_Std_CloseableChannel_instReprError_repr___closed__4_once, _init_l_Std_CloseableChannel_instReprError_repr___closed__4);
v___y_61_ = v___x_76_;
goto v___jp_60_;
}
else
{
lean_object* v___x_77_; 
v___x_77_ = lean_obj_once(&l_Std_CloseableChannel_instReprError_repr___closed__5, &l_Std_CloseableChannel_instReprError_repr___closed__5_once, _init_l_Std_CloseableChannel_instReprError_repr___closed__5);
v___y_61_ = v___x_77_;
goto v___jp_60_;
}
}
else
{
lean_object* v___x_78_; uint8_t v___x_79_; 
v___x_78_ = lean_unsigned_to_nat(1024u);
v___x_79_ = lean_nat_dec_le(v___x_78_, v_prec_59_);
if (v___x_79_ == 0)
{
lean_object* v___x_80_; 
v___x_80_ = lean_obj_once(&l_Std_CloseableChannel_instReprError_repr___closed__4, &l_Std_CloseableChannel_instReprError_repr___closed__4_once, _init_l_Std_CloseableChannel_instReprError_repr___closed__4);
v___y_68_ = v___x_80_;
goto v___jp_67_;
}
else
{
lean_object* v___x_81_; 
v___x_81_ = lean_obj_once(&l_Std_CloseableChannel_instReprError_repr___closed__5, &l_Std_CloseableChannel_instReprError_repr___closed__5_once, _init_l_Std_CloseableChannel_instReprError_repr___closed__5);
v___y_68_ = v___x_81_;
goto v___jp_67_;
}
}
v___jp_60_:
{
lean_object* v___x_62_; lean_object* v___x_63_; uint8_t v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_62_ = ((lean_object*)(l_Std_CloseableChannel_instReprError_repr___closed__1));
lean_inc(v___y_61_);
v___x_63_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_63_, 0, v___y_61_);
lean_ctor_set(v___x_63_, 1, v___x_62_);
v___x_64_ = 0;
v___x_65_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_65_, 0, v___x_63_);
lean_ctor_set_uint8(v___x_65_, sizeof(void*)*1, v___x_64_);
v___x_66_ = l_Repr_addAppParen(v___x_65_, v_prec_59_);
return v___x_66_;
}
v___jp_67_:
{
lean_object* v___x_69_; lean_object* v___x_70_; uint8_t v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_69_ = ((lean_object*)(l_Std_CloseableChannel_instReprError_repr___closed__3));
lean_inc(v___y_68_);
v___x_70_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_70_, 0, v___y_68_);
lean_ctor_set(v___x_70_, 1, v___x_69_);
v___x_71_ = 0;
v___x_72_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_72_, 0, v___x_70_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1, v___x_71_);
v___x_73_ = l_Repr_addAppParen(v___x_72_, v_prec_59_);
return v___x_73_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instReprError_repr___boxed(lean_object* v_x_82_, lean_object* v_prec_83_){
_start:
{
uint8_t v_x_117__boxed_84_; lean_object* v_res_85_; 
v_x_117__boxed_84_ = lean_unbox(v_x_82_);
v_res_85_ = l_Std_CloseableChannel_instReprError_repr(v_x_117__boxed_84_, v_prec_83_);
lean_dec(v_prec_83_);
return v_res_85_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Error_ofNat(lean_object* v_n_88_){
_start:
{
lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_89_ = lean_unsigned_to_nat(0u);
v___x_90_ = lean_nat_dec_le(v_n_88_, v___x_89_);
if (v___x_90_ == 0)
{
uint8_t v___x_91_; 
v___x_91_ = 1;
return v___x_91_;
}
else
{
uint8_t v___x_92_; 
v___x_92_ = 0;
return v___x_92_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Error_ofNat___boxed(lean_object* v_n_93_){
_start:
{
uint8_t v_res_94_; lean_object* v_r_95_; 
v_res_94_ = l_Std_CloseableChannel_Error_ofNat(v_n_93_);
lean_dec(v_n_93_);
v_r_95_ = lean_box(v_res_94_);
return v_r_95_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_instDecidableEqError(uint8_t v_x_96_, uint8_t v_y_97_){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_98_ = lean_box(v_x_96_);
v___x_99_ = lean_obj_tag_nat(v___x_98_);
lean_dec(v___x_98_);
v___x_100_ = lean_box(v_y_97_);
v___x_101_ = lean_obj_tag_nat(v___x_100_);
lean_dec(v___x_100_);
v___x_102_ = lean_nat_dec_eq(v___x_99_, v___x_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instDecidableEqError___boxed(lean_object* v_x_103_, lean_object* v_y_104_){
_start:
{
uint8_t v_x_23__boxed_105_; uint8_t v_y_24__boxed_106_; uint8_t v_res_107_; lean_object* v_r_108_; 
v_x_23__boxed_105_ = lean_unbox(v_x_103_);
v_y_24__boxed_106_ = lean_unbox(v_y_104_);
v_res_107_ = l_Std_CloseableChannel_instDecidableEqError(v_x_23__boxed_105_, v_y_24__boxed_106_);
v_r_108_ = lean_box(v_res_107_);
return v_r_108_;
}
}
LEAN_EXPORT uint64_t l_Std_CloseableChannel_instHashableError_hash(uint8_t v_t_109_){
_start:
{
if (v_t_109_ == 0)
{
uint64_t v___x_110_; 
v___x_110_ = 0ULL;
return v___x_110_;
}
else
{
uint64_t v___x_111_; 
v___x_111_ = 1ULL;
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instHashableError_hash___boxed(lean_object* v_t_112_){
_start:
{
uint8_t v_t_boxed_113_; uint64_t v_res_114_; lean_object* v_r_115_; 
v_t_boxed_113_ = lean_unbox(v_t_112_);
v_res_114_ = l_Std_CloseableChannel_instHashableError_hash(v_t_boxed_113_);
v_r_115_ = lean_box_uint64(v_res_114_);
return v_r_115_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instToStringError___lam__0(uint8_t v_x_120_){
_start:
{
if (v_x_120_ == 0)
{
lean_object* v___x_121_; 
v___x_121_ = ((lean_object*)(l_Std_CloseableChannel_instToStringError___lam__0___closed__0));
return v___x_121_;
}
else
{
lean_object* v___x_122_; 
v___x_122_ = ((lean_object*)(l_Std_CloseableChannel_instToStringError___lam__0___closed__1));
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instToStringError___lam__0___boxed(lean_object* v_x_123_){
_start:
{
uint8_t v_x_26__boxed_124_; lean_object* v_res_125_; 
v_x_26__boxed_124_ = lean_unbox(v_x_123_);
v_res_125_ = l_Std_CloseableChannel_instToStringError___lam__0(v_x_26__boxed_124_);
return v_res_125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0(lean_object* v_00_u03b1_132_, lean_object* v_x_133_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lean_apply_1(v_x_133_, lean_box(0));
if (lean_ptr_tag(v___x_135_) == 0)
{
lean_object* v_a_136_; uint8_t v_tag_137_; 
v_a_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_a_136_);
lean_dec_ref_known(v___x_135_, 1);
v_tag_137_ = 0;
struct lean_results_1 _res = {v_a_136_, v_tag_137_};
return _res;
}
else
{
lean_object* v_a_138_; uint8_t v___x_139_; 
v_a_138_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_a_138_);
lean_dec_ref_known(v___x_135_, 1);
v___x_139_ = lean_unbox(v_a_138_);
lean_dec(v_a_138_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; uint8_t v_tag_141_; 
v___x_140_ = ((lean_object*)(l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__0));
v_tag_141_ = 1;
struct lean_results_1 _res = {v___x_140_, v_tag_141_};
return _res;
}
else
{
lean_object* v___x_142_; uint8_t v_tag_143_; 
v___x_142_ = ((lean_object*)(l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__1));
v_tag_143_ = 1;
struct lean_results_1 _res = {v___x_142_, v_tag_143_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___boxed(lean_object* v_00_u03b1_144_, lean_object* v_x_145_, lean_object* v___y_146_){
_start:
{
lean_object* v_res_147_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0(v_00_u03b1_144_, v_x_145_);
v_res_147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_147_, 0, _res.v0);
}
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___redArg(lean_object* v_x_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = lean_obj_tag_nat(v_x_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___redArg___boxed(lean_object* v_x_152_){
_start:
{
lean_object* v_res_153_; 
v_res_153_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___redArg(v_x_152_);
lean_dec_ref(v_x_152_);
return v_res_153_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl(lean_object* v_00_u03b1_154_, lean_object* v_x_155_){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = lean_obj_tag_nat(v_x_155_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___boxed(lean_object* v_00_u03b1_157_, lean_object* v_x_158_){
_start:
{
lean_object* v_res_159_; 
v_res_159_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl(v_00_u03b1_157_, v_x_158_);
lean_dec_ref(v_x_158_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(lean_object* v_t_160_, lean_object* v_k_161_){
_start:
{
if (lean_ptr_tag(v_t_160_) == 0)
{
lean_object* v_promise_162_; lean_object* v___x_163_; 
v_promise_162_ = lean_ctor_get(v_t_160_, 0);
lean_inc(v_promise_162_);
lean_dec_ref_known(v_t_160_, 1);
v___x_163_ = lean_apply_1(v_k_161_, v_promise_162_);
return v___x_163_;
}
else
{
lean_object* v_finished_164_; lean_object* v___x_165_; 
v_finished_164_ = lean_ctor_get(v_t_160_, 0);
lean_inc_ref(v_finished_164_);
lean_dec_ref_known(v_t_160_, 1);
v___x_165_ = lean_apply_1(v_k_161_, v_finished_164_);
return v___x_165_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim(lean_object* v_00_u03b1_166_, lean_object* v_motive_167_, lean_object* v_ctorIdx_168_, lean_object* v_t_169_, lean_object* v_h_170_, lean_object* v_k_171_){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_169_, v_k_171_);
return v___x_172_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___boxed(lean_object* v_00_u03b1_173_, lean_object* v_motive_174_, lean_object* v_ctorIdx_175_, lean_object* v_t_176_, lean_object* v_h_177_, lean_object* v_k_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim(v_00_u03b1_173_, v_motive_174_, v_ctorIdx_175_, v_t_176_, v_h_177_, v_k_178_);
lean_dec(v_ctorIdx_175_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_normal_elim___redArg(lean_object* v_t_180_, lean_object* v_normal_181_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_180_, v_normal_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_normal_elim(lean_object* v_00_u03b1_183_, lean_object* v_motive_184_, lean_object* v_t_185_, lean_object* v_h_186_, lean_object* v_normal_187_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_185_, v_normal_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_select_elim___redArg(lean_object* v_t_189_, lean_object* v_select_190_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_189_, v_select_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_select_elim(lean_object* v_00_u03b1_192_, lean_object* v_motive_193_, lean_object* v_t_194_, lean_object* v_h_195_, lean_object* v_select_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_194_, v_select_196_);
return v___x_197_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg(lean_object* v_x_198_, lean_object* v_w_199_, lean_object* v_lose_200_){
_start:
{
lean_object* v_finished_202_; lean_object* v_promise_203_; lean_object* v___x_204_; uint8_t v___y_206_; uint8_t v___x_214_; 
v_finished_202_ = lean_ctor_get(v_w_199_, 0);
v_promise_203_ = lean_ctor_get(v_w_199_, 1);
v___x_204_ = lean_st_ref_take(v_finished_202_);
v___x_214_ = lean_unbox(v___x_204_);
lean_dec(v___x_204_);
if (v___x_214_ == 0)
{
uint8_t v___x_215_; 
v___x_215_ = 1;
v___y_206_ = v___x_215_;
goto v___jp_205_;
}
else
{
uint8_t v___x_216_; 
v___x_216_ = 0;
v___y_206_ = v___x_216_;
goto v___jp_205_;
}
v___jp_205_:
{
uint8_t v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = 1;
v___x_208_ = lean_box(v___x_207_);
v___x_209_ = lean_st_ref_put(v_finished_202_, v___x_208_);
if (v___y_206_ == 0)
{
lean_object* v___x_210_; uint8_t v___x_211_; 
lean_dec(v_x_198_);
v___x_210_ = lean_apply_1(v_lose_200_, lean_box(0));
v___x_211_ = lean_unbox(v___x_210_);
return v___x_211_;
}
else
{
lean_object* v___x_212_; lean_object* v___x_213_; 
lean_dec_ref(v_lose_200_);
v___x_212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_212_, 0, v_x_198_);
v___x_213_ = lean_io_promise_resolve(v___x_212_, v_promise_203_);
return v___y_206_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg___boxed(lean_object* v_x_217_, lean_object* v_w_218_, lean_object* v_lose_219_, lean_object* v___y_220_){
_start:
{
uint8_t v_res_221_; lean_object* v_r_222_; 
v_res_221_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg(v_x_217_, v_w_218_, v_lose_219_);
lean_dec_ref(v_w_218_);
v_r_222_ = lean_box(v_res_221_);
return v_r_222_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0(lean_object* v_00_u03b1_223_, lean_object* v_x_224_, lean_object* v_w_225_, lean_object* v_lose_226_){
_start:
{
uint8_t v___x_228_; 
v___x_228_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg(v_x_224_, v_w_225_, v_lose_226_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___boxed(lean_object* v_00_u03b1_229_, lean_object* v_x_230_, lean_object* v_w_231_, lean_object* v_lose_232_, lean_object* v___y_233_){
_start:
{
uint8_t v_res_234_; lean_object* v_r_235_; 
v_res_234_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0(v_00_u03b1_229_, v_x_230_, v_w_231_, v_lose_232_);
lean_dec_ref(v_w_231_);
v_r_235_ = lean_box(v_res_234_);
return v_r_235_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___lam__0(uint8_t v___x_236_){
_start:
{
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___lam__0___boxed(lean_object* v___x_238_, lean_object* v___y_239_){
_start:
{
uint8_t v___x_314__boxed_240_; uint8_t v_res_241_; lean_object* v_r_242_; 
v___x_314__boxed_240_ = lean_unbox(v___x_238_);
v_res_241_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___lam__0(v___x_314__boxed_240_);
v_r_242_ = lean_box(v_res_241_);
return v_r_242_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(lean_object* v_c_246_, lean_object* v_x_247_){
_start:
{
if (lean_ptr_tag(v_c_246_) == 0)
{
lean_object* v_promise_249_; lean_object* v___x_250_; uint8_t v___x_251_; 
v_promise_249_ = lean_ctor_get(v_c_246_, 0);
v___x_250_ = lean_io_promise_resolve(v_x_247_, v_promise_249_);
v___x_251_ = 1;
return v___x_251_;
}
else
{
lean_object* v_finished_252_; lean_object* v_lose_253_; uint8_t v___x_254_; 
v_finished_252_ = lean_ctor_get(v_c_246_, 0);
v_lose_253_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___closed__0));
v___x_254_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg(v_x_247_, v_finished_252_, v_lose_253_);
return v___x_254_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___boxed(lean_object* v_c_255_, lean_object* v_x_256_, lean_object* v_a_257_){
_start:
{
uint8_t v_res_258_; lean_object* v_r_259_; 
v_res_258_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_c_255_, v_x_256_);
lean_dec_ref(v_c_255_);
v_r_259_ = lean_box(v_res_258_);
return v_r_259_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve(lean_object* v_00_u03b1_260_, lean_object* v_c_261_, lean_object* v_x_262_){
_start:
{
uint8_t v___x_264_; 
v___x_264_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_c_261_, v_x_262_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___boxed(lean_object* v_00_u03b1_265_, lean_object* v_c_266_, lean_object* v_x_267_, lean_object* v_a_268_){
_start:
{
uint8_t v_res_269_; lean_object* v_r_270_; 
v_res_269_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve(v_00_u03b1_265_, v_c_266_, v_x_267_);
lean_dec_ref(v_c_266_);
v_r_270_ = lean_box(v_res_269_);
return v_r_270_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0(void){
_start:
{
lean_object* v___x_271_; 
v___x_271_ = l_Std_Queue_empty___redArg();
return v___x_271_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1(void){
_start:
{
uint8_t v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_272_ = 0;
v___x_273_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_274_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_274_, 0, v___x_273_);
lean_ctor_set(v___x_274_, 1, v___x_273_);
lean_ctor_set_uint8(v___x_274_, sizeof(void*)*2, v___x_272_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg(){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_276_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1);
v___x_277_ = l_Std_Mutex_new___redArg(v___x_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___boxed(lean_object* v_a_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg();
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new(lean_object* v_00_u03b1_280_){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg();
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___boxed(lean_object* v_00_u03b1_283_, lean_object* v_a_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new(v_00_u03b1_283_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(lean_object* v_mutex_286_, lean_object* v_k_287_){
_start:
{
lean_object* v_ref_289_; lean_object* v_mutex_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v_ref_289_ = lean_ctor_get(v_mutex_286_, 0);
lean_inc(v_ref_289_);
v_mutex_290_ = lean_ctor_get(v_mutex_286_, 1);
lean_inc(v_mutex_290_);
lean_dec_ref(v_mutex_286_);
v___x_291_ = lean_io_basemutex_lock(v_mutex_290_);
v___x_292_ = lean_apply_2(v_k_287_, v_ref_289_, lean_box(0));
v___x_293_ = lean_io_basemutex_unlock(v_mutex_290_);
lean_dec(v_mutex_290_);
return v___x_292_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg___boxed(lean_object* v_mutex_294_, lean_object* v_k_295_, lean_object* v___y_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_mutex_294_, v_k_295_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1(lean_object* v_00_u03b1_298_, lean_object* v_00_u03b2_299_, lean_object* v_mutex_300_, lean_object* v_k_301_){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_mutex_300_, v_k_301_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___boxed(lean_object* v_00_u03b1_304_, lean_object* v_00_u03b2_305_, lean_object* v_mutex_306_, lean_object* v_k_307_, lean_object* v___y_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1(v_00_u03b1_304_, v_00_u03b2_305_, v_mutex_306_, v_k_307_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg(lean_object* v_v_310_, lean_object* v___y_311_){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v_values_315_; lean_object* v_consumers_316_; uint8_t v_closed_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_343_; 
v___x_313_ = lean_box(0);
v___x_314_ = lean_st_ref_get(v___y_311_);
v_values_315_ = lean_ctor_get(v___x_314_, 0);
v_consumers_316_ = lean_ctor_get(v___x_314_, 1);
v_closed_317_ = lean_ctor_get_uint8(v___x_314_, sizeof(void*)*2);
v_isSharedCheck_343_ = !lean_is_exclusive(v___x_314_);
if (v_isSharedCheck_343_ == 0)
{
v___x_319_ = v___x_314_;
v_isShared_320_ = v_isSharedCheck_343_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_consumers_316_);
lean_inc(v_values_315_);
lean_dec(v___x_314_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_343_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v___x_321_; 
lean_inc_ref(v_consumers_316_);
v___x_321_ = l_Std_Queue_dequeue_x3f___redArg(v_consumers_316_);
if (!lean_is_scalar(v___x_321_))
{
lean_object* v_val_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_342_; 
lean_dec_ref(v_consumers_316_);
v_val_327_ = lean_ctor_get(v___x_321_, 0);
v_isSharedCheck_342_ = !lean_is_exclusive(v___x_321_);
if (v_isSharedCheck_342_ == 0)
{
v___x_329_ = v___x_321_;
v_isShared_330_ = v_isSharedCheck_342_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_val_327_);
lean_dec(v___x_321_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_342_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v_fst_331_; lean_object* v_snd_332_; lean_object* v___x_334_; 
v_fst_331_ = lean_ctor_get(v_val_327_, 0);
lean_inc(v_fst_331_);
v_snd_332_ = lean_ctor_get(v_val_327_, 1);
lean_inc(v_snd_332_);
lean_dec(v_val_327_);
lean_inc(v_v_310_);
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 0, v_v_310_);
v___x_334_ = v___x_329_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_v_310_);
v___x_334_ = v_reuseFailAlloc_341_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
uint8_t v___x_335_; lean_object* v___x_337_; 
v___x_335_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_fst_331_, v___x_334_);
lean_dec(v_fst_331_);
if (v_isShared_320_ == 0)
{
lean_ctor_set(v___x_319_, 1, v_snd_332_);
v___x_337_ = v___x_319_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v_values_315_);
lean_ctor_set(v_reuseFailAlloc_340_, 1, v_snd_332_);
lean_ctor_set_uint8(v_reuseFailAlloc_340_, sizeof(void*)*2, v_closed_317_);
v___x_337_ = v_reuseFailAlloc_340_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
lean_object* v___x_338_; 
v___x_338_ = lean_st_ref_swap(v___y_311_, v___x_337_);
lean_dec(v___x_338_);
if (v___x_335_ == 0)
{
goto _start;
}
else
{
lean_dec(v_v_310_);
return v___x_313_;
}
}
}
}
}
else
{
lean_object* v___x_322_; lean_object* v___x_324_; 
v___x_322_ = l_Std_Queue_enqueue___redArg(v_v_310_, v_values_315_);
if (v_isShared_320_ == 0)
{
lean_ctor_set(v___x_319_, 0, v___x_322_);
v___x_324_ = v___x_319_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v___x_322_);
lean_ctor_set(v_reuseFailAlloc_326_, 1, v_consumers_316_);
lean_ctor_set_uint8(v_reuseFailAlloc_326_, sizeof(void*)*2, v_closed_317_);
v___x_324_ = v_reuseFailAlloc_326_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
lean_object* v___x_325_; 
v___x_325_ = lean_st_ref_swap(v___y_311_, v___x_324_);
lean_dec(v___x_325_);
return v___x_313_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg___boxed(lean_object* v_v_344_, lean_object* v___y_345_, lean_object* v___y_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg(v_v_344_, v___y_345_);
lean_dec(v___y_345_);
return v_res_347_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0(lean_object* v_v_348_, lean_object* v___y_349_){
_start:
{
lean_object* v___x_351_; uint8_t v_closed_352_; 
v___x_351_ = lean_st_ref_get(v___y_349_);
v_closed_352_ = lean_ctor_get_uint8(v___x_351_, sizeof(void*)*2);
lean_dec(v___x_351_);
if (v_closed_352_ == 0)
{
uint8_t v___x_353_; lean_object* v___x_354_; 
v___x_353_ = 1;
v___x_354_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg(v_v_348_, v___y_349_);
return v___x_353_;
}
else
{
uint8_t v___x_355_; 
lean_dec(v_v_348_);
v___x_355_ = 0;
return v___x_355_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0___boxed(lean_object* v_v_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
uint8_t v_res_359_; lean_object* v_r_360_; 
v_res_359_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0(v_v_356_, v___y_357_);
lean_dec(v___y_357_);
v_r_360_ = lean_box(v_res_359_);
return v_r_360_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(lean_object* v_ch_361_, lean_object* v_v_362_){
_start:
{
lean_object* v___f_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___f_364_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_364_, 0, v_v_362_);
v___x_365_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_361_, v___f_364_);
v___x_366_ = lean_unbox(v___x_365_);
lean_dec(v___x_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___boxed(lean_object* v_ch_367_, lean_object* v_v_368_, lean_object* v_a_369_){
_start:
{
uint8_t v_res_370_; lean_object* v_r_371_; 
v_res_370_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(v_ch_367_, v_v_368_);
v_r_371_ = lean_box(v_res_370_);
return v_r_371_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend(lean_object* v_00_u03b1_372_, lean_object* v_ch_373_, lean_object* v_v_374_){
_start:
{
uint8_t v___x_376_; 
v___x_376_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(v_ch_373_, v_v_374_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___boxed(lean_object* v_00_u03b1_377_, lean_object* v_ch_378_, lean_object* v_v_379_, lean_object* v_a_380_){
_start:
{
uint8_t v_res_381_; lean_object* v_r_382_; 
v_res_381_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend(v_00_u03b1_377_, v_ch_378_, v_v_379_);
v_r_382_ = lean_box(v_res_381_);
return v_r_382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0(lean_object* v_00_u03b1_383_, lean_object* v_v_384_, lean_object* v_inst_385_, lean_object* v_a_386_, lean_object* v___y_387_){
_start:
{
lean_object* v___x_389_; 
v___x_389_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg(v_v_384_, v___y_387_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___boxed(lean_object* v_00_u03b1_390_, lean_object* v_v_391_, lean_object* v_inst_392_, lean_object* v_a_393_, lean_object* v___y_394_, lean_object* v___y_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0(v_00_u03b1_390_, v_v_391_, v_inst_392_, v_a_393_, v___y_394_);
lean_dec(v___y_394_);
return v_res_396_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1(void){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_400_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__0));
v___x_401_ = lean_task_pure(v___x_400_);
return v___x_401_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_404_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__2));
v___x_405_ = lean_task_pure(v___x_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg(lean_object* v_ch_406_, lean_object* v_v_407_){
_start:
{
uint8_t v___x_409_; 
v___x_409_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(v_ch_406_, v_v_407_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; 
v___x_410_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1);
return v___x_410_;
}
else
{
lean_object* v___x_411_; 
v___x_411_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3);
return v___x_411_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___boxed(lean_object* v_ch_412_, lean_object* v_v_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg(v_ch_412_, v_v_413_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send(lean_object* v_00_u03b1_416_, lean_object* v_ch_417_, lean_object* v_v_418_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg(v_ch_417_, v_v_418_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___boxed(lean_object* v_00_u03b1_421_, lean_object* v_ch_422_, lean_object* v_v_423_, lean_object* v_a_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send(v_00_u03b1_421_, v_ch_422_, v_v_423_);
return v_res_425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(lean_object* v_mutex_426_, lean_object* v_k_427_){
_start:
{
lean_object* v_ref_429_; lean_object* v_mutex_430_; lean_object* v___x_431_; lean_object* v_r_432_; 
v_ref_429_ = lean_ctor_get(v_mutex_426_, 0);
lean_inc(v_ref_429_);
v_mutex_430_ = lean_ctor_get(v_mutex_426_, 1);
lean_inc(v_mutex_430_);
lean_dec_ref(v_mutex_426_);
v___x_431_ = lean_io_basemutex_lock(v_mutex_430_);
v_r_432_ = lean_apply_2(v_k_427_, v_ref_429_, lean_box(0));
if (lean_ptr_tag(v_r_432_) == 0)
{
lean_object* v_a_433_; lean_object* v___x_434_; uint8_t v_tag_435_; 
v_a_433_ = lean_ctor_get(v_r_432_, 0);
lean_inc(v_a_433_);
lean_dec_ref_known(v_r_432_, 1);
v___x_434_ = lean_io_basemutex_unlock(v_mutex_430_);
lean_dec(v_mutex_430_);
v_tag_435_ = 0;
struct lean_results_1 _res = {v_a_433_, v_tag_435_};
return _res;
}
else
{
lean_object* v_a_436_; lean_object* v___x_437_; uint8_t v_tag_438_; 
v_a_436_ = lean_ctor_get(v_r_432_, 0);
lean_inc(v_a_436_);
lean_dec_ref_known(v_r_432_, 1);
v___x_437_ = lean_io_basemutex_unlock(v_mutex_430_);
lean_dec(v_mutex_430_);
v_tag_438_ = 1;
struct lean_results_1 _res = {v_a_436_, v_tag_438_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg___boxed(lean_object* v_mutex_439_, lean_object* v_k_440_, lean_object* v___y_441_){
_start:
{
lean_object* v_res_442_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_mutex_439_, v_k_440_);
v_res_442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_442_, 0, _res.v0);
}
return v_res_442_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1(lean_object* v_00_u03b1_443_, lean_object* v_00_u03b2_444_, lean_object* v_mutex_445_, lean_object* v_k_446_){
_start:
{
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_mutex_445_, v_k_446_);
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___boxed(lean_object* v_00_u03b1_450_, lean_object* v_00_u03b2_451_, lean_object* v_mutex_452_, lean_object* v_k_453_, lean_object* v___y_454_){
_start:
{
lean_object* v_res_455_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1(v_00_u03b1_450_, v_00_u03b2_451_, v_mutex_452_, v_k_453_);
v_res_455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_455_, 0, _res.v0);
}
return v_res_455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(lean_object* v_as_456_, size_t v_sz_457_, size_t v_i_458_, lean_object* v_b_459_){
_start:
{
uint8_t v___x_461_; 
v___x_461_ = lean_usize_dec_lt(v_i_458_, v_sz_457_);
if (v___x_461_ == 0)
{
uint8_t v_tag_462_; 
v_tag_462_ = 0;
struct lean_results_1 _res = {v_b_459_, v_tag_462_};
return _res;
}
else
{
lean_object* v___x_463_; lean_object* v_a_464_; lean_object* v___x_465_; uint8_t v___x_466_; size_t v___x_467_; size_t v___x_468_; 
v___x_463_ = lean_box(0);
v_a_464_ = lean_array_uget_borrowed(v_as_456_, v_i_458_);
v___x_465_ = lean_box(0);
v___x_466_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_a_464_, v___x_465_);
v___x_467_ = ((size_t)1ULL);
v___x_468_ = lean_usize_add(v_i_458_, v___x_467_);
v_i_458_ = v___x_468_;
v_b_459_ = v___x_463_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg___boxed(lean_object* v_as_471_, lean_object* v_sz_472_, lean_object* v_i_473_, lean_object* v_b_474_, lean_object* v___y_475_){
_start:
{
size_t v_sz_boxed_476_; size_t v_i_boxed_477_; lean_object* v_res_478_; 
v_sz_boxed_476_ = lean_unbox_usize(v_sz_472_);
lean_dec(v_sz_472_);
v_i_boxed_477_ = lean_unbox_usize(v_i_473_);
lean_dec(v_i_473_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(v_as_471_, v_sz_boxed_476_, v_i_boxed_477_, v_b_474_);
v_res_478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_478_, 0, _res.v0);
}
lean_dec_ref(v_as_471_);
return v_res_478_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0(lean_object* v___y_479_){
_start:
{
lean_object* v___x_481_; uint8_t v_closed_482_; 
v___x_481_ = lean_st_ref_get(v___y_479_);
v_closed_482_ = lean_ctor_get_uint8(v___x_481_, sizeof(void*)*2);
if (v_closed_482_ == 0)
{
lean_object* v_values_483_; lean_object* v_consumers_484_; lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_501_; 
v_values_483_ = lean_ctor_get(v___x_481_, 0);
v_consumers_484_ = lean_ctor_get(v___x_481_, 1);
v_isSharedCheck_501_ = !lean_is_exclusive(v___x_481_);
if (v_isSharedCheck_501_ == 0)
{
v___x_486_ = v___x_481_;
v_isShared_487_ = v_isSharedCheck_501_;
goto v_resetjp_485_;
}
else
{
lean_inc(v_consumers_484_);
lean_inc(v_values_483_);
lean_dec(v___x_481_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_501_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
lean_object* v___x_488_; lean_object* v___x_489_; size_t v_sz_490_; size_t v___x_491_; lean_object* v___y_492_; uint8_t v___y_493_; 
v___x_488_ = l_Std_Queue_toArray___redArg(v_consumers_484_);
v___x_489_ = lean_box(0);
v_sz_490_ = lean_array_size(v___x_488_);
v___x_491_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(v___x_488_, v_sz_490_, v___x_491_, v___x_489_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
lean_dec_ref(v___x_488_);
if (v___y_493_ == 0)
{
lean_object* v___x_494_; uint8_t v___x_495_; lean_object* v___x_497_; 
lean_dec(v___y_492_);
v___x_494_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_495_ = 1;
if (v_isShared_487_ == 0)
{
lean_ctor_set(v___x_486_, 1, v___x_494_);
v___x_497_ = v___x_486_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v_values_483_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v___x_494_);
v___x_497_ = v_reuseFailAlloc_500_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
lean_object* v___x_498_; uint8_t v_tag_499_; 
lean_ctor_set_uint8(v___x_497_, sizeof(void*)*2, v___x_495_);
v___x_498_ = lean_st_ref_swap(v___y_479_, v___x_497_);
lean_dec(v___x_498_);
v_tag_499_ = 0;
struct lean_results_1 _res = {v___x_489_, v_tag_499_};
return _res;
}
}
else
{
lean_del_object(v___x_486_);
lean_dec_ref(v_values_483_);
struct lean_results_1 _res = {v___y_492_, v___y_493_};
return _res;
}
}
}
else
{
uint8_t v___x_502_; uint8_t v_tag_503_; lean_object* v___x_504_; 
lean_dec(v___x_481_);
v___x_502_ = 1;
v_tag_503_ = 1;
v___x_504_ = lean_box(v___x_502_);
struct lean_results_1 _res = {v___x_504_, v_tag_503_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0___boxed(lean_object* v___y_505_, lean_object* v___y_506_){
_start:
{
lean_object* v_res_507_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0(v___y_505_);
v_res_507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_507_, 0, _res.v0);
}
lean_dec(v___y_505_);
return v_res_507_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(lean_object* v_ch_509_){
_start:
{
lean_object* v___f_511_; 
v___f_511_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___closed__0));
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_ch_509_, v___f_511_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___boxed(lean_object* v_ch_514_, lean_object* v_a_515_){
_start:
{
lean_object* v_res_516_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(v_ch_514_);
v_res_516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_516_, 0, _res.v0);
}
return v_res_516_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close(lean_object* v_00_u03b1_517_, lean_object* v_ch_518_){
_start:
{
return l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(v_ch_518_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___boxed(lean_object* v_00_u03b1_522_, lean_object* v_ch_523_, lean_object* v_a_524_){
_start:
{
lean_object* v_res_525_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close(v_00_u03b1_522_, v_ch_523_);
v_res_525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_525_, 0, _res.v0);
}
return v_res_525_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0(lean_object* v_00_u03b1_526_, lean_object* v_as_527_, size_t v_sz_528_, size_t v_i_529_, lean_object* v_b_530_, lean_object* v___y_531_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(v_as_527_, v_sz_528_, v_i_529_, v_b_530_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___boxed(lean_object* v_00_u03b1_535_, lean_object* v_as_536_, lean_object* v_sz_537_, lean_object* v_i_538_, lean_object* v_b_539_, lean_object* v___y_540_, lean_object* v___y_541_){
_start:
{
size_t v_sz_boxed_542_; size_t v_i_boxed_543_; lean_object* v_res_544_; 
v_sz_boxed_542_ = lean_unbox_usize(v_sz_537_);
lean_dec(v_sz_537_);
v_i_boxed_543_ = lean_unbox_usize(v_i_538_);
lean_dec(v_i_538_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0(v_00_u03b1_535_, v_as_536_, v_sz_boxed_542_, v_i_boxed_543_, v_b_539_, v___y_540_);
v_res_544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_544_, 0, _res.v0);
}
lean_dec(v___y_540_);
lean_dec_ref(v_as_536_);
return v_res_544_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___lam__0(lean_object* v___y_545_){
_start:
{
lean_object* v___x_547_; uint8_t v_closed_548_; 
v___x_547_ = lean_st_ref_get(v___y_545_);
v_closed_548_ = lean_ctor_get_uint8(v___x_547_, sizeof(void*)*2);
lean_dec(v___x_547_);
return v_closed_548_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___lam__0___boxed(lean_object* v___y_549_, lean_object* v___y_550_){
_start:
{
uint8_t v_res_551_; lean_object* v_r_552_; 
v_res_551_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___lam__0(v___y_549_);
lean_dec(v___y_549_);
v_r_552_ = lean_box(v_res_551_);
return v_r_552_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg(lean_object* v_ch_554_){
_start:
{
lean_object* v___f_556_; lean_object* v___x_557_; 
v___f_556_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___closed__0));
v___x_557_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_554_, v___f_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___boxed(lean_object* v_ch_558_, lean_object* v_a_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg(v_ch_558_);
return v_res_560_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed(lean_object* v_00_u03b1_561_, lean_object* v_ch_562_){
_start:
{
lean_object* v___x_564_; uint8_t v___x_565_; 
v___x_564_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg(v_ch_562_);
v___x_565_ = lean_unbox(v___x_564_);
lean_dec(v___x_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___boxed(lean_object* v_00_u03b1_566_, lean_object* v_ch_567_, lean_object* v_a_568_){
_start:
{
uint8_t v_res_569_; lean_object* v_r_570_; 
v_res_569_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed(v_00_u03b1_566_, v_ch_567_);
v_r_570_ = lean_box(v_res_569_);
return v_r_570_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__0(lean_object* v_toApplicative_571_, lean_object* v_fst_572_, lean_object* v_a_573_){
_start:
{
lean_object* v_toPure_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_toPure_574_ = lean_ctor_get(v_toApplicative_571_, 1);
lean_inc(v_toPure_574_);
lean_dec_ref(v_toApplicative_571_);
v___x_575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_575_, 0, v_fst_572_);
v___x_576_ = lean_apply_2(v_toPure_574_, lean_box(0), v___x_575_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1(lean_object* v_toApplicative_577_, lean_object* v_a_578_, lean_object* v_inst_579_, lean_object* v_toBind_580_, lean_object* v_a_581_){
_start:
{
lean_object* v_values_582_; lean_object* v_consumers_583_; uint8_t v_closed_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_602_; 
v_values_582_ = lean_ctor_get(v_a_581_, 0);
v_consumers_583_ = lean_ctor_get(v_a_581_, 1);
v_closed_584_ = lean_ctor_get_uint8(v_a_581_, sizeof(void*)*2);
v_isSharedCheck_602_ = !lean_is_exclusive(v_a_581_);
if (v_isSharedCheck_602_ == 0)
{
v___x_586_ = v_a_581_;
v_isShared_587_ = v_isSharedCheck_602_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_consumers_583_);
lean_inc(v_values_582_);
lean_dec(v_a_581_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_602_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
lean_object* v___x_588_; 
v___x_588_ = l_Std_Queue_dequeue_x3f___redArg(v_values_582_);
if (!lean_is_scalar(v___x_588_))
{
lean_object* v_val_592_; lean_object* v_fst_593_; lean_object* v_snd_594_; lean_object* v___f_595_; lean_object* v___x_597_; 
v_val_592_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_val_592_);
lean_dec_ref_known(v___x_588_, 1);
v_fst_593_ = lean_ctor_get(v_val_592_, 0);
lean_inc(v_fst_593_);
v_snd_594_ = lean_ctor_get(v_val_592_, 1);
lean_inc(v_snd_594_);
lean_dec(v_val_592_);
v___f_595_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__0), 3, 2);
lean_closure_set(v___f_595_, 0, v_toApplicative_577_);
lean_closure_set(v___f_595_, 1, v_fst_593_);
if (v_isShared_587_ == 0)
{
lean_ctor_set(v___x_586_, 0, v_snd_594_);
v___x_597_ = v___x_586_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v_snd_594_);
lean_ctor_set(v_reuseFailAlloc_601_, 1, v_consumers_583_);
lean_ctor_set_uint8(v_reuseFailAlloc_601_, sizeof(void*)*2, v_closed_584_);
v___x_597_ = v_reuseFailAlloc_601_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
lean_inc(v_a_578_);
v___x_598_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_598_, 0, lean_box(0));
lean_closure_set(v___x_598_, 1, lean_box(0));
lean_closure_set(v___x_598_, 2, v_a_578_);
lean_closure_set(v___x_598_, 3, v___x_597_);
v___x_599_ = lean_apply_2(v_inst_579_, lean_box(0), v___x_598_);
v___x_600_ = lean_apply_4(v_toBind_580_, lean_box(0), lean_box(0), v___x_599_, v___f_595_);
return v___x_600_;
}
}
else
{
lean_object* v_toPure_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
lean_del_object(v___x_586_);
lean_dec_ref(v_consumers_583_);
lean_dec(v_toBind_580_);
lean_dec(v_inst_579_);
v_toPure_589_ = lean_ctor_get(v_toApplicative_577_, 1);
lean_inc(v_toPure_589_);
lean_dec_ref(v_toApplicative_577_);
v___x_590_ = lean_box(0);
v___x_591_ = lean_apply_2(v_toPure_589_, lean_box(0), v___x_590_);
return v___x_591_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1___boxed(lean_object* v_toApplicative_603_, lean_object* v_a_604_, lean_object* v_inst_605_, lean_object* v_toBind_606_, lean_object* v_a_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1(v_toApplicative_603_, v_a_604_, v_inst_605_, v_toBind_606_, v_a_607_);
lean_dec(v_a_604_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg(lean_object* v_inst_609_, lean_object* v_inst_610_, lean_object* v_a_611_){
_start:
{
lean_object* v_toApplicative_612_; lean_object* v_toBind_613_; lean_object* v___f_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; 
v_toApplicative_612_ = lean_ctor_get(v_inst_609_, 0);
lean_inc_ref(v_toApplicative_612_);
v_toBind_613_ = lean_ctor_get(v_inst_609_, 1);
lean_inc_n(v_toBind_613_, 2);
lean_dec_ref(v_inst_609_);
lean_inc(v_inst_610_);
lean_inc_n(v_a_611_, 2);
v___f_614_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_614_, 0, v_toApplicative_612_);
lean_closure_set(v___f_614_, 1, v_a_611_);
lean_closure_set(v___f_614_, 2, v_inst_610_);
lean_closure_set(v___f_614_, 3, v_toBind_613_);
v___x_615_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_615_, 0, lean_box(0));
lean_closure_set(v___x_615_, 1, lean_box(0));
lean_closure_set(v___x_615_, 2, v_a_611_);
v___x_616_ = lean_apply_2(v_inst_610_, lean_box(0), v___x_615_);
v___x_617_ = lean_apply_4(v_toBind_613_, lean_box(0), lean_box(0), v___x_616_, v___f_614_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___boxed(lean_object* v_inst_618_, lean_object* v_inst_619_, lean_object* v_a_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg(v_inst_618_, v_inst_619_, v_a_620_);
lean_dec(v_a_620_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27(lean_object* v_m_622_, lean_object* v_00_u03b1_623_, lean_object* v_inst_624_, lean_object* v_inst_625_, lean_object* v_a_626_){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg(v_inst_624_, v_inst_625_, v_a_626_);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___boxed(lean_object* v_m_628_, lean_object* v_00_u03b1_629_, lean_object* v_inst_630_, lean_object* v_inst_631_, lean_object* v_a_632_){
_start:
{
lean_object* v_res_633_; 
v_res_633_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27(v_m_628_, v_00_u03b1_629_, v_inst_630_, v_inst_631_, v_a_632_);
lean_dec(v_a_632_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg(lean_object* v_a_634_){
_start:
{
lean_object* v___x_636_; lean_object* v_values_637_; lean_object* v_consumers_638_; uint8_t v_closed_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_659_; 
v___x_636_ = lean_st_ref_get(v_a_634_);
v_values_637_ = lean_ctor_get(v___x_636_, 0);
v_consumers_638_ = lean_ctor_get(v___x_636_, 1);
v_closed_639_ = lean_ctor_get_uint8(v___x_636_, sizeof(void*)*2);
v_isSharedCheck_659_ = !lean_is_exclusive(v___x_636_);
if (v_isSharedCheck_659_ == 0)
{
v___x_641_ = v___x_636_;
v_isShared_642_ = v_isSharedCheck_659_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_consumers_638_);
lean_inc(v_values_637_);
lean_dec(v___x_636_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_659_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
lean_object* v___x_643_; 
v___x_643_ = l_Std_Queue_dequeue_x3f___redArg(v_values_637_);
if (!lean_is_scalar(v___x_643_))
{
lean_object* v_val_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_658_; 
v_val_645_ = lean_ctor_get(v___x_643_, 0);
v_isSharedCheck_658_ = !lean_is_exclusive(v___x_643_);
if (v_isSharedCheck_658_ == 0)
{
v___x_647_ = v___x_643_;
v_isShared_648_ = v_isSharedCheck_658_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_val_645_);
lean_dec(v___x_643_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_658_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v_fst_649_; lean_object* v_snd_650_; lean_object* v___x_652_; 
v_fst_649_ = lean_ctor_get(v_val_645_, 0);
lean_inc(v_fst_649_);
v_snd_650_ = lean_ctor_get(v_val_645_, 1);
lean_inc(v_snd_650_);
lean_dec(v_val_645_);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 0, v_snd_650_);
v___x_652_ = v___x_641_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v_snd_650_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v_consumers_638_);
lean_ctor_set_uint8(v_reuseFailAlloc_657_, sizeof(void*)*2, v_closed_639_);
v___x_652_ = v_reuseFailAlloc_657_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
lean_object* v___x_653_; lean_object* v___x_655_; 
v___x_653_ = lean_st_ref_swap(v_a_634_, v___x_652_);
lean_dec(v___x_653_);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 0, v_fst_649_);
v___x_655_ = v___x_647_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v_fst_649_);
v___x_655_ = v_reuseFailAlloc_656_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
return v___x_655_;
}
}
}
}
else
{
lean_object* v___x_644_; 
lean_del_object(v___x_641_);
lean_dec_ref(v_consumers_638_);
v___x_644_ = lean_box(0);
return v___x_644_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg___boxed(lean_object* v_a_660_, lean_object* v___y_661_){
_start:
{
lean_object* v_res_662_; 
v_res_662_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg(v_a_660_);
lean_dec(v_a_660_);
return v_res_662_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0(lean_object* v_00_u03b1_663_, lean_object* v_a_664_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg(v_a_664_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___boxed(lean_object* v_00_u03b1_667_, lean_object* v_a_668_, lean_object* v___y_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0(v_00_u03b1_667_, v_a_668_);
lean_dec(v_a_668_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg(lean_object* v_ch_672_){
_start:
{
lean_object* v___f_674_; lean_object* v___x_675_; 
v___f_674_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg___closed__0));
v___x_675_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_672_, v___f_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg___boxed(lean_object* v_ch_676_, lean_object* v_a_677_){
_start:
{
lean_object* v_res_678_; 
v_res_678_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg(v_ch_676_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv(lean_object* v_00_u03b1_679_, lean_object* v_ch_680_){
_start:
{
lean_object* v___x_682_; 
v___x_682_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg(v_ch_680_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___boxed(lean_object* v_00_u03b1_683_, lean_object* v_ch_684_, lean_object* v_a_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv(v_00_u03b1_683_, v_ch_684_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0(lean_object* v_val_687_, lean_object* v_x_688_){
_start:
{
if (!lean_is_scalar(v_x_688_))
{
lean_object* v_val_689_; 
v_val_689_ = lean_ctor_get(v_x_688_, 0);
lean_inc(v_val_689_);
return v_val_689_;
}
else
{
lean_inc(v_val_687_);
return v_val_687_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0___boxed(lean_object* v_val_690_, lean_object* v_x_691_){
_start:
{
lean_object* v_res_692_; 
v_res_692_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0(v_val_690_, v_x_691_);
lean_dec(v_x_691_);
lean_dec(v_val_690_);
return v_res_692_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__1(lean_object* v___y_693_){
_start:
{
lean_object* v___x_695_; 
v___x_695_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg(v___y_693_);
if (!lean_is_scalar(v___x_695_))
{
lean_object* v___x_719_; 
v___x_719_ = lean_task_pure(v___x_695_);
return v___x_719_;
}
else
{
lean_object* v___f_696_; lean_object* v___x_697_; uint8_t v_closed_698_; 
v___f_696_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_696_, 0, v___x_695_);
v___x_697_ = lean_st_ref_get(v___y_693_);
v_closed_698_ = lean_ctor_get_uint8(v___x_697_, sizeof(void*)*2);
lean_dec(v___x_697_);
if (v_closed_698_ == 0)
{
uint8_t v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v_values_702_; lean_object* v_consumers_703_; uint8_t v_closed_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_717_; 
v___x_699_ = 1;
v___x_700_ = lean_io_promise_new();
v___x_701_ = lean_st_ref_take(v___y_693_);
v_values_702_ = lean_ctor_get(v___x_701_, 0);
v_consumers_703_ = lean_ctor_get(v___x_701_, 1);
v_closed_704_ = lean_ctor_get_uint8(v___x_701_, sizeof(void*)*2);
v_isSharedCheck_717_ = !lean_is_exclusive(v___x_701_);
if (v_isSharedCheck_717_ == 0)
{
v___x_706_ = v___x_701_;
v_isShared_707_ = v_isSharedCheck_717_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_consumers_703_);
lean_inc(v_values_702_);
lean_dec(v___x_701_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_717_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_711_; 
lean_inc(v___x_700_);
v___x_708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_708_, 0, v___x_700_);
v___x_709_ = l_Std_Queue_enqueue___redArg(v___x_708_, v_consumers_703_);
if (v_isShared_707_ == 0)
{
lean_ctor_set(v___x_706_, 1, v___x_709_);
v___x_711_ = v___x_706_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v_values_702_);
lean_ctor_set(v_reuseFailAlloc_716_, 1, v___x_709_);
lean_ctor_set_uint8(v_reuseFailAlloc_716_, sizeof(void*)*2, v_closed_704_);
v___x_711_ = v_reuseFailAlloc_716_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_712_ = lean_st_ref_put(v___y_693_, v___x_711_);
v___x_713_ = lean_io_promise_result_opt(v___x_700_);
lean_dec(v___x_700_);
v___x_714_ = lean_unsigned_to_nat(0u);
v___x_715_ = lean_task_map(v___f_696_, v___x_713_, v___x_714_, v___x_699_);
return v___x_715_;
}
}
}
else
{
lean_object* v___x_718_; 
lean_dec_ref(v___f_696_);
v___x_718_ = lean_task_pure(v___x_695_);
return v___x_718_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__1___boxed(lean_object* v___y_720_, lean_object* v___y_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__1(v___y_720_);
lean_dec(v___y_720_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg(lean_object* v_ch_724_){
_start:
{
lean_object* v___f_726_; lean_object* v___x_727_; 
v___f_726_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___closed__0));
v___x_727_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_724_, v___f_726_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___boxed(lean_object* v_ch_728_, lean_object* v_a_729_){
_start:
{
lean_object* v_res_730_; 
v_res_730_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg(v_ch_728_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv(lean_object* v_00_u03b1_731_, lean_object* v_ch_732_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg(v_ch_732_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___boxed(lean_object* v_00_u03b1_735_, lean_object* v_ch_736_, lean_object* v_a_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv(v_00_u03b1_735_, v_ch_736_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0(lean_object* v_toApplicative_739_, lean_object* v_a_740_){
_start:
{
uint8_t v___y_742_; lean_object* v_values_746_; uint8_t v_closed_747_; uint8_t v___x_748_; 
v_values_746_ = lean_ctor_get(v_a_740_, 0);
v_closed_747_ = lean_ctor_get_uint8(v_a_740_, sizeof(void*)*2);
v___x_748_ = l_Std_Queue_isEmpty___redArg(v_values_746_);
if (v___x_748_ == 0)
{
uint8_t v___x_749_; 
v___x_749_ = 1;
v___y_742_ = v___x_749_;
goto v___jp_741_;
}
else
{
v___y_742_ = v_closed_747_;
goto v___jp_741_;
}
v___jp_741_:
{
lean_object* v_toPure_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v_toPure_743_ = lean_ctor_get(v_toApplicative_739_, 1);
lean_inc(v_toPure_743_);
lean_dec_ref(v_toApplicative_739_);
v___x_744_ = lean_box(v___y_742_);
v___x_745_ = lean_apply_2(v_toPure_743_, lean_box(0), v___x_744_);
return v___x_745_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_750_, lean_object* v_a_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0(v_toApplicative_750_, v_a_751_);
lean_dec_ref(v_a_751_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg(lean_object* v_inst_753_, lean_object* v_inst_754_, lean_object* v_a_755_){
_start:
{
lean_object* v_toApplicative_756_; lean_object* v_toBind_757_; lean_object* v___f_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v_toApplicative_756_ = lean_ctor_get(v_inst_753_, 0);
lean_inc_ref(v_toApplicative_756_);
v_toBind_757_ = lean_ctor_get(v_inst_753_, 1);
lean_inc(v_toBind_757_);
lean_dec_ref(v_inst_753_);
v___f_758_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_758_, 0, v_toApplicative_756_);
lean_inc(v_a_755_);
v___x_759_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_759_, 0, lean_box(0));
lean_closure_set(v___x_759_, 1, lean_box(0));
lean_closure_set(v___x_759_, 2, v_a_755_);
v___x_760_ = lean_apply_2(v_inst_754_, lean_box(0), v___x_759_);
v___x_761_ = lean_apply_4(v_toBind_757_, lean_box(0), lean_box(0), v___x_760_, v___f_758_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___boxed(lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_a_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg(v_inst_762_, v_inst_763_, v_a_764_);
lean_dec(v_a_764_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27(lean_object* v_m_766_, lean_object* v_00_u03b1_767_, lean_object* v_inst_768_, lean_object* v_inst_769_, lean_object* v_a_770_){
_start:
{
lean_object* v_toApplicative_771_; lean_object* v_toBind_772_; lean_object* v___f_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; 
v_toApplicative_771_ = lean_ctor_get(v_inst_768_, 0);
lean_inc_ref(v_toApplicative_771_);
v_toBind_772_ = lean_ctor_get(v_inst_768_, 1);
lean_inc(v_toBind_772_);
lean_dec_ref(v_inst_768_);
v___f_773_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_773_, 0, v_toApplicative_771_);
lean_inc(v_a_770_);
v___x_774_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_774_, 0, lean_box(0));
lean_closure_set(v___x_774_, 1, lean_box(0));
lean_closure_set(v___x_774_, 2, v_a_770_);
v___x_775_ = lean_apply_2(v_inst_769_, lean_box(0), v___x_774_);
v___x_776_ = lean_apply_4(v_toBind_772_, lean_box(0), lean_box(0), v___x_775_, v___f_773_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___boxed(lean_object* v_m_777_, lean_object* v_00_u03b1_778_, lean_object* v_inst_779_, lean_object* v_inst_780_, lean_object* v_a_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27(v_m_777_, v_00_u03b1_778_, v_inst_779_, v_inst_780_, v_a_781_);
lean_dec(v_a_781_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0(lean_object* v_fst_783_, lean_object* v_x_784_){
_start:
{
if (lean_ptr_tag(v_x_784_) == 0)
{
lean_object* v_a_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_794_; 
lean_dec(v_fst_783_);
v_a_786_ = lean_ctor_get(v_x_784_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v_x_784_);
if (v_isSharedCheck_794_ == 0)
{
v___x_788_ = v_x_784_;
v_isShared_789_ = v_isSharedCheck_794_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_a_786_);
lean_dec(v_x_784_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_794_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_791_; 
if (v_isShared_789_ == 0)
{
v___x_791_ = v___x_788_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_a_786_);
v___x_791_ = v_reuseFailAlloc_793_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
lean_object* v___x_792_; 
v___x_792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_792_, 0, v___x_791_);
return v___x_792_;
}
}
}
else
{
lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_803_; 
v_isSharedCheck_803_ = !lean_is_exclusive(v_x_784_);
if (v_isSharedCheck_803_ == 0)
{
lean_object* v_unused_804_; 
v_unused_804_ = lean_ctor_get(v_x_784_, 0);
lean_dec(v_unused_804_);
v___x_796_ = v_x_784_;
v_isShared_797_ = v_isSharedCheck_803_;
goto v_resetjp_795_;
}
else
{
lean_dec(v_x_784_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_803_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___x_798_; lean_object* v___x_800_; 
v___x_798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_798_, 0, v_fst_783_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 0, v___x_798_);
v___x_800_ = v___x_796_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_798_);
v___x_800_ = v_reuseFailAlloc_802_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
lean_object* v___x_801_; 
v___x_801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_801_, 0, v___x_800_);
return v___x_801_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0___boxed(lean_object* v_fst_805_, lean_object* v_x_806_, lean_object* v___y_807_){
_start:
{
lean_object* v_res_808_; 
v_res_808_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0(v_fst_805_, v_x_806_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1(lean_object* v_a_817_, lean_object* v_x_818_){
_start:
{
if (lean_ptr_tag(v_x_818_) == 0)
{
lean_object* v_a_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_828_; 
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
lean_object* v_a_829_; lean_object* v_values_830_; lean_object* v_consumers_831_; uint8_t v_closed_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_850_; 
v_a_829_ = lean_ctor_get(v_x_818_, 0);
lean_inc(v_a_829_);
lean_dec_ref_known(v_x_818_, 1);
v_values_830_ = lean_ctor_get(v_a_829_, 0);
v_consumers_831_ = lean_ctor_get(v_a_829_, 1);
v_closed_832_ = lean_ctor_get_uint8(v_a_829_, sizeof(void*)*2);
v_isSharedCheck_850_ = !lean_is_exclusive(v_a_829_);
if (v_isSharedCheck_850_ == 0)
{
v___x_834_ = v_a_829_;
v_isShared_835_ = v_isSharedCheck_850_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_consumers_831_);
lean_inc(v_values_830_);
lean_dec(v_a_829_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_850_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v___x_836_; 
v___x_836_ = l_Std_Queue_dequeue_x3f___redArg(v_values_830_);
if (!lean_is_scalar(v___x_836_))
{
lean_object* v_val_838_; lean_object* v_fst_839_; lean_object* v_snd_840_; lean_object* v___f_841_; lean_object* v___x_843_; 
v_val_838_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_val_838_);
lean_dec_ref_known(v___x_836_, 1);
v_fst_839_ = lean_ctor_get(v_val_838_, 0);
lean_inc(v_fst_839_);
v_snd_840_ = lean_ctor_get(v_val_838_, 1);
lean_inc(v_snd_840_);
lean_dec(v_val_838_);
v___f_841_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_841_, 0, v_fst_839_);
if (v_isShared_835_ == 0)
{
lean_ctor_set(v___x_834_, 0, v_snd_840_);
v___x_843_ = v___x_834_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v_snd_840_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_consumers_831_);
lean_ctor_set_uint8(v_reuseFailAlloc_849_, sizeof(void*)*2, v_closed_832_);
v___x_843_ = v_reuseFailAlloc_849_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
lean_object* v___x_844_; uint8_t v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_844_ = lean_unsigned_to_nat(0u);
v___x_845_ = 0;
v___x_846_ = lean_st_ref_swap(v_a_817_, v___x_843_);
lean_dec(v___x_846_);
v___x_847_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
v___x_848_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_844_, v___x_845_, v___x_847_, v___f_841_);
return v___x_848_;
}
}
else
{
lean_object* v___x_837_; 
lean_del_object(v___x_834_);
lean_dec_ref(v_consumers_831_);
v___x_837_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__1));
return v___x_837_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___boxed(lean_object* v_a_851_, lean_object* v_x_852_, lean_object* v___y_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1(v_a_851_, v_x_852_);
lean_dec(v_a_851_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(lean_object* v_a_855_){
_start:
{
lean_object* v___f_857_; lean_object* v___x_858_; uint8_t v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
lean_inc(v_a_855_);
v___f_857_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_857_, 0, v_a_855_);
v___x_858_ = lean_unsigned_to_nat(0u);
v___x_859_ = 0;
v___x_860_ = lean_st_ref_get(v_a_855_);
v___x_861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_861_, 0, v___x_860_);
v___x_862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
v___x_863_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_858_, v___x_859_, v___x_862_, v___f_857_);
return v___x_863_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___boxed(lean_object* v_a_864_, lean_object* v___y_865_){
_start:
{
lean_object* v_res_866_; 
v_res_866_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(v_a_864_);
lean_dec(v_a_864_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0(lean_object* v_00_u03b1_867_, lean_object* v_a_868_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(v_a_868_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_871_, lean_object* v_a_872_, lean_object* v___y_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0(v_00_u03b1_871_, v_a_872_);
lean_dec(v_a_872_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0(lean_object* v_promise_875_, lean_object* v_x_876_){
_start:
{
if (lean_ptr_tag(v_x_876_) == 0)
{
lean_object* v_a_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_886_; 
v_a_878_ = lean_ctor_get(v_x_876_, 0);
v_isSharedCheck_886_ = !lean_is_exclusive(v_x_876_);
if (v_isSharedCheck_886_ == 0)
{
v___x_880_ = v_x_876_;
v_isShared_881_ = v_isSharedCheck_886_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_a_878_);
lean_dec(v_x_876_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_886_;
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
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v_a_878_);
v___x_883_ = v_reuseFailAlloc_885_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
lean_object* v___x_884_; 
v___x_884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_884_, 0, v___x_883_);
return v___x_884_;
}
}
}
else
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_887_ = lean_io_promise_resolve(v_x_876_, v_promise_875_);
v___x_888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
v___x_889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
return v___x_889_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0___boxed(lean_object* v_promise_890_, lean_object* v_x_891_, lean_object* v___y_892_){
_start:
{
lean_object* v_res_893_; 
v_res_893_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0(v_promise_890_, v_x_891_);
lean_dec(v_promise_890_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1(lean_object* v_lose_894_, lean_object* v___y_895_, lean_object* v___f_896_, lean_object* v_x_897_){
_start:
{
if (lean_ptr_tag(v_x_897_) == 0)
{
lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_907_; 
lean_dec_ref(v___f_896_);
lean_dec_ref(v_lose_894_);
v_a_899_ = lean_ctor_get(v_x_897_, 0);
v_isSharedCheck_907_ = !lean_is_exclusive(v_x_897_);
if (v_isSharedCheck_907_ == 0)
{
v___x_901_ = v_x_897_;
v_isShared_902_ = v_isSharedCheck_907_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_dec(v_x_897_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_907_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_904_; 
if (v_isShared_902_ == 0)
{
v___x_904_ = v___x_901_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_906_; 
v_reuseFailAlloc_906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_906_, 0, v_a_899_);
v___x_904_ = v_reuseFailAlloc_906_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
lean_object* v___x_905_; 
v___x_905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
return v___x_905_;
}
}
}
else
{
lean_object* v_a_908_; uint8_t v___x_909_; 
v_a_908_ = lean_ctor_get(v_x_897_, 0);
lean_inc(v_a_908_);
lean_dec_ref_known(v_x_897_, 1);
v___x_909_ = lean_unbox(v_a_908_);
lean_dec(v_a_908_);
if (v___x_909_ == 0)
{
lean_object* v___x_910_; 
lean_dec_ref(v___f_896_);
lean_inc(v___y_895_);
v___x_910_ = lean_apply_2(v_lose_894_, v___y_895_, lean_box(0));
return v___x_910_;
}
else
{
lean_object* v___x_911_; uint8_t v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; 
lean_dec_ref(v_lose_894_);
v___x_911_ = lean_unsigned_to_nat(0u);
v___x_912_ = 0;
v___x_913_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(v___y_895_);
v___x_914_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_911_, v___x_912_, v___x_913_, v___f_896_);
return v___x_914_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1___boxed(lean_object* v_lose_915_, lean_object* v___y_916_, lean_object* v___f_917_, lean_object* v_x_918_, lean_object* v___y_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1(v_lose_915_, v___y_916_, v___f_917_, v_x_918_);
lean_dec(v___y_916_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg(lean_object* v_w_921_, lean_object* v_lose_922_, lean_object* v___y_923_){
_start:
{
lean_object* v_finished_925_; lean_object* v_promise_926_; lean_object* v___f_927_; lean_object* v___f_928_; lean_object* v___x_929_; uint8_t v___x_930_; lean_object* v___x_931_; uint8_t v___y_933_; uint8_t v___x_941_; 
v_finished_925_ = lean_ctor_get(v_w_921_, 0);
lean_inc(v_finished_925_);
v_promise_926_ = lean_ctor_get(v_w_921_, 1);
lean_inc(v_promise_926_);
lean_dec_ref(v_w_921_);
v___f_927_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_927_, 0, v_promise_926_);
lean_inc(v___y_923_);
v___f_928_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_928_, 0, v_lose_922_);
lean_closure_set(v___f_928_, 1, v___y_923_);
lean_closure_set(v___f_928_, 2, v___f_927_);
v___x_929_ = lean_unsigned_to_nat(0u);
v___x_930_ = 0;
v___x_931_ = lean_st_ref_take(v_finished_925_);
v___x_941_ = lean_unbox(v___x_931_);
lean_dec(v___x_931_);
if (v___x_941_ == 0)
{
uint8_t v___x_942_; 
v___x_942_ = 1;
v___y_933_ = v___x_942_;
goto v___jp_932_;
}
else
{
v___y_933_ = v___x_930_;
goto v___jp_932_;
}
v___jp_932_:
{
uint8_t v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_934_ = 1;
v___x_935_ = lean_box(v___x_934_);
v___x_936_ = lean_st_ref_put(v_finished_925_, v___x_935_);
lean_dec(v_finished_925_);
v___x_937_ = lean_box(v___y_933_);
v___x_938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
v___x_939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_939_, 0, v___x_938_);
v___x_940_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_929_, v___x_930_, v___x_939_, v___f_928_);
return v___x_940_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___boxed(lean_object* v_w_943_, lean_object* v_lose_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg(v_w_943_, v_lose_944_, v___y_945_);
lean_dec(v___y_945_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1(lean_object* v_00_u03b1_948_, lean_object* v_w_949_, lean_object* v_lose_950_, lean_object* v___y_951_){
_start:
{
lean_object* v___x_953_; 
v___x_953_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg(v_w_949_, v_lose_950_, v___y_951_);
return v___x_953_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___boxed(lean_object* v_00_u03b1_954_, lean_object* v_w_955_, lean_object* v_lose_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
lean_object* v_res_959_; 
v_res_959_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1(v_00_u03b1_954_, v_w_955_, v_lose_956_, v___y_957_);
lean_dec(v___y_957_);
return v_res_959_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__0(lean_object* v___y_960_){
_start:
{
if (lean_ptr_tag(v___y_960_) == 0)
{
lean_object* v_a_961_; uint8_t v_tag_962_; 
v_a_961_ = lean_ctor_get(v___y_960_, 0);
v_tag_962_ = 0;
lean_inc(v_a_961_);
struct lean_results_1 _res = {v_a_961_, v_tag_962_};
return _res;
}
else
{
lean_object* v_a_963_; lean_object* v_fst_964_; uint8_t v_tag_965_; 
v_a_963_ = lean_ctor_get(v___y_960_, 0);
v_fst_964_ = lean_ctor_get(v_a_963_, 0);
v_tag_965_ = 1;
lean_inc(v_fst_964_);
struct lean_results_1 _res = {v_fst_964_, v_tag_965_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__0___boxed(lean_object* v___y_966_){
_start:
{
lean_object* v_res_967_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__0(v___y_966_);
v_res_967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_967_, 0, _res.v0);
}
lean_dec_ref(v___y_966_);
return v_res_967_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1(lean_object* v_mutex_968_, lean_object* v_x_969_){
_start:
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_971_ = lean_io_basemutex_unlock(v_mutex_968_);
v___x_972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_972_, 0, v___x_971_);
v___x_973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1___boxed(lean_object* v_mutex_974_, lean_object* v_x_975_, lean_object* v___y_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1(v_mutex_974_, v_x_975_);
lean_dec(v_x_975_);
lean_dec(v_mutex_974_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2(lean_object* v_k_978_, lean_object* v_ref_979_, lean_object* v_x_980_){
_start:
{
if (lean_ptr_tag(v_x_980_) == 0)
{
lean_object* v_a_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_990_; 
lean_dec(v_ref_979_);
lean_dec_ref(v_k_978_);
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
lean_object* v___x_991_; 
lean_dec_ref_known(v_x_980_, 1);
v___x_991_ = lean_apply_2(v_k_978_, v_ref_979_, lean_box(0));
return v___x_991_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2___boxed(lean_object* v_k_992_, lean_object* v_ref_993_, lean_object* v_x_994_, lean_object* v___y_995_){
_start:
{
lean_object* v_res_996_; 
v_res_996_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2(v_k_992_, v_ref_993_, v_x_994_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3(lean_object* v_mutex_997_, lean_object* v___f_998_){
_start:
{
lean_object* v___x_1000_; uint8_t v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1000_ = lean_unsigned_to_nat(0u);
v___x_1001_ = 0;
v___x_1002_ = lean_io_basemutex_lock(v_mutex_997_);
v___x_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1002_);
v___x_1004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1003_);
v___x_1005_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1000_, v___x_1001_, v___x_1004_, v___f_998_);
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3___boxed(lean_object* v_mutex_1006_, lean_object* v___f_1007_, lean_object* v___y_1008_){
_start:
{
lean_object* v_res_1009_; 
v_res_1009_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3(v_mutex_1006_, v___f_1007_);
lean_dec(v_mutex_1006_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(lean_object* v_mutex_1011_, lean_object* v_k_1012_){
_start:
{
lean_object* v_ref_1014_; lean_object* v_mutex_1015_; lean_object* v___f_1016_; lean_object* v___f_1017_; lean_object* v___f_1018_; lean_object* v___f_1019_; lean_object* v___x_1020_; uint8_t v___x_1021_; lean_object* v___x_1022_; lean_object* v___y_1024_; 
v_ref_1014_ = lean_ctor_get(v_mutex_1011_, 0);
lean_inc(v_ref_1014_);
v_mutex_1015_ = lean_ctor_get(v_mutex_1011_, 1);
lean_inc_n(v_mutex_1015_, 2);
lean_dec_ref(v_mutex_1011_);
v___f_1016_ = ((lean_object*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___closed__0));
v___f_1017_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1017_, 0, v_mutex_1015_);
v___f_1018_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1018_, 0, v_k_1012_);
lean_closure_set(v___f_1018_, 1, v_ref_1014_);
v___f_1019_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_1019_, 0, v_mutex_1015_);
lean_closure_set(v___f_1019_, 1, v___f_1018_);
v___x_1020_ = lean_unsigned_to_nat(0u);
v___x_1021_ = 0;
v___x_1022_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_1019_, v___f_1017_, v___x_1020_, v___x_1021_);
if (lean_ptr_tag(v___x_1022_) == 0)
{
lean_object* v_a_1026_; 
v_a_1026_ = lean_ctor_get(v___x_1022_, 0);
lean_inc(v_a_1026_);
lean_dec_ref_known(v___x_1022_, 1);
if (lean_obj_tag(v_a_1026_) == 0)
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1034_; 
v_a_1027_ = lean_ctor_get(v_a_1026_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v_a_1026_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1029_ = v_a_1026_;
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v_a_1026_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1032_; 
if (v_isShared_1030_ == 0)
{
v___x_1032_ = v___x_1029_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_a_1027_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
v___y_1024_ = v___x_1032_;
goto v___jp_1023_;
}
}
}
else
{
lean_object* v_a_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1043_; 
v_a_1035_ = lean_ctor_get(v_a_1026_, 0);
v_isSharedCheck_1043_ = !lean_is_exclusive(v_a_1026_);
if (v_isSharedCheck_1043_ == 0)
{
v___x_1037_ = v_a_1026_;
v_isShared_1038_ = v_isSharedCheck_1043_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_a_1035_);
lean_dec(v_a_1026_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1043_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v_fst_1039_; lean_object* v___x_1041_; 
v_fst_1039_ = lean_ctor_get(v_a_1035_, 0);
lean_inc(v_fst_1039_);
lean_dec(v_a_1035_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 0, v_fst_1039_);
v___x_1041_ = v___x_1037_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v_fst_1039_);
v___x_1041_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
v___y_1024_ = v___x_1041_;
goto v___jp_1023_;
}
}
}
}
else
{
lean_object* v_a_1044_; lean_object* v___x_1046_; uint8_t v_isShared_1047_; uint8_t v_isSharedCheck_1052_; 
v_a_1044_ = lean_ctor_get(v___x_1022_, 0);
v_isSharedCheck_1052_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1052_ == 0)
{
v___x_1046_ = v___x_1022_;
v_isShared_1047_ = v_isSharedCheck_1052_;
goto v_resetjp_1045_;
}
else
{
lean_inc(v_a_1044_);
lean_dec(v___x_1022_);
v___x_1046_ = lean_box(0);
v_isShared_1047_ = v_isSharedCheck_1052_;
goto v_resetjp_1045_;
}
v_resetjp_1045_:
{
lean_object* v___x_1048_; lean_object* v___x_1050_; 
v___x_1048_ = lean_task_map(v___f_1016_, v_a_1044_, v___x_1020_, v___x_1021_);
if (v_isShared_1047_ == 0)
{
lean_ctor_set(v___x_1046_, 0, v___x_1048_);
v___x_1050_ = v___x_1046_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v___x_1048_);
v___x_1050_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
return v___x_1050_;
}
}
}
v___jp_1023_:
{
lean_object* v___x_1025_; 
v___x_1025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1025_, 0, v___y_1024_);
return v___x_1025_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___boxed(lean_object* v_mutex_1053_, lean_object* v_k_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v_res_1056_; 
v_res_1056_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(v_mutex_1053_, v_k_1054_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2(lean_object* v_00_u03b1_1057_, lean_object* v_00_u03b2_1058_, lean_object* v_mutex_1059_, lean_object* v_k_1060_){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(v_mutex_1059_, v_k_1060_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed(lean_object* v_00_u03b1_1063_, lean_object* v_00_u03b2_1064_, lean_object* v_mutex_1065_, lean_object* v_k_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2(v_00_u03b1_1063_, v_00_u03b2_1064_, v_mutex_1065_, v_k_1066_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__0(lean_object* v_x_1069_){
_start:
{
if (lean_ptr_tag(v_x_1069_) == 0)
{
lean_object* v_a_1071_; lean_object* v___x_1073_; uint8_t v_isShared_1074_; uint8_t v_isSharedCheck_1079_; 
v_a_1071_ = lean_ctor_get(v_x_1069_, 0);
v_isSharedCheck_1079_ = !lean_is_exclusive(v_x_1069_);
if (v_isSharedCheck_1079_ == 0)
{
v___x_1073_ = v_x_1069_;
v_isShared_1074_ = v_isSharedCheck_1079_;
goto v_resetjp_1072_;
}
else
{
lean_inc(v_a_1071_);
lean_dec(v_x_1069_);
v___x_1073_ = lean_box(0);
v_isShared_1074_ = v_isSharedCheck_1079_;
goto v_resetjp_1072_;
}
v_resetjp_1072_:
{
lean_object* v___x_1076_; 
if (v_isShared_1074_ == 0)
{
v___x_1076_ = v___x_1073_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v_a_1071_);
v___x_1076_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
lean_object* v___x_1077_; 
v___x_1077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
return v___x_1077_;
}
}
}
else
{
lean_object* v_a_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1089_; 
v_a_1080_ = lean_ctor_get(v_x_1069_, 0);
v_isSharedCheck_1089_ = !lean_is_exclusive(v_x_1069_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_1082_ = v_x_1069_;
v_isShared_1083_ = v_isSharedCheck_1089_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_a_1080_);
lean_dec(v_x_1069_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1089_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1084_; lean_object* v___x_1086_; 
v___x_1084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1084_, 0, v_a_1080_);
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 0, v___x_1084_);
v___x_1086_ = v___x_1082_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v___x_1084_);
v___x_1086_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
lean_object* v___x_1087_; 
v___x_1087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1086_);
return v___x_1087_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__0___boxed(lean_object* v_x_1090_, lean_object* v___y_1091_){
_start:
{
lean_object* v_res_1092_; 
v_res_1092_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__0(v_x_1090_);
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__1(lean_object* v_x_1093_){
_start:
{
uint8_t v___y_1096_; 
if (lean_ptr_tag(v_x_1093_) == 0)
{
lean_object* v_a_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1108_; 
v_a_1100_ = lean_ctor_get(v_x_1093_, 0);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_x_1093_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1102_ = v_x_1093_;
v_isShared_1103_ = v_isSharedCheck_1108_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_a_1100_);
lean_dec(v_x_1093_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1108_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
lean_object* v___x_1105_; 
if (v_isShared_1103_ == 0)
{
v___x_1105_ = v___x_1102_;
goto v_reusejp_1104_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v_a_1100_);
v___x_1105_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1104_;
}
v_reusejp_1104_:
{
lean_object* v___x_1106_; 
v___x_1106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1105_);
return v___x_1106_;
}
}
}
else
{
lean_object* v_a_1109_; lean_object* v_values_1110_; uint8_t v_closed_1111_; uint8_t v___x_1112_; 
v_a_1109_ = lean_ctor_get(v_x_1093_, 0);
lean_inc(v_a_1109_);
lean_dec_ref_known(v_x_1093_, 1);
v_values_1110_ = lean_ctor_get(v_a_1109_, 0);
lean_inc_ref(v_values_1110_);
v_closed_1111_ = lean_ctor_get_uint8(v_a_1109_, sizeof(void*)*2);
lean_dec(v_a_1109_);
v___x_1112_ = l_Std_Queue_isEmpty___redArg(v_values_1110_);
lean_dec_ref(v_values_1110_);
if (v___x_1112_ == 0)
{
uint8_t v___x_1113_; 
v___x_1113_ = 1;
v___y_1096_ = v___x_1113_;
goto v___jp_1095_;
}
else
{
v___y_1096_ = v_closed_1111_;
goto v___jp_1095_;
}
}
v___jp_1095_:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1097_ = lean_box(v___y_1096_);
v___x_1098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
v___x_1099_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
return v___x_1099_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__1___boxed(lean_object* v_x_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v_res_1116_; 
v_res_1116_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__1(v_x_1114_);
return v_res_1116_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__2(lean_object* v___x_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; 
v___x_1120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1117_);
v___x_1121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1121_, 0, v___x_1120_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__2___boxed(lean_object* v___x_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_){
_start:
{
lean_object* v_res_1125_; 
v_res_1125_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__2(v___x_1122_, v___y_1123_);
lean_dec(v___y_1123_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3(lean_object* v___y_1128_, lean_object* v_waiter_1129_, lean_object* v_x_1130_){
_start:
{
if (lean_ptr_tag(v_x_1130_) == 0)
{
lean_object* v_a_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1140_; 
lean_dec_ref(v_waiter_1129_);
v_a_1132_ = lean_ctor_get(v_x_1130_, 0);
v_isSharedCheck_1140_ = !lean_is_exclusive(v_x_1130_);
if (v_isSharedCheck_1140_ == 0)
{
v___x_1134_ = v_x_1130_;
v_isShared_1135_ = v_isSharedCheck_1140_;
goto v_resetjp_1133_;
}
else
{
lean_inc(v_a_1132_);
lean_dec(v_x_1130_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1140_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
lean_object* v___x_1137_; 
if (v_isShared_1135_ == 0)
{
v___x_1137_ = v___x_1134_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v_a_1132_);
v___x_1137_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
lean_object* v___x_1138_; 
v___x_1138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
return v___x_1138_;
}
}
}
else
{
lean_object* v_a_1141_; uint8_t v___x_1142_; 
v_a_1141_ = lean_ctor_get(v_x_1130_, 0);
lean_inc(v_a_1141_);
lean_dec_ref_known(v_x_1130_, 1);
v___x_1142_ = lean_unbox(v_a_1141_);
lean_dec(v_a_1141_);
if (v___x_1142_ == 0)
{
lean_object* v___x_1143_; lean_object* v_values_1144_; lean_object* v_consumers_1145_; uint8_t v_closed_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1157_; 
v___x_1143_ = lean_st_ref_take(v___y_1128_);
v_values_1144_ = lean_ctor_get(v___x_1143_, 0);
v_consumers_1145_ = lean_ctor_get(v___x_1143_, 1);
v_closed_1146_ = lean_ctor_get_uint8(v___x_1143_, sizeof(void*)*2);
v_isSharedCheck_1157_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1157_ == 0)
{
v___x_1148_ = v___x_1143_;
v_isShared_1149_ = v_isSharedCheck_1157_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_consumers_1145_);
lean_inc(v_values_1144_);
lean_dec(v___x_1143_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1157_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1153_; 
v___x_1150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1150_, 0, v_waiter_1129_);
v___x_1151_ = l_Std_Queue_enqueue___redArg(v___x_1150_, v_consumers_1145_);
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 1, v___x_1151_);
v___x_1153_ = v___x_1148_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1156_; 
v_reuseFailAlloc_1156_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1156_, 0, v_values_1144_);
lean_ctor_set(v_reuseFailAlloc_1156_, 1, v___x_1151_);
lean_ctor_set_uint8(v_reuseFailAlloc_1156_, sizeof(void*)*2, v_closed_1146_);
v___x_1153_ = v_reuseFailAlloc_1156_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1154_ = lean_st_ref_put(v___y_1128_, v___x_1153_);
v___x_1155_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_1155_;
}
}
}
else
{
lean_object* v_lose_1158_; lean_object* v___x_1159_; 
v_lose_1158_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___closed__0));
v___x_1159_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg(v_waiter_1129_, v_lose_1158_, v___y_1128_);
return v___x_1159_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___boxed(lean_object* v___y_1160_, lean_object* v_waiter_1161_, lean_object* v_x_1162_, lean_object* v___y_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3(v___y_1160_, v_waiter_1161_, v_x_1162_);
lean_dec(v___y_1160_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4(lean_object* v_waiter_1165_, lean_object* v___f_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v___f_1169_; lean_object* v___x_1170_; uint8_t v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
lean_inc(v___y_1167_);
v___f_1169_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1169_, 0, v___y_1167_);
lean_closure_set(v___f_1169_, 1, v_waiter_1165_);
v___x_1170_ = lean_unsigned_to_nat(0u);
v___x_1171_ = 0;
v___x_1172_ = lean_st_ref_get(v___y_1167_);
v___x_1173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1173_, 0, v___x_1172_);
v___x_1174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1173_);
v___x_1175_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1170_, v___x_1171_, v___x_1174_, v___f_1166_);
v___x_1176_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1170_, v___x_1171_, v___x_1175_, v___f_1169_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4___boxed(lean_object* v_waiter_1177_, lean_object* v___f_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_){
_start:
{
lean_object* v_res_1181_; 
v_res_1181_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4(v_waiter_1177_, v___f_1178_, v___y_1179_);
lean_dec(v___y_1179_);
return v_res_1181_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5(lean_object* v___f_1182_, lean_object* v_ch_1183_, lean_object* v_waiter_1184_){
_start:
{
lean_object* v___f_1186_; lean_object* v___x_1187_; 
v___f_1186_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_1186_, 0, v_waiter_1184_);
lean_closure_set(v___f_1186_, 1, v___f_1182_);
v___x_1187_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(v_ch_1183_, v___f_1186_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5___boxed(lean_object* v___f_1188_, lean_object* v_ch_1189_, lean_object* v_waiter_1190_, lean_object* v___y_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5(v___f_1188_, v_ch_1189_, v_waiter_1190_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7(lean_object* v___y_1197_, lean_object* v___f_1198_, lean_object* v_x_1199_){
_start:
{
if (lean_ptr_tag(v_x_1199_) == 0)
{
lean_object* v_a_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1209_; 
lean_dec_ref(v___f_1198_);
v_a_1201_ = lean_ctor_get(v_x_1199_, 0);
v_isSharedCheck_1209_ = !lean_is_exclusive(v_x_1199_);
if (v_isSharedCheck_1209_ == 0)
{
v___x_1203_ = v_x_1199_;
v_isShared_1204_ = v_isSharedCheck_1209_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_a_1201_);
lean_dec(v_x_1199_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1209_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___x_1206_; 
if (v_isShared_1204_ == 0)
{
v___x_1206_ = v___x_1203_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v_a_1201_);
v___x_1206_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1207_; 
v___x_1207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1206_);
return v___x_1207_;
}
}
}
else
{
lean_object* v_a_1210_; uint8_t v___x_1211_; 
v_a_1210_ = lean_ctor_get(v_x_1199_, 0);
lean_inc(v_a_1210_);
lean_dec_ref_known(v_x_1199_, 1);
v___x_1211_ = lean_unbox(v_a_1210_);
lean_dec(v_a_1210_);
if (v___x_1211_ == 0)
{
lean_object* v___x_1212_; 
lean_dec_ref(v___f_1198_);
v___x_1212_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__1));
return v___x_1212_;
}
else
{
lean_object* v___x_1213_; uint8_t v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___x_1213_ = lean_unsigned_to_nat(0u);
v___x_1214_ = 0;
v___x_1215_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(v___y_1197_);
v___x_1216_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1213_, v___x_1214_, v___x_1215_, v___f_1198_);
return v___x_1216_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___boxed(lean_object* v___y_1217_, lean_object* v___f_1218_, lean_object* v_x_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_res_1221_; 
v_res_1221_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7(v___y_1217_, v___f_1218_, v_x_1219_);
lean_dec(v___y_1217_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__6(lean_object* v___f_1222_, lean_object* v___f_1223_, lean_object* v___y_1224_){
_start:
{
lean_object* v___f_1226_; lean_object* v___x_1227_; uint8_t v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
lean_inc(v___y_1224_);
v___f_1226_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_1226_, 0, v___y_1224_);
lean_closure_set(v___f_1226_, 1, v___f_1222_);
v___x_1227_ = lean_unsigned_to_nat(0u);
v___x_1228_ = 0;
v___x_1229_ = lean_st_ref_get(v___y_1224_);
v___x_1230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1230_, 0, v___x_1229_);
v___x_1231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
v___x_1232_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1227_, v___x_1228_, v___x_1231_, v___f_1223_);
v___x_1233_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1227_, v___x_1228_, v___x_1232_, v___f_1226_);
return v___x_1233_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__6___boxed(lean_object* v___f_1234_, lean_object* v___f_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
lean_object* v_res_1238_; 
v_res_1238_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__6(v___f_1234_, v___f_1235_, v___y_1236_);
lean_dec(v___y_1236_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8(lean_object* v_values_1239_, uint8_t v_closed_1240_, lean_object* v___y_1241_, lean_object* v_x_1242_){
_start:
{
if (lean_ptr_tag(v_x_1242_) == 0)
{
lean_object* v_a_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1252_; 
lean_dec_ref(v_values_1239_);
v_a_1244_ = lean_ctor_get(v_x_1242_, 0);
v_isSharedCheck_1252_ = !lean_is_exclusive(v_x_1242_);
if (v_isSharedCheck_1252_ == 0)
{
v___x_1246_ = v_x_1242_;
v_isShared_1247_ = v_isSharedCheck_1252_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_a_1244_);
lean_dec(v_x_1242_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1252_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1249_; 
if (v_isShared_1247_ == 0)
{
v___x_1249_ = v___x_1246_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v_a_1244_);
v___x_1249_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
lean_object* v___x_1250_; 
v___x_1250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1249_);
return v___x_1250_;
}
}
}
else
{
lean_object* v_a_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v_a_1253_ = lean_ctor_get(v_x_1242_, 0);
lean_inc(v_a_1253_);
lean_dec_ref_known(v_x_1242_, 1);
v___x_1254_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1254_, 0, v_values_1239_);
lean_ctor_set(v___x_1254_, 1, v_a_1253_);
lean_ctor_set_uint8(v___x_1254_, sizeof(void*)*2, v_closed_1240_);
v___x_1255_ = lean_st_ref_swap(v___y_1241_, v___x_1254_);
lean_dec(v___x_1255_);
v___x_1256_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_1256_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8___boxed(lean_object* v_values_1257_, lean_object* v_closed_1258_, lean_object* v___y_1259_, lean_object* v_x_1260_, lean_object* v___y_1261_){
_start:
{
uint8_t v_closed_boxed_1262_; lean_object* v_res_1263_; 
v_closed_boxed_1262_ = lean_unbox(v_closed_1258_);
v_res_1263_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8(v_values_1257_, v_closed_boxed_1262_, v___y_1259_, v_x_1260_);
lean_dec(v___y_1259_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__0(lean_object* v_x_1264_){
_start:
{
if (lean_ptr_tag(v_x_1264_) == 0)
{
lean_object* v___x_1266_; 
v___x_1266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1266_, 0, v_x_1264_);
return v___x_1266_;
}
else
{
lean_object* v_a_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1276_; 
v_a_1267_ = lean_ctor_get(v_x_1264_, 0);
v_isSharedCheck_1276_ = !lean_is_exclusive(v_x_1264_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1269_ = v_x_1264_;
v_isShared_1270_ = v_isSharedCheck_1276_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_a_1267_);
lean_dec(v_x_1264_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1276_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1271_; lean_object* v___x_1273_; 
v___x_1271_ = l_List_reverse___redArg(v_a_1267_);
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 0, v___x_1271_);
v___x_1273_ = v___x_1269_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v___x_1271_);
v___x_1273_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
lean_object* v___x_1274_; 
v___x_1274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
return v___x_1274_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__0___boxed(lean_object* v_x_1277_, lean_object* v___y_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__0(v_x_1277_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2(lean_object* v_a_1280_, lean_object* v___x_1281_, lean_object* v_x_1282_){
_start:
{
if (lean_ptr_tag(v_x_1282_) == 0)
{
lean_object* v_a_1284_; lean_object* v___x_1286_; uint8_t v_isShared_1287_; uint8_t v_isSharedCheck_1292_; 
lean_dec(v___x_1281_);
lean_dec(v_a_1280_);
v_a_1284_ = lean_ctor_get(v_x_1282_, 0);
v_isSharedCheck_1292_ = !lean_is_exclusive(v_x_1282_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1286_ = v_x_1282_;
v_isShared_1287_ = v_isSharedCheck_1292_;
goto v_resetjp_1285_;
}
else
{
lean_inc(v_a_1284_);
lean_dec(v_x_1282_);
v___x_1286_ = lean_box(0);
v_isShared_1287_ = v_isSharedCheck_1292_;
goto v_resetjp_1285_;
}
v_resetjp_1285_:
{
lean_object* v___x_1289_; 
if (v_isShared_1287_ == 0)
{
v___x_1289_ = v___x_1286_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v_a_1284_);
v___x_1289_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1289_);
return v___x_1290_;
}
}
}
else
{
lean_object* v_a_1293_; lean_object* v___x_1295_; uint8_t v_isShared_1296_; uint8_t v_isSharedCheck_1309_; 
v_a_1293_ = lean_ctor_get(v_x_1282_, 0);
v_isSharedCheck_1309_ = !lean_is_exclusive(v_x_1282_);
if (v_isSharedCheck_1309_ == 0)
{
v___x_1295_ = v_x_1282_;
v_isShared_1296_ = v_isSharedCheck_1309_;
goto v_resetjp_1294_;
}
else
{
lean_inc(v_a_1293_);
lean_dec(v_x_1282_);
v___x_1295_ = lean_box(0);
v_isShared_1296_ = v_isSharedCheck_1309_;
goto v_resetjp_1294_;
}
v_resetjp_1294_:
{
uint8_t v___x_1297_; 
v___x_1297_ = l_List_isEmpty___redArg(v_a_1280_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; lean_object* v___x_1300_; 
lean_dec(v___x_1281_);
v___x_1298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1298_, 0, v_a_1293_);
lean_ctor_set(v___x_1298_, 1, v_a_1280_);
if (v_isShared_1296_ == 0)
{
lean_ctor_set(v___x_1295_, 0, v___x_1298_);
v___x_1300_ = v___x_1295_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v___x_1298_);
v___x_1300_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
lean_object* v___x_1301_; 
v___x_1301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
return v___x_1301_;
}
}
else
{
lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1306_; 
lean_dec(v_a_1280_);
v___x_1303_ = l_List_reverse___redArg(v_a_1293_);
v___x_1304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1281_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
if (v_isShared_1296_ == 0)
{
lean_ctor_set(v___x_1295_, 0, v___x_1304_);
v___x_1306_ = v___x_1295_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v___x_1304_);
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
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2___boxed(lean_object* v_a_1310_, lean_object* v___x_1311_, lean_object* v_x_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v_res_1314_; 
v_res_1314_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2(v_a_1310_, v___x_1311_, v_x_1312_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__1(lean_object* v_x_1315_){
_start:
{
uint8_t v___y_1318_; 
if (lean_ptr_tag(v_x_1315_) == 0)
{
lean_object* v___x_1322_; 
v___x_1322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1322_, 0, v_x_1315_);
return v___x_1322_;
}
else
{
lean_object* v_a_1323_; uint8_t v___x_1324_; 
v_a_1323_ = lean_ctor_get(v_x_1315_, 0);
lean_inc(v_a_1323_);
lean_dec_ref_known(v_x_1315_, 1);
v___x_1324_ = lean_unbox(v_a_1323_);
lean_dec(v_a_1323_);
if (v___x_1324_ == 0)
{
uint8_t v___x_1325_; 
v___x_1325_ = 1;
v___y_1318_ = v___x_1325_;
goto v___jp_1317_;
}
else
{
uint8_t v___x_1326_; 
v___x_1326_ = 0;
v___y_1318_ = v___x_1326_;
goto v___jp_1317_;
}
}
v___jp_1317_:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = lean_box(v___y_1318_);
v___x_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1319_);
v___x_1321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
return v___x_1321_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__1___boxed(lean_object* v_x_1327_, lean_object* v___y_1328_){
_start:
{
lean_object* v_res_1329_; 
v_res_1329_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__1(v_x_1327_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0___boxed(lean_object* v_tail_1330_, lean_object* v_x_1331_, lean_object* v_head_1332_, lean_object* v_x_1333_, lean_object* v___y_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0(v_tail_1330_, v_x_1331_, v_head_1332_, v_x_1333_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(lean_object* v_x_1342_, lean_object* v_x_1343_){
_start:
{
if (!lean_is_scalar(v_x_1342_))
{
lean_object* v_head_1347_; lean_object* v_tail_1348_; lean_object* v___f_1349_; lean_object* v___x_1350_; uint8_t v___x_1351_; 
v_head_1347_ = lean_ctor_get(v_x_1342_, 0);
lean_inc_n(v_head_1347_, 2);
v_tail_1348_ = lean_ctor_get(v_x_1342_, 1);
lean_inc(v_tail_1348_);
lean_dec_ref_known(v_x_1342_, 2);
v___f_1349_ = lean_alloc_closure((void*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_1349_, 0, v_tail_1348_);
lean_closure_set(v___f_1349_, 1, v_x_1343_);
lean_closure_set(v___f_1349_, 2, v_head_1347_);
v___x_1350_ = lean_unsigned_to_nat(0u);
v___x_1351_ = 0;
if (lean_obj_tag(v_head_1347_) == 0)
{
lean_object* v___x_1352_; lean_object* v___x_1353_; 
lean_dec_ref_known(v_head_1347_, 1);
v___x_1352_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__1));
v___x_1353_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1350_, v___x_1351_, v___x_1352_, v___f_1349_);
return v___x_1353_;
}
else
{
lean_object* v_finished_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1367_; 
v_finished_1354_ = lean_ctor_get(v_head_1347_, 0);
v_isSharedCheck_1367_ = !lean_is_exclusive(v_head_1347_);
if (v_isSharedCheck_1367_ == 0)
{
v___x_1356_ = v_head_1347_;
v_isShared_1357_ = v_isSharedCheck_1367_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_finished_1354_);
lean_dec(v_head_1347_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1367_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v_finished_1358_; lean_object* v___f_1359_; lean_object* v___x_1360_; lean_object* v___x_1362_; 
v_finished_1358_ = lean_ctor_get(v_finished_1354_, 0);
lean_inc(v_finished_1358_);
lean_dec_ref(v_finished_1354_);
v___f_1359_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__2));
v___x_1360_ = lean_st_ref_get(v_finished_1358_);
lean_dec(v_finished_1358_);
if (v_isShared_1357_ == 0)
{
lean_ctor_set(v___x_1356_, 0, v___x_1360_);
v___x_1362_ = v___x_1356_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v___x_1360_);
v___x_1362_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1362_);
v___x_1364_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1350_, v___x_1351_, v___x_1363_, v___f_1359_);
v___x_1365_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1350_, v___x_1351_, v___x_1364_, v___f_1349_);
return v___x_1365_;
}
}
}
}
else
{
lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1345_, 0, v_x_1343_);
v___x_1346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1346_, 0, v___x_1345_);
return v___x_1346_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0(lean_object* v_tail_1368_, lean_object* v_x_1369_, lean_object* v_head_1370_, lean_object* v_x_1371_){
_start:
{
if (lean_ptr_tag(v_x_1371_) == 0)
{
lean_object* v_a_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1381_; 
lean_dec_ref(v_head_1370_);
lean_dec(v_x_1369_);
lean_dec(v_tail_1368_);
v_a_1373_ = lean_ctor_get(v_x_1371_, 0);
v_isSharedCheck_1381_ = !lean_is_exclusive(v_x_1371_);
if (v_isSharedCheck_1381_ == 0)
{
v___x_1375_ = v_x_1371_;
v_isShared_1376_ = v_isSharedCheck_1381_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_a_1373_);
lean_dec(v_x_1371_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1381_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1378_; 
if (v_isShared_1376_ == 0)
{
v___x_1378_ = v___x_1375_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1380_; 
v_reuseFailAlloc_1380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1380_, 0, v_a_1373_);
v___x_1378_ = v_reuseFailAlloc_1380_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
lean_object* v___x_1379_; 
v___x_1379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1379_, 0, v___x_1378_);
return v___x_1379_;
}
}
}
else
{
lean_object* v_a_1382_; uint8_t v___x_1383_; 
v_a_1382_ = lean_ctor_get(v_x_1371_, 0);
lean_inc(v_a_1382_);
lean_dec_ref_known(v_x_1371_, 1);
v___x_1383_ = lean_unbox(v_a_1382_);
lean_dec(v_a_1382_);
if (v___x_1383_ == 0)
{
lean_object* v___x_1384_; 
lean_dec_ref(v_head_1370_);
v___x_1384_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_tail_1368_, v_x_1369_);
return v___x_1384_;
}
else
{
lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1385_, 0, v_head_1370_);
lean_ctor_set(v___x_1385_, 1, v_x_1369_);
v___x_1386_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_tail_1368_, v___x_1385_);
return v___x_1386_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___boxed(lean_object* v_x_1387_, lean_object* v_x_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v_res_1390_; 
v_res_1390_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_x_1387_, v_x_1388_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1(lean_object* v___x_1391_, lean_object* v_eList_1392_, lean_object* v___f_1393_, lean_object* v_x_1394_){
_start:
{
if (lean_ptr_tag(v_x_1394_) == 0)
{
lean_object* v_a_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1404_; 
lean_dec_ref(v___f_1393_);
lean_dec(v_eList_1392_);
lean_dec(v___x_1391_);
v_a_1396_ = lean_ctor_get(v_x_1394_, 0);
v_isSharedCheck_1404_ = !lean_is_exclusive(v_x_1394_);
if (v_isSharedCheck_1404_ == 0)
{
v___x_1398_ = v_x_1394_;
v_isShared_1399_ = v_isSharedCheck_1404_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_a_1396_);
lean_dec(v_x_1394_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1404_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v___x_1401_; 
if (v_isShared_1399_ == 0)
{
v___x_1401_ = v___x_1398_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v_a_1396_);
v___x_1401_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
lean_object* v___x_1402_; 
v___x_1402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1401_);
return v___x_1402_;
}
}
}
else
{
lean_object* v_a_1405_; lean_object* v___f_1406_; lean_object* v___x_1407_; uint8_t v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v_a_1405_ = lean_ctor_get(v_x_1394_, 0);
lean_inc(v_a_1405_);
lean_dec_ref_known(v_x_1394_, 1);
lean_inc(v___x_1391_);
v___f_1406_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1406_, 0, v_a_1405_);
lean_closure_set(v___f_1406_, 1, v___x_1391_);
v___x_1407_ = lean_unsigned_to_nat(0u);
v___x_1408_ = 0;
v___x_1409_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_eList_1392_, v___x_1391_);
v___x_1410_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1407_, v___x_1408_, v___x_1409_, v___f_1393_);
v___x_1411_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1407_, v___x_1408_, v___x_1410_, v___f_1406_);
return v___x_1411_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1___boxed(lean_object* v___x_1412_, lean_object* v_eList_1413_, lean_object* v___f_1414_, lean_object* v_x_1415_, lean_object* v___y_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1(v___x_1412_, v_eList_1413_, v___f_1414_, v_x_1415_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg(lean_object* v_q_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_eList_1422_; lean_object* v_dList_1423_; lean_object* v___f_1424_; lean_object* v___x_1425_; lean_object* v___f_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v_eList_1422_ = lean_ctor_get(v_q_1419_, 0);
lean_inc(v_eList_1422_);
v_dList_1423_ = lean_ctor_get(v_q_1419_, 1);
lean_inc(v_dList_1423_);
lean_dec_ref(v_q_1419_);
v___f_1424_ = ((lean_object*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___closed__0));
v___x_1425_ = lean_box(0);
v___f_1426_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_1426_, 0, v___x_1425_);
lean_closure_set(v___f_1426_, 1, v_eList_1422_);
lean_closure_set(v___f_1426_, 2, v___f_1424_);
v___x_1427_ = lean_unsigned_to_nat(0u);
v___x_1428_ = 0;
v___x_1429_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_dList_1423_, v___x_1425_);
v___x_1430_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1427_, v___x_1428_, v___x_1429_, v___f_1424_);
v___x_1431_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1427_, v___x_1428_, v___x_1430_, v___f_1426_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___boxed(lean_object* v_q_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
lean_object* v_res_1435_; 
v_res_1435_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg(v_q_1432_, v___y_1433_);
lean_dec(v___y_1433_);
return v_res_1435_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9(lean_object* v___y_1436_, lean_object* v_x_1437_){
_start:
{
if (lean_ptr_tag(v_x_1437_) == 0)
{
lean_object* v_a_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1447_; 
v_a_1439_ = lean_ctor_get(v_x_1437_, 0);
v_isSharedCheck_1447_ = !lean_is_exclusive(v_x_1437_);
if (v_isSharedCheck_1447_ == 0)
{
v___x_1441_ = v_x_1437_;
v_isShared_1442_ = v_isSharedCheck_1447_;
goto v_resetjp_1440_;
}
else
{
lean_inc(v_a_1439_);
lean_dec(v_x_1437_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1447_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
lean_object* v___x_1444_; 
if (v_isShared_1442_ == 0)
{
v___x_1444_ = v___x_1441_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v_a_1439_);
v___x_1444_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
lean_object* v___x_1445_; 
v___x_1445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1444_);
return v___x_1445_;
}
}
}
else
{
lean_object* v_a_1448_; lean_object* v_values_1449_; lean_object* v_consumers_1450_; uint8_t v_closed_1451_; lean_object* v___x_1452_; lean_object* v___f_1453_; lean_object* v___x_1454_; uint8_t v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; 
v_a_1448_ = lean_ctor_get(v_x_1437_, 0);
lean_inc(v_a_1448_);
lean_dec_ref_known(v_x_1437_, 1);
v_values_1449_ = lean_ctor_get(v_a_1448_, 0);
lean_inc_ref(v_values_1449_);
v_consumers_1450_ = lean_ctor_get(v_a_1448_, 1);
lean_inc_ref(v_consumers_1450_);
v_closed_1451_ = lean_ctor_get_uint8(v_a_1448_, sizeof(void*)*2);
lean_dec(v_a_1448_);
v___x_1452_ = lean_box(v_closed_1451_);
lean_inc(v___y_1436_);
v___f_1453_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_1453_, 0, v_values_1449_);
lean_closure_set(v___f_1453_, 1, v___x_1452_);
lean_closure_set(v___f_1453_, 2, v___y_1436_);
v___x_1454_ = lean_unsigned_to_nat(0u);
v___x_1455_ = 0;
v___x_1456_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg(v_consumers_1450_, v___y_1436_);
v___x_1457_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1454_, v___x_1455_, v___x_1456_, v___f_1453_);
return v___x_1457_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9___boxed(lean_object* v___y_1458_, lean_object* v_x_1459_, lean_object* v___y_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9(v___y_1458_, v_x_1459_);
lean_dec(v___y_1458_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__10(lean_object* v___y_1462_){
_start:
{
lean_object* v___f_1464_; lean_object* v___x_1465_; uint8_t v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; 
lean_inc(v___y_1462_);
v___f_1464_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1464_, 0, v___y_1462_);
v___x_1465_ = lean_unsigned_to_nat(0u);
v___x_1466_ = 0;
v___x_1467_ = lean_st_ref_get(v___y_1462_);
v___x_1468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
v___x_1469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1468_);
v___x_1470_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1465_, v___x_1466_, v___x_1469_, v___f_1464_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__10___boxed(lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__10(v___y_1471_);
lean_dec(v___y_1471_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg(lean_object* v_ch_1480_){
_start:
{
lean_object* v___f_1481_; lean_object* v___f_1482_; lean_object* v___f_1483_; lean_object* v___f_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___f_1481_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__1));
lean_inc_ref_n(v_ch_1480_, 2);
v___f_1482_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5___boxed), 4, 2);
lean_closure_set(v___f_1482_, 0, v___f_1481_);
lean_closure_set(v___f_1482_, 1, v_ch_1480_);
v___f_1483_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__2));
v___f_1484_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__3));
v___x_1485_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_1485_, 0, lean_box(0));
lean_closure_set(v___x_1485_, 1, lean_box(0));
lean_closure_set(v___x_1485_, 2, v_ch_1480_);
lean_closure_set(v___x_1485_, 3, v___f_1483_);
v___x_1486_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_1486_, 0, lean_box(0));
lean_closure_set(v___x_1486_, 1, lean_box(0));
lean_closure_set(v___x_1486_, 2, v_ch_1480_);
lean_closure_set(v___x_1486_, 3, v___f_1484_);
v___x_1487_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1485_);
lean_ctor_set(v___x_1487_, 1, v___f_1482_);
lean_ctor_set(v___x_1487_, 2, v___x_1486_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector(lean_object* v_00_u03b1_1488_, lean_object* v_ch_1489_){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg(v_ch_1489_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3(lean_object* v_00_u03b1_1491_, lean_object* v_q_1492_, lean_object* v___y_1493_){
_start:
{
lean_object* v___x_1495_; 
v___x_1495_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg(v_q_1492_, v___y_1493_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___boxed(lean_object* v_00_u03b1_1496_, lean_object* v_q_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_){
_start:
{
lean_object* v_res_1500_; 
v_res_1500_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3(v_00_u03b1_1496_, v_q_1497_, v___y_1498_);
lean_dec(v___y_1498_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3(lean_object* v_00_u03b1_1501_, lean_object* v_x_1502_, lean_object* v_x_1503_, lean_object* v___y_1504_){
_start:
{
lean_object* v___x_1506_; 
v___x_1506_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_x_1502_, v_x_1503_);
return v___x_1506_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___boxed(lean_object* v_00_u03b1_1507_, lean_object* v_x_1508_, lean_object* v_x_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_){
_start:
{
lean_object* v_res_1512_; 
v_res_1512_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3(v_00_u03b1_1507_, v_x_1508_, v_x_1509_, v___y_1510_);
lean_dec(v___y_1510_);
return v_res_1512_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0(void){
_start:
{
uint8_t v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1513_ = 0;
v___x_1514_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_1515_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1515_, 0, v___x_1514_);
lean_ctor_set(v___x_1515_, 1, v___x_1514_);
lean_ctor_set_uint8(v___x_1515_, sizeof(void*)*2, v___x_1513_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg(){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1517_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0);
v___x_1518_ = l_Std_Mutex_new___redArg(v___x_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___boxed(lean_object* v_a_1519_){
_start:
{
lean_object* v_res_1520_; 
v_res_1520_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg();
return v_res_1520_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new(lean_object* v_00_u03b1_1521_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg();
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___boxed(lean_object* v_00_u03b1_1524_, lean_object* v_a_1525_){
_start:
{
lean_object* v_res_1526_; 
v_res_1526_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new(v_00_u03b1_1524_);
return v_res_1526_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg(lean_object* v_v_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v_producers_1541_; lean_object* v_consumers_1542_; uint8_t v_closed_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1565_; 
v___x_1539_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__0));
v___x_1540_ = lean_st_ref_get(v___y_1537_);
v_producers_1541_ = lean_ctor_get(v___x_1540_, 0);
v_consumers_1542_ = lean_ctor_get(v___x_1540_, 1);
v_closed_1543_ = lean_ctor_get_uint8(v___x_1540_, sizeof(void*)*2);
v_isSharedCheck_1565_ = !lean_is_exclusive(v___x_1540_);
if (v_isSharedCheck_1565_ == 0)
{
v___x_1545_ = v___x_1540_;
v_isShared_1546_ = v_isSharedCheck_1565_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_consumers_1542_);
lean_inc(v_producers_1541_);
lean_dec(v___x_1540_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1565_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v___x_1547_; 
v___x_1547_ = l_Std_Queue_dequeue_x3f___redArg(v_consumers_1542_);
if (!lean_is_scalar(v___x_1547_))
{
lean_object* v_val_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1564_; 
v_val_1549_ = lean_ctor_get(v___x_1547_, 0);
v_isSharedCheck_1564_ = !lean_is_exclusive(v___x_1547_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1551_ = v___x_1547_;
v_isShared_1552_ = v_isSharedCheck_1564_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_val_1549_);
lean_dec(v___x_1547_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1564_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v_fst_1553_; lean_object* v_snd_1554_; lean_object* v___x_1556_; 
v_fst_1553_ = lean_ctor_get(v_val_1549_, 0);
lean_inc(v_fst_1553_);
v_snd_1554_ = lean_ctor_get(v_val_1549_, 1);
lean_inc(v_snd_1554_);
lean_dec(v_val_1549_);
lean_inc(v_v_1536_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 0, v_v_1536_);
v___x_1556_ = v___x_1551_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_v_1536_);
v___x_1556_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
uint8_t v___x_1557_; lean_object* v___x_1559_; 
v___x_1557_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_fst_1553_, v___x_1556_);
lean_dec(v_fst_1553_);
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 1, v_snd_1554_);
v___x_1559_ = v___x_1545_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_producers_1541_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v_snd_1554_);
lean_ctor_set_uint8(v_reuseFailAlloc_1562_, sizeof(void*)*2, v_closed_1543_);
v___x_1559_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
lean_object* v___x_1560_; 
v___x_1560_ = lean_st_ref_swap(v___y_1537_, v___x_1559_);
lean_dec(v___x_1560_);
if (v___x_1557_ == 0)
{
goto _start;
}
else
{
lean_dec(v_v_1536_);
return v___x_1539_;
}
}
}
}
}
else
{
lean_object* v___x_1548_; 
lean_del_object(v___x_1545_);
lean_dec_ref(v_producers_1541_);
lean_dec(v_v_1536_);
v___x_1548_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__2));
return v___x_1548_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___boxed(lean_object* v_v_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_){
_start:
{
lean_object* v_res_1569_; 
v_res_1569_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg(v_v_1566_, v___y_1567_);
lean_dec(v___y_1567_);
return v_res_1569_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(lean_object* v_v_1570_, lean_object* v_a_1571_){
_start:
{
lean_object* v___x_1573_; lean_object* v_fst_1574_; 
v___x_1573_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg(v_v_1570_, v_a_1571_);
v_fst_1574_ = lean_ctor_get(v___x_1573_, 0);
lean_inc(v_fst_1574_);
lean_dec_ref(v___x_1573_);
if (!lean_is_scalar(v_fst_1574_))
{
lean_object* v_val_1576_; uint8_t v___x_1577_; 
v_val_1576_ = lean_ctor_get(v_fst_1574_, 0);
lean_inc(v_val_1576_);
lean_dec_ref_known(v_fst_1574_, 1);
v___x_1577_ = lean_unbox(v_val_1576_);
lean_dec(v_val_1576_);
return v___x_1577_;
}
else
{
uint8_t v___x_1575_; 
v___x_1575_ = 1;
return v___x_1575_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg___boxed(lean_object* v_v_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_){
_start:
{
uint8_t v_res_1581_; lean_object* v_r_1582_; 
v_res_1581_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(v_v_1578_, v_a_1579_);
lean_dec(v_a_1579_);
v_r_1582_ = lean_box(v_res_1581_);
return v_r_1582_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27(lean_object* v_00_u03b1_1583_, lean_object* v_v_1584_, lean_object* v_a_1585_){
_start:
{
uint8_t v___x_1587_; 
v___x_1587_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(v_v_1584_, v_a_1585_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___boxed(lean_object* v_00_u03b1_1588_, lean_object* v_v_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_){
_start:
{
uint8_t v_res_1592_; lean_object* v_r_1593_; 
v_res_1592_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27(v_00_u03b1_1588_, v_v_1589_, v_a_1590_);
lean_dec(v_a_1590_);
v_r_1593_ = lean_box(v_res_1592_);
return v_r_1593_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0(lean_object* v_00_u03b1_1594_, lean_object* v_v_1595_, lean_object* v_inst_1596_, lean_object* v_a_1597_, lean_object* v___y_1598_){
_start:
{
lean_object* v___x_1600_; 
v___x_1600_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg(v_v_1595_, v___y_1598_);
return v___x_1600_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___boxed(lean_object* v_00_u03b1_1601_, lean_object* v_v_1602_, lean_object* v_inst_1603_, lean_object* v_a_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_){
_start:
{
lean_object* v_res_1607_; 
v_res_1607_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0(v_00_u03b1_1601_, v_v_1602_, v_inst_1603_, v_a_1604_, v___y_1605_);
lean_dec(v___y_1605_);
lean_dec_ref(v_a_1604_);
return v_res_1607_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0(lean_object* v_v_1608_, lean_object* v___y_1609_){
_start:
{
lean_object* v___x_1611_; uint8_t v_closed_1612_; 
v___x_1611_ = lean_st_ref_get(v___y_1609_);
v_closed_1612_ = lean_ctor_get_uint8(v___x_1611_, sizeof(void*)*2);
lean_dec(v___x_1611_);
if (v_closed_1612_ == 0)
{
uint8_t v___x_1613_; 
v___x_1613_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(v_v_1608_, v___y_1609_);
return v___x_1613_;
}
else
{
uint8_t v___x_1614_; 
lean_dec(v_v_1608_);
v___x_1614_ = 0;
return v___x_1614_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0___boxed(lean_object* v_v_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_){
_start:
{
uint8_t v_res_1618_; lean_object* v_r_1619_; 
v_res_1618_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0(v_v_1615_, v___y_1616_);
lean_dec(v___y_1616_);
v_r_1619_ = lean_box(v_res_1618_);
return v_r_1619_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg(lean_object* v_ch_1620_, lean_object* v_v_1621_){
_start:
{
lean_object* v___f_1623_; lean_object* v___x_1624_; 
v___f_1623_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1623_, 0, v_v_1621_);
v___x_1624_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_1620_, v___f_1623_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___boxed(lean_object* v_ch_1625_, lean_object* v_v_1626_, lean_object* v_a_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg(v_ch_1625_, v_v_1626_);
return v_res_1628_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend(lean_object* v_00_u03b1_1629_, lean_object* v_ch_1630_, lean_object* v_v_1631_){
_start:
{
lean_object* v___x_1633_; uint8_t v___x_1634_; 
v___x_1633_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg(v_ch_1630_, v_v_1631_);
v___x_1634_ = lean_unbox(v___x_1633_);
lean_dec(v___x_1633_);
return v___x_1634_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___boxed(lean_object* v_00_u03b1_1635_, lean_object* v_ch_1636_, lean_object* v_v_1637_, lean_object* v_a_1638_){
_start:
{
uint8_t v_res_1639_; lean_object* v_r_1640_; 
v_res_1639_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend(v_00_u03b1_1635_, v_ch_1636_, v_v_1637_);
v_r_1640_ = lean_box(v_res_1639_);
return v_r_1640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0(lean_object* v_x_1641_){
_start:
{
if (!lean_is_scalar(v_x_1641_))
{
lean_object* v_val_1644_; uint8_t v___x_1645_; 
v_val_1644_ = lean_ctor_get(v_x_1641_, 0);
v___x_1645_ = lean_unbox(v_val_1644_);
if (v___x_1645_ == 0)
{
goto v___jp_1642_;
}
else
{
lean_object* v___x_1646_; 
v___x_1646_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__2));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1646_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1646_);
lean_dec_ref(v___x_1646_);
return _res;
}
}
else
{
goto v___jp_1642_;
}
v___jp_1642_:
{
lean_object* v___x_1643_; 
v___x_1643_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1643_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1643_);
lean_dec_ref(v___x_1643_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0___boxed(lean_object* v_x_1647_){
_start:
{
lean_object* v_res_1648_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0(v_x_1647_);
v_res_1648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1648_, 0, _res.v0);
}
lean_dec(v_x_1647_);
return v_res_1648_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1(lean_object* v_v_1649_, lean_object* v___f_1650_, lean_object* v___y_1651_){
_start:
{
lean_object* v___x_1653_; uint8_t v_closed_1654_; 
v___x_1653_ = lean_st_ref_get(v___y_1651_);
v_closed_1654_ = lean_ctor_get_uint8(v___x_1653_, sizeof(void*)*2);
lean_dec(v___x_1653_);
if (v_closed_1654_ == 0)
{
uint8_t v___x_1655_; uint8_t v___x_1656_; 
v___x_1655_ = 1;
lean_inc(v_v_1649_);
v___x_1656_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(v_v_1649_, v___y_1651_);
if (v___x_1656_ == 0)
{
lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v_producers_1659_; lean_object* v_consumers_1660_; uint8_t v_closed_1661_; lean_object* v___x_1663_; uint8_t v_isShared_1664_; uint8_t v_isSharedCheck_1674_; 
v___x_1657_ = lean_io_promise_new();
v___x_1658_ = lean_st_ref_take(v___y_1651_);
v_producers_1659_ = lean_ctor_get(v___x_1658_, 0);
v_consumers_1660_ = lean_ctor_get(v___x_1658_, 1);
v_closed_1661_ = lean_ctor_get_uint8(v___x_1658_, sizeof(void*)*2);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1658_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1663_ = v___x_1658_;
v_isShared_1664_ = v_isSharedCheck_1674_;
goto v_resetjp_1662_;
}
else
{
lean_inc(v_consumers_1660_);
lean_inc(v_producers_1659_);
lean_dec(v___x_1658_);
v___x_1663_ = lean_box(0);
v_isShared_1664_ = v_isSharedCheck_1674_;
goto v_resetjp_1662_;
}
v_resetjp_1662_:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1668_; 
lean_inc(v___x_1657_);
v___x_1665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1665_, 0, v_v_1649_);
lean_ctor_set(v___x_1665_, 1, v___x_1657_);
v___x_1666_ = l_Std_Queue_enqueue___redArg(v___x_1665_, v_producers_1659_);
if (v_isShared_1664_ == 0)
{
lean_ctor_set(v___x_1663_, 0, v___x_1666_);
v___x_1668_ = v___x_1663_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v___x_1666_);
lean_ctor_set(v_reuseFailAlloc_1673_, 1, v_consumers_1660_);
lean_ctor_set_uint8(v_reuseFailAlloc_1673_, sizeof(void*)*2, v_closed_1661_);
v___x_1668_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
v___x_1669_ = lean_st_ref_put(v___y_1651_, v___x_1668_);
v___x_1670_ = lean_io_promise_result_opt(v___x_1657_);
lean_dec(v___x_1657_);
v___x_1671_ = lean_unsigned_to_nat(0u);
v___x_1672_ = lean_task_map(v___f_1650_, v___x_1670_, v___x_1671_, v___x_1655_);
return v___x_1672_;
}
}
}
else
{
lean_object* v___x_1675_; 
lean_dec_ref(v___f_1650_);
lean_dec(v_v_1649_);
v___x_1675_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3);
return v___x_1675_;
}
}
else
{
lean_object* v___x_1676_; 
lean_dec_ref(v___f_1650_);
lean_dec(v_v_1649_);
v___x_1676_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1);
return v___x_1676_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1___boxed(lean_object* v_v_1677_, lean_object* v___f_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_){
_start:
{
lean_object* v_res_1681_; 
v_res_1681_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1(v_v_1677_, v___f_1678_, v___y_1679_);
lean_dec(v___y_1679_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(lean_object* v_ch_1683_, lean_object* v_v_1684_){
_start:
{
lean_object* v___f_1686_; lean_object* v___f_1687_; lean_object* v___x_1688_; 
v___f_1686_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___closed__0));
v___f_1687_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1687_, 0, v_v_1684_);
lean_closure_set(v___f_1687_, 1, v___f_1686_);
v___x_1688_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_1683_, v___f_1687_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___boxed(lean_object* v_ch_1689_, lean_object* v_v_1690_, lean_object* v_a_1691_){
_start:
{
lean_object* v_res_1692_; 
v_res_1692_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(v_ch_1689_, v_v_1690_);
return v_res_1692_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send(lean_object* v_00_u03b1_1693_, lean_object* v_ch_1694_, lean_object* v_v_1695_){
_start:
{
lean_object* v___x_1697_; 
v___x_1697_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(v_ch_1694_, v_v_1695_);
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___boxed(lean_object* v_00_u03b1_1698_, lean_object* v_ch_1699_, lean_object* v_v_1700_, lean_object* v_a_1701_){
_start:
{
lean_object* v_res_1702_; 
v_res_1702_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send(v_00_u03b1_1698_, v_ch_1699_, v_v_1700_);
return v_res_1702_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(lean_object* v_as_1703_, size_t v_sz_1704_, size_t v_i_1705_, lean_object* v_b_1706_){
_start:
{
uint8_t v___x_1708_; 
v___x_1708_ = lean_usize_dec_lt(v_i_1705_, v_sz_1704_);
if (v___x_1708_ == 0)
{
uint8_t v_tag_1709_; 
v_tag_1709_ = 0;
struct lean_results_1 _res = {v_b_1706_, v_tag_1709_};
return _res;
}
else
{
lean_object* v___x_1710_; lean_object* v_a_1711_; lean_object* v___x_1712_; uint8_t v___x_1713_; size_t v___x_1714_; size_t v___x_1715_; 
v___x_1710_ = lean_box(0);
v_a_1711_ = lean_array_uget_borrowed(v_as_1703_, v_i_1705_);
v___x_1712_ = lean_box(0);
v___x_1713_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_a_1711_, v___x_1712_);
v___x_1714_ = ((size_t)1ULL);
v___x_1715_ = lean_usize_add(v_i_1705_, v___x_1714_);
v_i_1705_ = v___x_1715_;
v_b_1706_ = v___x_1710_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg___boxed(lean_object* v_as_1718_, lean_object* v_sz_1719_, lean_object* v_i_1720_, lean_object* v_b_1721_, lean_object* v___y_1722_){
_start:
{
size_t v_sz_boxed_1723_; size_t v_i_boxed_1724_; lean_object* v_res_1725_; 
v_sz_boxed_1723_ = lean_unbox_usize(v_sz_1719_);
lean_dec(v_sz_1719_);
v_i_boxed_1724_ = lean_unbox_usize(v_i_1720_);
lean_dec(v_i_1720_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(v_as_1718_, v_sz_boxed_1723_, v_i_boxed_1724_, v_b_1721_);
v_res_1725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1725_, 0, _res.v0);
}
lean_dec_ref(v_as_1718_);
return v_res_1725_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0(lean_object* v___y_1726_){
_start:
{
lean_object* v___x_1728_; uint8_t v_closed_1729_; 
v___x_1728_ = lean_st_ref_get(v___y_1726_);
v_closed_1729_ = lean_ctor_get_uint8(v___x_1728_, sizeof(void*)*2);
if (v_closed_1729_ == 0)
{
lean_object* v_producers_1730_; lean_object* v_consumers_1731_; lean_object* v___x_1733_; uint8_t v_isShared_1734_; uint8_t v_isSharedCheck_1748_; 
v_producers_1730_ = lean_ctor_get(v___x_1728_, 0);
v_consumers_1731_ = lean_ctor_get(v___x_1728_, 1);
v_isSharedCheck_1748_ = !lean_is_exclusive(v___x_1728_);
if (v_isSharedCheck_1748_ == 0)
{
v___x_1733_ = v___x_1728_;
v_isShared_1734_ = v_isSharedCheck_1748_;
goto v_resetjp_1732_;
}
else
{
lean_inc(v_consumers_1731_);
lean_inc(v_producers_1730_);
lean_dec(v___x_1728_);
v___x_1733_ = lean_box(0);
v_isShared_1734_ = v_isSharedCheck_1748_;
goto v_resetjp_1732_;
}
v_resetjp_1732_:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; size_t v_sz_1737_; size_t v___x_1738_; lean_object* v___y_1739_; uint8_t v___y_1740_; 
v___x_1735_ = l_Std_Queue_toArray___redArg(v_consumers_1731_);
v___x_1736_ = lean_box(0);
v_sz_1737_ = lean_array_size(v___x_1735_);
v___x_1738_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(v___x_1735_, v_sz_1737_, v___x_1738_, v___x_1736_);
v___y_1739_ = _res.v0;
v___y_1740_ = _res.v1;
}
lean_dec_ref(v___x_1735_);
if (v___y_1740_ == 0)
{
lean_object* v___x_1741_; uint8_t v___x_1742_; lean_object* v___x_1744_; 
lean_dec(v___y_1739_);
v___x_1741_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_1742_ = 1;
if (v_isShared_1734_ == 0)
{
lean_ctor_set(v___x_1733_, 1, v___x_1741_);
v___x_1744_ = v___x_1733_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v_producers_1730_);
lean_ctor_set(v_reuseFailAlloc_1747_, 1, v___x_1741_);
v___x_1744_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
lean_object* v___x_1745_; uint8_t v_tag_1746_; 
lean_ctor_set_uint8(v___x_1744_, sizeof(void*)*2, v___x_1742_);
v___x_1745_ = lean_st_ref_swap(v___y_1726_, v___x_1744_);
lean_dec(v___x_1745_);
v_tag_1746_ = 0;
struct lean_results_1 _res = {v___x_1736_, v_tag_1746_};
return _res;
}
}
else
{
lean_del_object(v___x_1733_);
lean_dec_ref(v_producers_1730_);
struct lean_results_1 _res = {v___y_1739_, v___y_1740_};
return _res;
}
}
}
else
{
uint8_t v___x_1749_; uint8_t v_tag_1750_; lean_object* v___x_1751_; 
lean_dec(v___x_1728_);
v___x_1749_ = 1;
v_tag_1750_ = 1;
v___x_1751_ = lean_box(v___x_1749_);
struct lean_results_1 _res = {v___x_1751_, v_tag_1750_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0___boxed(lean_object* v___y_1752_, lean_object* v___y_1753_){
_start:
{
lean_object* v_res_1754_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0(v___y_1752_);
v_res_1754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1754_, 0, _res.v0);
}
lean_dec(v___y_1752_);
return v_res_1754_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(lean_object* v_ch_1756_){
_start:
{
lean_object* v___f_1758_; 
v___f_1758_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___closed__0));
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_ch_1756_, v___f_1758_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___boxed(lean_object* v_ch_1761_, lean_object* v_a_1762_){
_start:
{
lean_object* v_res_1763_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(v_ch_1761_);
v_res_1763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1763_, 0, _res.v0);
}
return v_res_1763_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close(lean_object* v_00_u03b1_1764_, lean_object* v_ch_1765_){
_start:
{
return l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(v_ch_1765_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___boxed(lean_object* v_00_u03b1_1769_, lean_object* v_ch_1770_, lean_object* v_a_1771_){
_start:
{
lean_object* v_res_1772_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close(v_00_u03b1_1769_, v_ch_1770_);
v_res_1772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1772_, 0, _res.v0);
}
return v_res_1772_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0(lean_object* v_00_u03b1_1773_, lean_object* v_as_1774_, size_t v_sz_1775_, size_t v_i_1776_, lean_object* v_b_1777_, lean_object* v___y_1778_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(v_as_1774_, v_sz_1775_, v_i_1776_, v_b_1777_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___boxed(lean_object* v_00_u03b1_1782_, lean_object* v_as_1783_, lean_object* v_sz_1784_, lean_object* v_i_1785_, lean_object* v_b_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
size_t v_sz_boxed_1789_; size_t v_i_boxed_1790_; lean_object* v_res_1791_; 
v_sz_boxed_1789_ = lean_unbox_usize(v_sz_1784_);
lean_dec(v_sz_1784_);
v_i_boxed_1790_ = lean_unbox_usize(v_i_1785_);
lean_dec(v_i_1785_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0(v_00_u03b1_1782_, v_as_1783_, v_sz_boxed_1789_, v_i_boxed_1790_, v_b_1786_, v___y_1787_);
v_res_1791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1791_, 0, _res.v0);
}
lean_dec(v___y_1787_);
lean_dec_ref(v_as_1783_);
return v_res_1791_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___lam__0(lean_object* v___y_1792_){
_start:
{
lean_object* v___x_1794_; uint8_t v_closed_1795_; 
v___x_1794_ = lean_st_ref_get(v___y_1792_);
v_closed_1795_ = lean_ctor_get_uint8(v___x_1794_, sizeof(void*)*2);
lean_dec(v___x_1794_);
return v_closed_1795_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___lam__0___boxed(lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
uint8_t v_res_1798_; lean_object* v_r_1799_; 
v_res_1798_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___lam__0(v___y_1796_);
lean_dec(v___y_1796_);
v_r_1799_ = lean_box(v_res_1798_);
return v_r_1799_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg(lean_object* v_ch_1801_){
_start:
{
lean_object* v___f_1803_; lean_object* v___x_1804_; 
v___f_1803_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___closed__0));
v___x_1804_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_1801_, v___f_1803_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___boxed(lean_object* v_ch_1805_, lean_object* v_a_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg(v_ch_1805_);
return v_res_1807_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed(lean_object* v_00_u03b1_1808_, lean_object* v_ch_1809_){
_start:
{
lean_object* v___x_1811_; uint8_t v___x_1812_; 
v___x_1811_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg(v_ch_1809_);
v___x_1812_ = lean_unbox(v___x_1811_);
lean_dec(v___x_1811_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___boxed(lean_object* v_00_u03b1_1813_, lean_object* v_ch_1814_, lean_object* v_a_1815_){
_start:
{
uint8_t v_res_1816_; lean_object* v_r_1817_; 
v_res_1816_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed(v_00_u03b1_1813_, v_ch_1814_);
v_r_1817_ = lean_box(v_res_1816_);
return v_r_1817_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__1(lean_object* v_snd_1818_, lean_object* v_inst_1819_, lean_object* v_toBind_1820_, lean_object* v___f_1821_, lean_object* v_a_1822_){
_start:
{
uint8_t v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1823_ = 1;
v___x_1824_ = lean_box(v___x_1823_);
v___x_1825_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_1825_, 0, lean_box(0));
lean_closure_set(v___x_1825_, 1, v___x_1824_);
lean_closure_set(v___x_1825_, 2, v_snd_1818_);
v___x_1826_ = lean_apply_2(v_inst_1819_, lean_box(0), v___x_1825_);
v___x_1827_ = lean_apply_4(v_toBind_1820_, lean_box(0), lean_box(0), v___x_1826_, v___f_1821_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0(lean_object* v_toApplicative_1828_, lean_object* v_inst_1829_, lean_object* v_toBind_1830_, lean_object* v_a_1831_, lean_object* v_inst_1832_, lean_object* v_a_1833_){
_start:
{
lean_object* v_producers_1834_; lean_object* v_consumers_1835_; uint8_t v_closed_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1857_; 
v_producers_1834_ = lean_ctor_get(v_a_1833_, 0);
v_consumers_1835_ = lean_ctor_get(v_a_1833_, 1);
v_closed_1836_ = lean_ctor_get_uint8(v_a_1833_, sizeof(void*)*2);
v_isSharedCheck_1857_ = !lean_is_exclusive(v_a_1833_);
if (v_isSharedCheck_1857_ == 0)
{
v___x_1838_ = v_a_1833_;
v_isShared_1839_ = v_isSharedCheck_1857_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_consumers_1835_);
lean_inc(v_producers_1834_);
lean_dec(v_a_1833_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1857_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1840_; 
v___x_1840_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1834_);
if (!lean_is_scalar(v___x_1840_))
{
lean_object* v_val_1844_; lean_object* v_fst_1845_; lean_object* v_snd_1846_; lean_object* v_fst_1847_; lean_object* v_snd_1848_; lean_object* v___f_1849_; lean_object* v___f_1850_; lean_object* v___x_1852_; 
v_val_1844_ = lean_ctor_get(v___x_1840_, 0);
lean_inc(v_val_1844_);
lean_dec_ref_known(v___x_1840_, 1);
v_fst_1845_ = lean_ctor_get(v_val_1844_, 0);
lean_inc(v_fst_1845_);
v_snd_1846_ = lean_ctor_get(v_val_1844_, 1);
lean_inc(v_snd_1846_);
lean_dec(v_val_1844_);
v_fst_1847_ = lean_ctor_get(v_fst_1845_, 0);
lean_inc(v_fst_1847_);
v_snd_1848_ = lean_ctor_get(v_fst_1845_, 1);
lean_inc(v_snd_1848_);
lean_dec(v_fst_1845_);
v___f_1849_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1849_, 0, v_toApplicative_1828_);
lean_closure_set(v___f_1849_, 1, v_fst_1847_);
lean_inc(v_toBind_1830_);
v___f_1850_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__1), 5, 4);
lean_closure_set(v___f_1850_, 0, v_snd_1848_);
lean_closure_set(v___f_1850_, 1, v_inst_1829_);
lean_closure_set(v___f_1850_, 2, v_toBind_1830_);
lean_closure_set(v___f_1850_, 3, v___f_1849_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 0, v_snd_1846_);
v___x_1852_ = v___x_1838_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v_snd_1846_);
lean_ctor_set(v_reuseFailAlloc_1856_, 1, v_consumers_1835_);
lean_ctor_set_uint8(v_reuseFailAlloc_1856_, sizeof(void*)*2, v_closed_1836_);
v___x_1852_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
lean_inc(v_a_1831_);
v___x_1853_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_1853_, 0, lean_box(0));
lean_closure_set(v___x_1853_, 1, lean_box(0));
lean_closure_set(v___x_1853_, 2, v_a_1831_);
lean_closure_set(v___x_1853_, 3, v___x_1852_);
v___x_1854_ = lean_apply_2(v_inst_1832_, lean_box(0), v___x_1853_);
v___x_1855_ = lean_apply_4(v_toBind_1830_, lean_box(0), lean_box(0), v___x_1854_, v___f_1850_);
return v___x_1855_;
}
}
else
{
lean_object* v_toPure_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; 
lean_del_object(v___x_1838_);
lean_dec_ref(v_consumers_1835_);
lean_dec(v_inst_1832_);
lean_dec(v_toBind_1830_);
lean_dec(v_inst_1829_);
v_toPure_1841_ = lean_ctor_get(v_toApplicative_1828_, 1);
lean_inc(v_toPure_1841_);
lean_dec_ref(v_toApplicative_1828_);
v___x_1842_ = lean_box(0);
v___x_1843_ = lean_apply_2(v_toPure_1841_, lean_box(0), v___x_1842_);
return v___x_1843_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_1858_, lean_object* v_inst_1859_, lean_object* v_toBind_1860_, lean_object* v_a_1861_, lean_object* v_inst_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v_res_1864_; 
v_res_1864_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0(v_toApplicative_1858_, v_inst_1859_, v_toBind_1860_, v_a_1861_, v_inst_1862_, v_a_1863_);
lean_dec(v_a_1861_);
return v_res_1864_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg(lean_object* v_inst_1865_, lean_object* v_inst_1866_, lean_object* v_inst_1867_, lean_object* v_a_1868_){
_start:
{
lean_object* v_toApplicative_1869_; lean_object* v_toBind_1870_; lean_object* v___f_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
v_toApplicative_1869_ = lean_ctor_get(v_inst_1865_, 0);
lean_inc_ref(v_toApplicative_1869_);
v_toBind_1870_ = lean_ctor_get(v_inst_1865_, 1);
lean_inc_n(v_toBind_1870_, 2);
lean_dec_ref(v_inst_1865_);
lean_inc(v_inst_1866_);
lean_inc_n(v_a_1868_, 2);
v___f_1871_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1871_, 0, v_toApplicative_1869_);
lean_closure_set(v___f_1871_, 1, v_inst_1867_);
lean_closure_set(v___f_1871_, 2, v_toBind_1870_);
lean_closure_set(v___f_1871_, 3, v_a_1868_);
lean_closure_set(v___f_1871_, 4, v_inst_1866_);
v___x_1872_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1872_, 0, lean_box(0));
lean_closure_set(v___x_1872_, 1, lean_box(0));
lean_closure_set(v___x_1872_, 2, v_a_1868_);
v___x_1873_ = lean_apply_2(v_inst_1866_, lean_box(0), v___x_1872_);
v___x_1874_ = lean_apply_4(v_toBind_1870_, lean_box(0), lean_box(0), v___x_1873_, v___f_1871_);
return v___x_1874_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___boxed(lean_object* v_inst_1875_, lean_object* v_inst_1876_, lean_object* v_inst_1877_, lean_object* v_a_1878_){
_start:
{
lean_object* v_res_1879_; 
v_res_1879_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg(v_inst_1875_, v_inst_1876_, v_inst_1877_, v_a_1878_);
lean_dec(v_a_1878_);
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27(lean_object* v_m_1880_, lean_object* v_00_u03b1_1881_, lean_object* v_inst_1882_, lean_object* v_inst_1883_, lean_object* v_inst_1884_, lean_object* v_a_1885_){
_start:
{
lean_object* v___x_1886_; 
v___x_1886_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg(v_inst_1882_, v_inst_1883_, v_inst_1884_, v_a_1885_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___boxed(lean_object* v_m_1887_, lean_object* v_00_u03b1_1888_, lean_object* v_inst_1889_, lean_object* v_inst_1890_, lean_object* v_inst_1891_, lean_object* v_a_1892_){
_start:
{
lean_object* v_res_1893_; 
v_res_1893_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27(v_m_1887_, v_00_u03b1_1888_, v_inst_1889_, v_inst_1890_, v_inst_1891_, v_a_1892_);
lean_dec(v_a_1892_);
return v_res_1893_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg(lean_object* v_a_1894_){
_start:
{
lean_object* v___x_1896_; lean_object* v_producers_1897_; lean_object* v_consumers_1898_; uint8_t v_closed_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1924_; 
v___x_1896_ = lean_st_ref_get(v_a_1894_);
v_producers_1897_ = lean_ctor_get(v___x_1896_, 0);
v_consumers_1898_ = lean_ctor_get(v___x_1896_, 1);
v_closed_1899_ = lean_ctor_get_uint8(v___x_1896_, sizeof(void*)*2);
v_isSharedCheck_1924_ = !lean_is_exclusive(v___x_1896_);
if (v_isSharedCheck_1924_ == 0)
{
v___x_1901_ = v___x_1896_;
v_isShared_1902_ = v_isSharedCheck_1924_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_consumers_1898_);
lean_inc(v_producers_1897_);
lean_dec(v___x_1896_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1924_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v___x_1903_; 
v___x_1903_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1897_);
if (!lean_is_scalar(v___x_1903_))
{
lean_object* v_val_1905_; lean_object* v___x_1907_; uint8_t v_isShared_1908_; uint8_t v_isSharedCheck_1923_; 
v_val_1905_ = lean_ctor_get(v___x_1903_, 0);
v_isSharedCheck_1923_ = !lean_is_exclusive(v___x_1903_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1907_ = v___x_1903_;
v_isShared_1908_ = v_isSharedCheck_1923_;
goto v_resetjp_1906_;
}
else
{
lean_inc(v_val_1905_);
lean_dec(v___x_1903_);
v___x_1907_ = lean_box(0);
v_isShared_1908_ = v_isSharedCheck_1923_;
goto v_resetjp_1906_;
}
v_resetjp_1906_:
{
lean_object* v_fst_1909_; lean_object* v_snd_1910_; lean_object* v_fst_1911_; lean_object* v_snd_1912_; lean_object* v___x_1914_; 
v_fst_1909_ = lean_ctor_get(v_val_1905_, 0);
lean_inc(v_fst_1909_);
v_snd_1910_ = lean_ctor_get(v_val_1905_, 1);
lean_inc(v_snd_1910_);
lean_dec(v_val_1905_);
v_fst_1911_ = lean_ctor_get(v_fst_1909_, 0);
lean_inc(v_fst_1911_);
v_snd_1912_ = lean_ctor_get(v_fst_1909_, 1);
lean_inc(v_snd_1912_);
lean_dec(v_fst_1909_);
if (v_isShared_1902_ == 0)
{
lean_ctor_set(v___x_1901_, 0, v_snd_1910_);
v___x_1914_ = v___x_1901_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_snd_1910_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v_consumers_1898_);
lean_ctor_set_uint8(v_reuseFailAlloc_1922_, sizeof(void*)*2, v_closed_1899_);
v___x_1914_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
lean_object* v___x_1915_; uint8_t v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1920_; 
v___x_1915_ = lean_st_ref_swap(v_a_1894_, v___x_1914_);
lean_dec(v___x_1915_);
v___x_1916_ = 1;
v___x_1917_ = lean_box(v___x_1916_);
v___x_1918_ = lean_io_promise_resolve(v___x_1917_, v_snd_1912_);
lean_dec(v_snd_1912_);
if (v_isShared_1908_ == 0)
{
lean_ctor_set(v___x_1907_, 0, v_fst_1911_);
v___x_1920_ = v___x_1907_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v_fst_1911_);
v___x_1920_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
return v___x_1920_;
}
}
}
}
else
{
lean_object* v___x_1904_; 
lean_del_object(v___x_1901_);
lean_dec_ref(v_consumers_1898_);
v___x_1904_ = lean_box(0);
return v___x_1904_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg___boxed(lean_object* v_a_1925_, lean_object* v___y_1926_){
_start:
{
lean_object* v_res_1927_; 
v_res_1927_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg(v_a_1925_);
lean_dec(v_a_1925_);
return v_res_1927_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0(lean_object* v_00_u03b1_1928_, lean_object* v_a_1929_){
_start:
{
lean_object* v___x_1931_; 
v___x_1931_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg(v_a_1929_);
return v___x_1931_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___boxed(lean_object* v_00_u03b1_1932_, lean_object* v_a_1933_, lean_object* v___y_1934_){
_start:
{
lean_object* v_res_1935_; 
v_res_1935_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0(v_00_u03b1_1932_, v_a_1933_);
lean_dec(v_a_1933_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg(lean_object* v_ch_1937_){
_start:
{
lean_object* v___f_1939_; lean_object* v___x_1940_; 
v___f_1939_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg___closed__0));
v___x_1940_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_1937_, v___f_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg___boxed(lean_object* v_ch_1941_, lean_object* v_a_1942_){
_start:
{
lean_object* v_res_1943_; 
v_res_1943_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg(v_ch_1941_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv(lean_object* v_00_u03b1_1944_, lean_object* v_ch_1945_){
_start:
{
lean_object* v___x_1947_; 
v___x_1947_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg(v_ch_1945_);
return v___x_1947_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___boxed(lean_object* v_00_u03b1_1948_, lean_object* v_ch_1949_, lean_object* v_a_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv(v_00_u03b1_1948_, v_ch_1949_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___lam__1(lean_object* v___y_1952_){
_start:
{
lean_object* v___x_1954_; lean_object* v___x_1955_; 
v___x_1954_ = lean_st_ref_get(v___y_1952_);
v___x_1955_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg(v___y_1952_);
if (!lean_is_scalar(v___x_1955_))
{
lean_object* v___x_1976_; 
lean_dec(v___x_1954_);
v___x_1976_ = lean_task_pure(v___x_1955_);
return v___x_1976_;
}
else
{
uint8_t v_closed_1956_; 
v_closed_1956_ = lean_ctor_get_uint8(v___x_1954_, sizeof(void*)*2);
if (v_closed_1956_ == 0)
{
lean_object* v_producers_1957_; lean_object* v_consumers_1958_; lean_object* v___x_1960_; uint8_t v_isShared_1961_; uint8_t v_isSharedCheck_1974_; 
v_producers_1957_ = lean_ctor_get(v___x_1954_, 0);
v_consumers_1958_ = lean_ctor_get(v___x_1954_, 1);
v_isSharedCheck_1974_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_1974_ == 0)
{
v___x_1960_ = v___x_1954_;
v_isShared_1961_ = v_isSharedCheck_1974_;
goto v_resetjp_1959_;
}
else
{
lean_inc(v_consumers_1958_);
lean_inc(v_producers_1957_);
lean_dec(v___x_1954_);
v___x_1960_ = lean_box(0);
v_isShared_1961_ = v_isSharedCheck_1974_;
goto v_resetjp_1959_;
}
v_resetjp_1959_:
{
lean_object* v___f_1962_; uint8_t v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1968_; 
v___f_1962_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1962_, 0, v___x_1955_);
v___x_1963_ = 1;
v___x_1964_ = lean_io_promise_new();
lean_inc(v___x_1964_);
v___x_1965_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1965_, 0, v___x_1964_);
v___x_1966_ = l_Std_Queue_enqueue___redArg(v___x_1965_, v_consumers_1958_);
if (v_isShared_1961_ == 0)
{
lean_ctor_set(v___x_1960_, 1, v___x_1966_);
v___x_1968_ = v___x_1960_;
goto v_reusejp_1967_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v_producers_1957_);
lean_ctor_set(v_reuseFailAlloc_1973_, 1, v___x_1966_);
lean_ctor_set_uint8(v_reuseFailAlloc_1973_, sizeof(void*)*2, v_closed_1956_);
v___x_1968_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1967_;
}
v_reusejp_1967_:
{
lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1969_ = lean_st_ref_swap(v___y_1952_, v___x_1968_);
lean_dec(v___x_1969_);
v___x_1970_ = lean_io_promise_result_opt(v___x_1964_);
lean_dec(v___x_1964_);
v___x_1971_ = lean_unsigned_to_nat(0u);
v___x_1972_ = lean_task_map(v___f_1962_, v___x_1970_, v___x_1971_, v___x_1963_);
return v___x_1972_;
}
}
}
else
{
lean_object* v___x_1975_; 
lean_dec(v___x_1954_);
v___x_1975_ = lean_task_pure(v___x_1955_);
return v___x_1975_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___lam__1___boxed(lean_object* v___y_1977_, lean_object* v___y_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___lam__1(v___y_1977_);
lean_dec(v___y_1977_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg(lean_object* v_ch_1981_){
_start:
{
lean_object* v___f_1983_; lean_object* v___x_1984_; 
v___f_1983_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___closed__0));
v___x_1984_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_1981_, v___f_1983_);
return v___x_1984_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___boxed(lean_object* v_ch_1985_, lean_object* v_a_1986_){
_start:
{
lean_object* v_res_1987_; 
v_res_1987_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg(v_ch_1985_);
return v_res_1987_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv(lean_object* v_00_u03b1_1988_, lean_object* v_ch_1989_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg(v_ch_1989_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___boxed(lean_object* v_00_u03b1_1992_, lean_object* v_ch_1993_, lean_object* v_a_1994_){
_start:
{
lean_object* v_res_1995_; 
v_res_1995_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv(v_00_u03b1_1992_, v_ch_1993_);
return v_res_1995_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0(lean_object* v_toApplicative_1996_, lean_object* v_a_1997_){
_start:
{
uint8_t v___y_1999_; lean_object* v_producers_2003_; uint8_t v_closed_2004_; uint8_t v___x_2005_; 
v_producers_2003_ = lean_ctor_get(v_a_1997_, 0);
v_closed_2004_ = lean_ctor_get_uint8(v_a_1997_, sizeof(void*)*2);
v___x_2005_ = l_Std_Queue_isEmpty___redArg(v_producers_2003_);
if (v___x_2005_ == 0)
{
uint8_t v___x_2006_; 
v___x_2006_ = 1;
v___y_1999_ = v___x_2006_;
goto v___jp_1998_;
}
else
{
v___y_1999_ = v_closed_2004_;
goto v___jp_1998_;
}
v___jp_1998_:
{
lean_object* v_toPure_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; 
v_toPure_2000_ = lean_ctor_get(v_toApplicative_1996_, 1);
lean_inc(v_toPure_2000_);
lean_dec_ref(v_toApplicative_1996_);
v___x_2001_ = lean_box(v___y_1999_);
v___x_2002_ = lean_apply_2(v_toPure_2000_, lean_box(0), v___x_2001_);
return v___x_2002_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_2007_, lean_object* v_a_2008_){
_start:
{
lean_object* v_res_2009_; 
v_res_2009_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0(v_toApplicative_2007_, v_a_2008_);
lean_dec_ref(v_a_2008_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg(lean_object* v_inst_2010_, lean_object* v_inst_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_toApplicative_2013_; lean_object* v_toBind_2014_; lean_object* v___f_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; 
v_toApplicative_2013_ = lean_ctor_get(v_inst_2010_, 0);
lean_inc_ref(v_toApplicative_2013_);
v_toBind_2014_ = lean_ctor_get(v_inst_2010_, 1);
lean_inc(v_toBind_2014_);
lean_dec_ref(v_inst_2010_);
v___f_2015_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2015_, 0, v_toApplicative_2013_);
lean_inc(v_a_2012_);
v___x_2016_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2016_, 0, lean_box(0));
lean_closure_set(v___x_2016_, 1, lean_box(0));
lean_closure_set(v___x_2016_, 2, v_a_2012_);
v___x_2017_ = lean_apply_2(v_inst_2011_, lean_box(0), v___x_2016_);
v___x_2018_ = lean_apply_4(v_toBind_2014_, lean_box(0), lean_box(0), v___x_2017_, v___f_2015_);
return v___x_2018_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___boxed(lean_object* v_inst_2019_, lean_object* v_inst_2020_, lean_object* v_a_2021_){
_start:
{
lean_object* v_res_2022_; 
v_res_2022_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg(v_inst_2019_, v_inst_2020_, v_a_2021_);
lean_dec(v_a_2021_);
return v_res_2022_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27(lean_object* v_m_2023_, lean_object* v_00_u03b1_2024_, lean_object* v_inst_2025_, lean_object* v_inst_2026_, lean_object* v_a_2027_){
_start:
{
lean_object* v_toApplicative_2028_; lean_object* v_toBind_2029_; lean_object* v___f_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; 
v_toApplicative_2028_ = lean_ctor_get(v_inst_2025_, 0);
lean_inc_ref(v_toApplicative_2028_);
v_toBind_2029_ = lean_ctor_get(v_inst_2025_, 1);
lean_inc(v_toBind_2029_);
lean_dec_ref(v_inst_2025_);
v___f_2030_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2030_, 0, v_toApplicative_2028_);
lean_inc(v_a_2027_);
v___x_2031_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2031_, 0, lean_box(0));
lean_closure_set(v___x_2031_, 1, lean_box(0));
lean_closure_set(v___x_2031_, 2, v_a_2027_);
v___x_2032_ = lean_apply_2(v_inst_2026_, lean_box(0), v___x_2031_);
v___x_2033_ = lean_apply_4(v_toBind_2029_, lean_box(0), lean_box(0), v___x_2032_, v___f_2030_);
return v___x_2033_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___boxed(lean_object* v_m_2034_, lean_object* v_00_u03b1_2035_, lean_object* v_inst_2036_, lean_object* v_inst_2037_, lean_object* v_a_2038_){
_start:
{
lean_object* v_res_2039_; 
v_res_2039_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27(v_m_2034_, v_00_u03b1_2035_, v_inst_2036_, v_inst_2037_, v_a_2038_);
lean_dec(v_a_2038_);
return v_res_2039_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1(lean_object* v_snd_2040_, lean_object* v___f_2041_, lean_object* v_x_2042_){
_start:
{
if (lean_ptr_tag(v_x_2042_) == 0)
{
lean_object* v_a_2044_; lean_object* v___x_2046_; uint8_t v_isShared_2047_; uint8_t v_isSharedCheck_2052_; 
lean_dec_ref(v___f_2041_);
v_a_2044_ = lean_ctor_get(v_x_2042_, 0);
v_isSharedCheck_2052_ = !lean_is_exclusive(v_x_2042_);
if (v_isSharedCheck_2052_ == 0)
{
v___x_2046_ = v_x_2042_;
v_isShared_2047_ = v_isSharedCheck_2052_;
goto v_resetjp_2045_;
}
else
{
lean_inc(v_a_2044_);
lean_dec(v_x_2042_);
v___x_2046_ = lean_box(0);
v_isShared_2047_ = v_isSharedCheck_2052_;
goto v_resetjp_2045_;
}
v_resetjp_2045_:
{
lean_object* v___x_2049_; 
if (v_isShared_2047_ == 0)
{
v___x_2049_ = v___x_2046_;
goto v_reusejp_2048_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2051_, 0, v_a_2044_);
v___x_2049_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2048_;
}
v_reusejp_2048_:
{
lean_object* v___x_2050_; 
v___x_2050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2050_, 0, v___x_2049_);
return v___x_2050_;
}
}
}
else
{
lean_object* v___x_2054_; uint8_t v_isShared_2055_; uint8_t v_isSharedCheck_2066_; 
v_isSharedCheck_2066_ = !lean_is_exclusive(v_x_2042_);
if (v_isSharedCheck_2066_ == 0)
{
lean_object* v_unused_2067_; 
v_unused_2067_ = lean_ctor_get(v_x_2042_, 0);
lean_dec(v_unused_2067_);
v___x_2054_ = v_x_2042_;
v_isShared_2055_ = v_isSharedCheck_2066_;
goto v_resetjp_2053_;
}
else
{
lean_dec(v_x_2042_);
v___x_2054_ = lean_box(0);
v_isShared_2055_ = v_isSharedCheck_2066_;
goto v_resetjp_2053_;
}
v_resetjp_2053_:
{
uint8_t v___x_2056_; lean_object* v___x_2057_; uint8_t v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2062_; 
v___x_2056_ = 1;
v___x_2057_ = lean_unsigned_to_nat(0u);
v___x_2058_ = 0;
v___x_2059_ = lean_box(v___x_2056_);
v___x_2060_ = lean_io_promise_resolve(v___x_2059_, v_snd_2040_);
if (v_isShared_2055_ == 0)
{
lean_ctor_set(v___x_2054_, 0, v___x_2060_);
v___x_2062_ = v___x_2054_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v___x_2060_);
v___x_2062_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2063_, 0, v___x_2062_);
v___x_2064_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2057_, v___x_2058_, v___x_2063_, v___f_2041_);
return v___x_2064_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1___boxed(lean_object* v_snd_2068_, lean_object* v___f_2069_, lean_object* v_x_2070_, lean_object* v___y_2071_){
_start:
{
lean_object* v_res_2072_; 
v_res_2072_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1(v_snd_2068_, v___f_2069_, v_x_2070_);
lean_dec(v_snd_2068_);
return v_res_2072_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0(lean_object* v_a_2073_, lean_object* v_x_2074_){
_start:
{
if (lean_ptr_tag(v_x_2074_) == 0)
{
lean_object* v_a_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2084_; 
v_a_2076_ = lean_ctor_get(v_x_2074_, 0);
v_isSharedCheck_2084_ = !lean_is_exclusive(v_x_2074_);
if (v_isSharedCheck_2084_ == 0)
{
v___x_2078_ = v_x_2074_;
v_isShared_2079_ = v_isSharedCheck_2084_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_a_2076_);
lean_dec(v_x_2074_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2084_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2081_; 
if (v_isShared_2079_ == 0)
{
v___x_2081_ = v___x_2078_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v_a_2076_);
v___x_2081_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
lean_object* v___x_2082_; 
v___x_2082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2081_);
return v___x_2082_;
}
}
}
else
{
lean_object* v_a_2085_; lean_object* v_producers_2086_; lean_object* v_consumers_2087_; uint8_t v_closed_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2109_; 
v_a_2085_ = lean_ctor_get(v_x_2074_, 0);
lean_inc(v_a_2085_);
lean_dec_ref_known(v_x_2074_, 1);
v_producers_2086_ = lean_ctor_get(v_a_2085_, 0);
v_consumers_2087_ = lean_ctor_get(v_a_2085_, 1);
v_closed_2088_ = lean_ctor_get_uint8(v_a_2085_, sizeof(void*)*2);
v_isSharedCheck_2109_ = !lean_is_exclusive(v_a_2085_);
if (v_isSharedCheck_2109_ == 0)
{
v___x_2090_ = v_a_2085_;
v_isShared_2091_ = v_isSharedCheck_2109_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_consumers_2087_);
lean_inc(v_producers_2086_);
lean_dec(v_a_2085_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2109_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2092_; 
v___x_2092_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_2086_);
if (!lean_is_scalar(v___x_2092_))
{
lean_object* v_val_2094_; lean_object* v_fst_2095_; lean_object* v_snd_2096_; lean_object* v_fst_2097_; lean_object* v_snd_2098_; lean_object* v___f_2099_; lean_object* v___f_2100_; lean_object* v___x_2102_; 
v_val_2094_ = lean_ctor_get(v___x_2092_, 0);
lean_inc(v_val_2094_);
lean_dec_ref_known(v___x_2092_, 1);
v_fst_2095_ = lean_ctor_get(v_val_2094_, 0);
lean_inc(v_fst_2095_);
v_snd_2096_ = lean_ctor_get(v_val_2094_, 1);
lean_inc(v_snd_2096_);
lean_dec(v_val_2094_);
v_fst_2097_ = lean_ctor_get(v_fst_2095_, 0);
lean_inc(v_fst_2097_);
v_snd_2098_ = lean_ctor_get(v_fst_2095_, 1);
lean_inc(v_snd_2098_);
lean_dec(v_fst_2095_);
v___f_2099_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2099_, 0, v_fst_2097_);
v___f_2100_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2100_, 0, v_snd_2098_);
lean_closure_set(v___f_2100_, 1, v___f_2099_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set(v___x_2090_, 0, v_snd_2096_);
v___x_2102_ = v___x_2090_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v_snd_2096_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v_consumers_2087_);
lean_ctor_set_uint8(v_reuseFailAlloc_2108_, sizeof(void*)*2, v_closed_2088_);
v___x_2102_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
lean_object* v___x_2103_; uint8_t v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; 
v___x_2103_ = lean_unsigned_to_nat(0u);
v___x_2104_ = 0;
v___x_2105_ = lean_st_ref_swap(v_a_2073_, v___x_2102_);
lean_dec(v___x_2105_);
v___x_2106_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
v___x_2107_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2103_, v___x_2104_, v___x_2106_, v___f_2100_);
return v___x_2107_;
}
}
else
{
lean_object* v___x_2093_; 
lean_del_object(v___x_2090_);
lean_dec_ref(v_consumers_2087_);
v___x_2093_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__1));
return v___x_2093_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0___boxed(lean_object* v_a_2110_, lean_object* v_x_2111_, lean_object* v___y_2112_){
_start:
{
lean_object* v_res_2113_; 
v_res_2113_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0(v_a_2110_, v_x_2111_);
lean_dec(v_a_2110_);
return v_res_2113_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(lean_object* v_a_2114_){
_start:
{
lean_object* v___f_2116_; lean_object* v___x_2117_; uint8_t v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; 
lean_inc(v_a_2114_);
v___f_2116_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2116_, 0, v_a_2114_);
v___x_2117_ = lean_unsigned_to_nat(0u);
v___x_2118_ = 0;
v___x_2119_ = lean_st_ref_get(v_a_2114_);
v___x_2120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2119_);
v___x_2121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2120_);
v___x_2122_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2117_, v___x_2118_, v___x_2121_, v___f_2116_);
return v___x_2122_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___boxed(lean_object* v_a_2123_, lean_object* v___y_2124_){
_start:
{
lean_object* v_res_2125_; 
v_res_2125_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(v_a_2123_);
lean_dec(v_a_2123_);
return v_res_2125_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0(lean_object* v_00_u03b1_2126_, lean_object* v_a_2127_){
_start:
{
lean_object* v___x_2129_; 
v___x_2129_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(v_a_2127_);
return v___x_2129_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_2130_, lean_object* v_a_2131_, lean_object* v___y_2132_){
_start:
{
lean_object* v_res_2133_; 
v_res_2133_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0(v_00_u03b1_2130_, v_a_2131_);
lean_dec(v_a_2131_);
return v_res_2133_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1(lean_object* v_lose_2134_, lean_object* v___y_2135_, lean_object* v___f_2136_, lean_object* v_x_2137_){
_start:
{
if (lean_ptr_tag(v_x_2137_) == 0)
{
lean_object* v_a_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2147_; 
lean_dec_ref(v___f_2136_);
lean_dec_ref(v_lose_2134_);
v_a_2139_ = lean_ctor_get(v_x_2137_, 0);
v_isSharedCheck_2147_ = !lean_is_exclusive(v_x_2137_);
if (v_isSharedCheck_2147_ == 0)
{
v___x_2141_ = v_x_2137_;
v_isShared_2142_ = v_isSharedCheck_2147_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_a_2139_);
lean_dec(v_x_2137_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2147_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v___x_2144_; 
if (v_isShared_2142_ == 0)
{
v___x_2144_ = v___x_2141_;
goto v_reusejp_2143_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v_a_2139_);
v___x_2144_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2143_;
}
v_reusejp_2143_:
{
lean_object* v___x_2145_; 
v___x_2145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2144_);
return v___x_2145_;
}
}
}
else
{
lean_object* v_a_2148_; uint8_t v___x_2149_; 
v_a_2148_ = lean_ctor_get(v_x_2137_, 0);
lean_inc(v_a_2148_);
lean_dec_ref_known(v_x_2137_, 1);
v___x_2149_ = lean_unbox(v_a_2148_);
lean_dec(v_a_2148_);
if (v___x_2149_ == 0)
{
lean_object* v___x_2150_; 
lean_dec_ref(v___f_2136_);
lean_inc(v___y_2135_);
v___x_2150_ = lean_apply_2(v_lose_2134_, v___y_2135_, lean_box(0));
return v___x_2150_;
}
else
{
lean_object* v___x_2151_; uint8_t v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; 
lean_dec_ref(v_lose_2134_);
v___x_2151_ = lean_unsigned_to_nat(0u);
v___x_2152_ = 0;
v___x_2153_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(v___y_2135_);
v___x_2154_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2151_, v___x_2152_, v___x_2153_, v___f_2136_);
return v___x_2154_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1___boxed(lean_object* v_lose_2155_, lean_object* v___y_2156_, lean_object* v___f_2157_, lean_object* v_x_2158_, lean_object* v___y_2159_){
_start:
{
lean_object* v_res_2160_; 
v_res_2160_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1(v_lose_2155_, v___y_2156_, v___f_2157_, v_x_2158_);
lean_dec(v___y_2156_);
return v_res_2160_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg(lean_object* v_w_2161_, lean_object* v_lose_2162_, lean_object* v___y_2163_){
_start:
{
lean_object* v_finished_2165_; lean_object* v_promise_2166_; lean_object* v___f_2167_; lean_object* v___f_2168_; lean_object* v___x_2169_; uint8_t v___x_2170_; lean_object* v___x_2171_; uint8_t v___y_2173_; uint8_t v___x_2181_; 
v_finished_2165_ = lean_ctor_get(v_w_2161_, 0);
lean_inc(v_finished_2165_);
v_promise_2166_ = lean_ctor_get(v_w_2161_, 1);
lean_inc(v_promise_2166_);
lean_dec_ref(v_w_2161_);
v___f_2167_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2167_, 0, v_promise_2166_);
lean_inc(v___y_2163_);
v___f_2168_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_2168_, 0, v_lose_2162_);
lean_closure_set(v___f_2168_, 1, v___y_2163_);
lean_closure_set(v___f_2168_, 2, v___f_2167_);
v___x_2169_ = lean_unsigned_to_nat(0u);
v___x_2170_ = 0;
v___x_2171_ = lean_st_ref_take(v_finished_2165_);
v___x_2181_ = lean_unbox(v___x_2171_);
lean_dec(v___x_2171_);
if (v___x_2181_ == 0)
{
uint8_t v___x_2182_; 
v___x_2182_ = 1;
v___y_2173_ = v___x_2182_;
goto v___jp_2172_;
}
else
{
v___y_2173_ = v___x_2170_;
goto v___jp_2172_;
}
v___jp_2172_:
{
uint8_t v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2174_ = 1;
v___x_2175_ = lean_box(v___x_2174_);
v___x_2176_ = lean_st_ref_put(v_finished_2165_, v___x_2175_);
lean_dec(v_finished_2165_);
v___x_2177_ = lean_box(v___y_2173_);
v___x_2178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2178_, 0, v___x_2177_);
v___x_2179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2179_, 0, v___x_2178_);
v___x_2180_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2169_, v___x_2170_, v___x_2179_, v___f_2168_);
return v___x_2180_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___boxed(lean_object* v_w_2183_, lean_object* v_lose_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_){
_start:
{
lean_object* v_res_2187_; 
v_res_2187_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg(v_w_2183_, v_lose_2184_, v___y_2185_);
lean_dec(v___y_2185_);
return v_res_2187_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1(lean_object* v_00_u03b1_2188_, lean_object* v_w_2189_, lean_object* v_lose_2190_, lean_object* v___y_2191_){
_start:
{
lean_object* v___x_2193_; 
v___x_2193_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg(v_w_2189_, v_lose_2190_, v___y_2191_);
return v___x_2193_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___boxed(lean_object* v_00_u03b1_2194_, lean_object* v_w_2195_, lean_object* v_lose_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_){
_start:
{
lean_object* v_res_2199_; 
v_res_2199_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1(v_00_u03b1_2194_, v_w_2195_, v_lose_2196_, v___y_2197_);
lean_dec(v___y_2197_);
return v_res_2199_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__1(lean_object* v_x_2200_){
_start:
{
uint8_t v___y_2203_; 
if (lean_ptr_tag(v_x_2200_) == 0)
{
lean_object* v_a_2207_; lean_object* v___x_2209_; uint8_t v_isShared_2210_; uint8_t v_isSharedCheck_2215_; 
v_a_2207_ = lean_ctor_get(v_x_2200_, 0);
v_isSharedCheck_2215_ = !lean_is_exclusive(v_x_2200_);
if (v_isSharedCheck_2215_ == 0)
{
v___x_2209_ = v_x_2200_;
v_isShared_2210_ = v_isSharedCheck_2215_;
goto v_resetjp_2208_;
}
else
{
lean_inc(v_a_2207_);
lean_dec(v_x_2200_);
v___x_2209_ = lean_box(0);
v_isShared_2210_ = v_isSharedCheck_2215_;
goto v_resetjp_2208_;
}
v_resetjp_2208_:
{
lean_object* v___x_2212_; 
if (v_isShared_2210_ == 0)
{
v___x_2212_ = v___x_2209_;
goto v_reusejp_2211_;
}
else
{
lean_object* v_reuseFailAlloc_2214_; 
v_reuseFailAlloc_2214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2214_, 0, v_a_2207_);
v___x_2212_ = v_reuseFailAlloc_2214_;
goto v_reusejp_2211_;
}
v_reusejp_2211_:
{
lean_object* v___x_2213_; 
v___x_2213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2212_);
return v___x_2213_;
}
}
}
else
{
lean_object* v_a_2216_; lean_object* v_producers_2217_; uint8_t v_closed_2218_; uint8_t v___x_2219_; 
v_a_2216_ = lean_ctor_get(v_x_2200_, 0);
lean_inc(v_a_2216_);
lean_dec_ref_known(v_x_2200_, 1);
v_producers_2217_ = lean_ctor_get(v_a_2216_, 0);
lean_inc_ref(v_producers_2217_);
v_closed_2218_ = lean_ctor_get_uint8(v_a_2216_, sizeof(void*)*2);
lean_dec(v_a_2216_);
v___x_2219_ = l_Std_Queue_isEmpty___redArg(v_producers_2217_);
lean_dec_ref(v_producers_2217_);
if (v___x_2219_ == 0)
{
uint8_t v___x_2220_; 
v___x_2220_ = 1;
v___y_2203_ = v___x_2220_;
goto v___jp_2202_;
}
else
{
v___y_2203_ = v_closed_2218_;
goto v___jp_2202_;
}
}
v___jp_2202_:
{
lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; 
v___x_2204_ = lean_box(v___y_2203_);
v___x_2205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2204_);
v___x_2206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2206_, 0, v___x_2205_);
return v___x_2206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__1___boxed(lean_object* v_x_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__1(v_x_2221_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2(lean_object* v___y_2224_, lean_object* v_waiter_2225_, lean_object* v_x_2226_){
_start:
{
if (lean_ptr_tag(v_x_2226_) == 0)
{
lean_object* v_a_2228_; lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2236_; 
lean_dec_ref(v_waiter_2225_);
v_a_2228_ = lean_ctor_get(v_x_2226_, 0);
v_isSharedCheck_2236_ = !lean_is_exclusive(v_x_2226_);
if (v_isSharedCheck_2236_ == 0)
{
v___x_2230_ = v_x_2226_;
v_isShared_2231_ = v_isSharedCheck_2236_;
goto v_resetjp_2229_;
}
else
{
lean_inc(v_a_2228_);
lean_dec(v_x_2226_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2236_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
lean_object* v___x_2233_; 
if (v_isShared_2231_ == 0)
{
v___x_2233_ = v___x_2230_;
goto v_reusejp_2232_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v_a_2228_);
v___x_2233_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2232_;
}
v_reusejp_2232_:
{
lean_object* v___x_2234_; 
v___x_2234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2233_);
return v___x_2234_;
}
}
}
else
{
lean_object* v_a_2237_; uint8_t v___x_2238_; 
v_a_2237_ = lean_ctor_get(v_x_2226_, 0);
lean_inc(v_a_2237_);
lean_dec_ref_known(v_x_2226_, 1);
v___x_2238_ = lean_unbox(v_a_2237_);
lean_dec(v_a_2237_);
if (v___x_2238_ == 0)
{
lean_object* v___x_2239_; lean_object* v_producers_2240_; lean_object* v_consumers_2241_; uint8_t v_closed_2242_; lean_object* v___x_2244_; uint8_t v_isShared_2245_; uint8_t v_isSharedCheck_2253_; 
v___x_2239_ = lean_st_ref_take(v___y_2224_);
v_producers_2240_ = lean_ctor_get(v___x_2239_, 0);
v_consumers_2241_ = lean_ctor_get(v___x_2239_, 1);
v_closed_2242_ = lean_ctor_get_uint8(v___x_2239_, sizeof(void*)*2);
v_isSharedCheck_2253_ = !lean_is_exclusive(v___x_2239_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2244_ = v___x_2239_;
v_isShared_2245_ = v_isSharedCheck_2253_;
goto v_resetjp_2243_;
}
else
{
lean_inc(v_consumers_2241_);
lean_inc(v_producers_2240_);
lean_dec(v___x_2239_);
v___x_2244_ = lean_box(0);
v_isShared_2245_ = v_isSharedCheck_2253_;
goto v_resetjp_2243_;
}
v_resetjp_2243_:
{
lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2249_; 
v___x_2246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2246_, 0, v_waiter_2225_);
v___x_2247_ = l_Std_Queue_enqueue___redArg(v___x_2246_, v_consumers_2241_);
if (v_isShared_2245_ == 0)
{
lean_ctor_set(v___x_2244_, 1, v___x_2247_);
v___x_2249_ = v___x_2244_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_producers_2240_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v___x_2247_);
lean_ctor_set_uint8(v_reuseFailAlloc_2252_, sizeof(void*)*2, v_closed_2242_);
v___x_2249_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2250_ = lean_st_ref_put(v___y_2224_, v___x_2249_);
v___x_2251_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_2251_;
}
}
}
else
{
lean_object* v_lose_2254_; lean_object* v___x_2255_; 
v_lose_2254_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___closed__0));
v___x_2255_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg(v_waiter_2225_, v_lose_2254_, v___y_2224_);
return v___x_2255_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2___boxed(lean_object* v___y_2256_, lean_object* v_waiter_2257_, lean_object* v_x_2258_, lean_object* v___y_2259_){
_start:
{
lean_object* v_res_2260_; 
v_res_2260_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2(v___y_2256_, v_waiter_2257_, v_x_2258_);
lean_dec(v___y_2256_);
return v_res_2260_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0(lean_object* v_waiter_2261_, lean_object* v___f_2262_, lean_object* v___y_2263_){
_start:
{
lean_object* v___f_2265_; lean_object* v___x_2266_; uint8_t v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; 
lean_inc(v___y_2263_);
v___f_2265_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2265_, 0, v___y_2263_);
lean_closure_set(v___f_2265_, 1, v_waiter_2261_);
v___x_2266_ = lean_unsigned_to_nat(0u);
v___x_2267_ = 0;
v___x_2268_ = lean_st_ref_get(v___y_2263_);
v___x_2269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2268_);
v___x_2270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2270_, 0, v___x_2269_);
v___x_2271_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2266_, v___x_2267_, v___x_2270_, v___f_2262_);
v___x_2272_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2266_, v___x_2267_, v___x_2271_, v___f_2265_);
return v___x_2272_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0___boxed(lean_object* v_waiter_2273_, lean_object* v___f_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_){
_start:
{
lean_object* v_res_2277_; 
v_res_2277_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0(v_waiter_2273_, v___f_2274_, v___y_2275_);
lean_dec(v___y_2275_);
return v_res_2277_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3(lean_object* v___f_2278_, lean_object* v_ch_2279_, lean_object* v_waiter_2280_){
_start:
{
lean_object* v___f_2282_; lean_object* v___x_2283_; 
v___f_2282_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2282_, 0, v_waiter_2280_);
lean_closure_set(v___f_2282_, 1, v___f_2278_);
v___x_2283_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(v_ch_2279_, v___f_2282_);
return v___x_2283_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3___boxed(lean_object* v___f_2284_, lean_object* v_ch_2285_, lean_object* v_waiter_2286_, lean_object* v___y_2287_){
_start:
{
lean_object* v_res_2288_; 
v_res_2288_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3(v___f_2284_, v_ch_2285_, v_waiter_2286_);
return v_res_2288_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5(lean_object* v___y_2289_, lean_object* v___f_2290_, lean_object* v_x_2291_){
_start:
{
if (lean_ptr_tag(v_x_2291_) == 0)
{
lean_object* v_a_2293_; lean_object* v___x_2295_; uint8_t v_isShared_2296_; uint8_t v_isSharedCheck_2301_; 
lean_dec_ref(v___f_2290_);
v_a_2293_ = lean_ctor_get(v_x_2291_, 0);
v_isSharedCheck_2301_ = !lean_is_exclusive(v_x_2291_);
if (v_isSharedCheck_2301_ == 0)
{
v___x_2295_ = v_x_2291_;
v_isShared_2296_ = v_isSharedCheck_2301_;
goto v_resetjp_2294_;
}
else
{
lean_inc(v_a_2293_);
lean_dec(v_x_2291_);
v___x_2295_ = lean_box(0);
v_isShared_2296_ = v_isSharedCheck_2301_;
goto v_resetjp_2294_;
}
v_resetjp_2294_:
{
lean_object* v___x_2298_; 
if (v_isShared_2296_ == 0)
{
v___x_2298_ = v___x_2295_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v_a_2293_);
v___x_2298_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
lean_object* v___x_2299_; 
v___x_2299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2299_, 0, v___x_2298_);
return v___x_2299_;
}
}
}
else
{
lean_object* v_a_2302_; uint8_t v___x_2303_; 
v_a_2302_ = lean_ctor_get(v_x_2291_, 0);
lean_inc(v_a_2302_);
lean_dec_ref_known(v_x_2291_, 1);
v___x_2303_ = lean_unbox(v_a_2302_);
lean_dec(v_a_2302_);
if (v___x_2303_ == 0)
{
lean_object* v___x_2304_; 
lean_dec_ref(v___f_2290_);
v___x_2304_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__1));
return v___x_2304_;
}
else
{
lean_object* v___x_2305_; uint8_t v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; 
v___x_2305_ = lean_unsigned_to_nat(0u);
v___x_2306_ = 0;
v___x_2307_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(v___y_2289_);
v___x_2308_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2305_, v___x_2306_, v___x_2307_, v___f_2290_);
return v___x_2308_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5___boxed(lean_object* v___y_2309_, lean_object* v___f_2310_, lean_object* v_x_2311_, lean_object* v___y_2312_){
_start:
{
lean_object* v_res_2313_; 
v_res_2313_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5(v___y_2309_, v___f_2310_, v_x_2311_);
lean_dec(v___y_2309_);
return v_res_2313_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__4(lean_object* v___f_2314_, lean_object* v___f_2315_, lean_object* v___y_2316_){
_start:
{
lean_object* v___f_2318_; lean_object* v___x_2319_; uint8_t v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; 
lean_inc(v___y_2316_);
v___f_2318_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5___boxed), 4, 2);
lean_closure_set(v___f_2318_, 0, v___y_2316_);
lean_closure_set(v___f_2318_, 1, v___f_2314_);
v___x_2319_ = lean_unsigned_to_nat(0u);
v___x_2320_ = 0;
v___x_2321_ = lean_st_ref_get(v___y_2316_);
v___x_2322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2322_, 0, v___x_2321_);
v___x_2323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2323_, 0, v___x_2322_);
v___x_2324_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2319_, v___x_2320_, v___x_2323_, v___f_2315_);
v___x_2325_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2319_, v___x_2320_, v___x_2324_, v___f_2318_);
return v___x_2325_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__4___boxed(lean_object* v___f_2326_, lean_object* v___f_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_){
_start:
{
lean_object* v_res_2330_; 
v_res_2330_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__4(v___f_2326_, v___f_2327_, v___y_2328_);
lean_dec(v___y_2328_);
return v_res_2330_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6(lean_object* v_producers_2331_, uint8_t v_closed_2332_, lean_object* v___y_2333_, lean_object* v_x_2334_){
_start:
{
if (lean_ptr_tag(v_x_2334_) == 0)
{
lean_object* v_a_2336_; lean_object* v___x_2338_; uint8_t v_isShared_2339_; uint8_t v_isSharedCheck_2344_; 
lean_dec_ref(v_producers_2331_);
v_a_2336_ = lean_ctor_get(v_x_2334_, 0);
v_isSharedCheck_2344_ = !lean_is_exclusive(v_x_2334_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2338_ = v_x_2334_;
v_isShared_2339_ = v_isSharedCheck_2344_;
goto v_resetjp_2337_;
}
else
{
lean_inc(v_a_2336_);
lean_dec(v_x_2334_);
v___x_2338_ = lean_box(0);
v_isShared_2339_ = v_isSharedCheck_2344_;
goto v_resetjp_2337_;
}
v_resetjp_2337_:
{
lean_object* v___x_2341_; 
if (v_isShared_2339_ == 0)
{
v___x_2341_ = v___x_2338_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v_a_2336_);
v___x_2341_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
lean_object* v___x_2342_; 
v___x_2342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2341_);
return v___x_2342_;
}
}
}
else
{
lean_object* v_a_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; 
v_a_2345_ = lean_ctor_get(v_x_2334_, 0);
lean_inc(v_a_2345_);
lean_dec_ref_known(v_x_2334_, 1);
v___x_2346_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2346_, 0, v_producers_2331_);
lean_ctor_set(v___x_2346_, 1, v_a_2345_);
lean_ctor_set_uint8(v___x_2346_, sizeof(void*)*2, v_closed_2332_);
v___x_2347_ = lean_st_ref_swap(v___y_2333_, v___x_2346_);
lean_dec(v___x_2347_);
v___x_2348_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_2348_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6___boxed(lean_object* v_producers_2349_, lean_object* v_closed_2350_, lean_object* v___y_2351_, lean_object* v_x_2352_, lean_object* v___y_2353_){
_start:
{
uint8_t v_closed_boxed_2354_; lean_object* v_res_2355_; 
v_closed_boxed_2354_ = lean_unbox(v_closed_2350_);
v_res_2355_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6(v_producers_2349_, v_closed_boxed_2354_, v___y_2351_, v_x_2352_);
lean_dec(v___y_2351_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v_tail_2356_, lean_object* v_x_2357_, lean_object* v_head_2358_, lean_object* v_x_2359_, lean_object* v___y_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0(v_tail_2356_, v_x_2357_, v_head_2358_, v_x_2359_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(lean_object* v_x_2362_, lean_object* v_x_2363_){
_start:
{
if (!lean_is_scalar(v_x_2362_))
{
lean_object* v_head_2367_; lean_object* v_tail_2368_; lean_object* v___f_2369_; lean_object* v___x_2370_; uint8_t v___x_2371_; 
v_head_2367_ = lean_ctor_get(v_x_2362_, 0);
lean_inc_n(v_head_2367_, 2);
v_tail_2368_ = lean_ctor_get(v_x_2362_, 1);
lean_inc(v_tail_2368_);
lean_dec_ref_known(v_x_2362_, 2);
v___f_2369_ = lean_alloc_closure((void*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_2369_, 0, v_tail_2368_);
lean_closure_set(v___f_2369_, 1, v_x_2363_);
lean_closure_set(v___f_2369_, 2, v_head_2367_);
v___x_2370_ = lean_unsigned_to_nat(0u);
v___x_2371_ = 0;
if (lean_obj_tag(v_head_2367_) == 0)
{
lean_object* v___x_2372_; lean_object* v___x_2373_; 
lean_dec_ref_known(v_head_2367_, 1);
v___x_2372_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__1));
v___x_2373_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2370_, v___x_2371_, v___x_2372_, v___f_2369_);
return v___x_2373_;
}
else
{
lean_object* v_finished_2374_; lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2387_; 
v_finished_2374_ = lean_ctor_get(v_head_2367_, 0);
v_isSharedCheck_2387_ = !lean_is_exclusive(v_head_2367_);
if (v_isSharedCheck_2387_ == 0)
{
v___x_2376_ = v_head_2367_;
v_isShared_2377_ = v_isSharedCheck_2387_;
goto v_resetjp_2375_;
}
else
{
lean_inc(v_finished_2374_);
lean_dec(v_head_2367_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2387_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
lean_object* v_finished_2378_; lean_object* v___f_2379_; lean_object* v___x_2380_; lean_object* v___x_2382_; 
v_finished_2378_ = lean_ctor_get(v_finished_2374_, 0);
lean_inc(v_finished_2378_);
lean_dec_ref(v_finished_2374_);
v___f_2379_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__2));
v___x_2380_ = lean_st_ref_get(v_finished_2378_);
lean_dec(v_finished_2378_);
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 0, v___x_2380_);
v___x_2382_ = v___x_2376_;
goto v_reusejp_2381_;
}
else
{
lean_object* v_reuseFailAlloc_2386_; 
v_reuseFailAlloc_2386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2386_, 0, v___x_2380_);
v___x_2382_ = v_reuseFailAlloc_2386_;
goto v_reusejp_2381_;
}
v_reusejp_2381_:
{
lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
v___x_2383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2383_, 0, v___x_2382_);
v___x_2384_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2370_, v___x_2371_, v___x_2383_, v___f_2379_);
v___x_2385_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2370_, v___x_2371_, v___x_2384_, v___f_2369_);
return v___x_2385_;
}
}
}
}
else
{
lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2365_, 0, v_x_2363_);
v___x_2366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2366_, 0, v___x_2365_);
return v___x_2366_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0(lean_object* v_tail_2388_, lean_object* v_x_2389_, lean_object* v_head_2390_, lean_object* v_x_2391_){
_start:
{
if (lean_ptr_tag(v_x_2391_) == 0)
{
lean_object* v_a_2393_; lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2401_; 
lean_dec_ref(v_head_2390_);
lean_dec(v_x_2389_);
lean_dec(v_tail_2388_);
v_a_2393_ = lean_ctor_get(v_x_2391_, 0);
v_isSharedCheck_2401_ = !lean_is_exclusive(v_x_2391_);
if (v_isSharedCheck_2401_ == 0)
{
v___x_2395_ = v_x_2391_;
v_isShared_2396_ = v_isSharedCheck_2401_;
goto v_resetjp_2394_;
}
else
{
lean_inc(v_a_2393_);
lean_dec(v_x_2391_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2401_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v___x_2398_; 
if (v_isShared_2396_ == 0)
{
v___x_2398_ = v___x_2395_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v_a_2393_);
v___x_2398_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
lean_object* v___x_2399_; 
v___x_2399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2399_, 0, v___x_2398_);
return v___x_2399_;
}
}
}
else
{
lean_object* v_a_2402_; uint8_t v___x_2403_; 
v_a_2402_ = lean_ctor_get(v_x_2391_, 0);
lean_inc(v_a_2402_);
lean_dec_ref_known(v_x_2391_, 1);
v___x_2403_ = lean_unbox(v_a_2402_);
lean_dec(v_a_2402_);
if (v___x_2403_ == 0)
{
lean_object* v___x_2404_; 
lean_dec_ref(v_head_2390_);
v___x_2404_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_tail_2388_, v_x_2389_);
return v___x_2404_;
}
else
{
lean_object* v___x_2405_; lean_object* v___x_2406_; 
v___x_2405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2405_, 0, v_head_2390_);
lean_ctor_set(v___x_2405_, 1, v_x_2389_);
v___x_2406_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_tail_2388_, v___x_2405_);
return v___x_2406_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___boxed(lean_object* v_x_2407_, lean_object* v_x_2408_, lean_object* v___y_2409_){
_start:
{
lean_object* v_res_2410_; 
v_res_2410_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_x_2407_, v_x_2408_);
return v_res_2410_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3(lean_object* v___x_2411_, lean_object* v_eList_2412_, lean_object* v___f_2413_, lean_object* v_x_2414_){
_start:
{
if (lean_ptr_tag(v_x_2414_) == 0)
{
lean_object* v_a_2416_; lean_object* v___x_2418_; uint8_t v_isShared_2419_; uint8_t v_isSharedCheck_2424_; 
lean_dec_ref(v___f_2413_);
lean_dec(v_eList_2412_);
lean_dec(v___x_2411_);
v_a_2416_ = lean_ctor_get(v_x_2414_, 0);
v_isSharedCheck_2424_ = !lean_is_exclusive(v_x_2414_);
if (v_isSharedCheck_2424_ == 0)
{
v___x_2418_ = v_x_2414_;
v_isShared_2419_ = v_isSharedCheck_2424_;
goto v_resetjp_2417_;
}
else
{
lean_inc(v_a_2416_);
lean_dec(v_x_2414_);
v___x_2418_ = lean_box(0);
v_isShared_2419_ = v_isSharedCheck_2424_;
goto v_resetjp_2417_;
}
v_resetjp_2417_:
{
lean_object* v___x_2421_; 
if (v_isShared_2419_ == 0)
{
v___x_2421_ = v___x_2418_;
goto v_reusejp_2420_;
}
else
{
lean_object* v_reuseFailAlloc_2423_; 
v_reuseFailAlloc_2423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2423_, 0, v_a_2416_);
v___x_2421_ = v_reuseFailAlloc_2423_;
goto v_reusejp_2420_;
}
v_reusejp_2420_:
{
lean_object* v___x_2422_; 
v___x_2422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2422_, 0, v___x_2421_);
return v___x_2422_;
}
}
}
else
{
lean_object* v_a_2425_; lean_object* v___f_2426_; lean_object* v___x_2427_; uint8_t v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
v_a_2425_ = lean_ctor_get(v_x_2414_, 0);
lean_inc(v_a_2425_);
lean_dec_ref_known(v_x_2414_, 1);
lean_inc(v___x_2411_);
v___f_2426_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2426_, 0, v_a_2425_);
lean_closure_set(v___f_2426_, 1, v___x_2411_);
v___x_2427_ = lean_unsigned_to_nat(0u);
v___x_2428_ = 0;
v___x_2429_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_eList_2412_, v___x_2411_);
v___x_2430_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2427_, v___x_2428_, v___x_2429_, v___f_2413_);
v___x_2431_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2427_, v___x_2428_, v___x_2430_, v___f_2426_);
return v___x_2431_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3___boxed(lean_object* v___x_2432_, lean_object* v_eList_2433_, lean_object* v___f_2434_, lean_object* v_x_2435_, lean_object* v___y_2436_){
_start:
{
lean_object* v_res_2437_; 
v_res_2437_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3(v___x_2432_, v_eList_2433_, v___f_2434_, v_x_2435_);
return v_res_2437_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg(lean_object* v_q_2438_, lean_object* v___y_2439_){
_start:
{
lean_object* v_eList_2441_; lean_object* v_dList_2442_; lean_object* v___f_2443_; lean_object* v___x_2444_; lean_object* v___f_2445_; lean_object* v___x_2446_; uint8_t v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; 
v_eList_2441_ = lean_ctor_get(v_q_2438_, 0);
lean_inc(v_eList_2441_);
v_dList_2442_ = lean_ctor_get(v_q_2438_, 1);
lean_inc(v_dList_2442_);
lean_dec_ref(v_q_2438_);
v___f_2443_ = ((lean_object*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___closed__0));
v___x_2444_ = lean_box(0);
v___f_2445_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_2445_, 0, v___x_2444_);
lean_closure_set(v___f_2445_, 1, v_eList_2441_);
lean_closure_set(v___f_2445_, 2, v___f_2443_);
v___x_2446_ = lean_unsigned_to_nat(0u);
v___x_2447_ = 0;
v___x_2448_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_dList_2442_, v___x_2444_);
v___x_2449_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2446_, v___x_2447_, v___x_2448_, v___f_2443_);
v___x_2450_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2446_, v___x_2447_, v___x_2449_, v___f_2445_);
return v___x_2450_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___boxed(lean_object* v_q_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_){
_start:
{
lean_object* v_res_2454_; 
v_res_2454_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg(v_q_2451_, v___y_2452_);
lean_dec(v___y_2452_);
return v_res_2454_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7(lean_object* v___y_2455_, lean_object* v_x_2456_){
_start:
{
if (lean_ptr_tag(v_x_2456_) == 0)
{
lean_object* v_a_2458_; lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2466_; 
v_a_2458_ = lean_ctor_get(v_x_2456_, 0);
v_isSharedCheck_2466_ = !lean_is_exclusive(v_x_2456_);
if (v_isSharedCheck_2466_ == 0)
{
v___x_2460_ = v_x_2456_;
v_isShared_2461_ = v_isSharedCheck_2466_;
goto v_resetjp_2459_;
}
else
{
lean_inc(v_a_2458_);
lean_dec(v_x_2456_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2466_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v___x_2463_; 
if (v_isShared_2461_ == 0)
{
v___x_2463_ = v___x_2460_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v_a_2458_);
v___x_2463_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
lean_object* v___x_2464_; 
v___x_2464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2463_);
return v___x_2464_;
}
}
}
else
{
lean_object* v_a_2467_; lean_object* v_producers_2468_; lean_object* v_consumers_2469_; uint8_t v_closed_2470_; lean_object* v___x_2471_; lean_object* v___f_2472_; lean_object* v___x_2473_; uint8_t v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; 
v_a_2467_ = lean_ctor_get(v_x_2456_, 0);
lean_inc(v_a_2467_);
lean_dec_ref_known(v_x_2456_, 1);
v_producers_2468_ = lean_ctor_get(v_a_2467_, 0);
lean_inc_ref(v_producers_2468_);
v_consumers_2469_ = lean_ctor_get(v_a_2467_, 1);
lean_inc_ref(v_consumers_2469_);
v_closed_2470_ = lean_ctor_get_uint8(v_a_2467_, sizeof(void*)*2);
lean_dec(v_a_2467_);
v___x_2471_ = lean_box(v_closed_2470_);
lean_inc(v___y_2455_);
v___f_2472_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6___boxed), 5, 3);
lean_closure_set(v___f_2472_, 0, v_producers_2468_);
lean_closure_set(v___f_2472_, 1, v___x_2471_);
lean_closure_set(v___f_2472_, 2, v___y_2455_);
v___x_2473_ = lean_unsigned_to_nat(0u);
v___x_2474_ = 0;
v___x_2475_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg(v_consumers_2469_, v___y_2455_);
v___x_2476_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2473_, v___x_2474_, v___x_2475_, v___f_2472_);
return v___x_2476_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7___boxed(lean_object* v___y_2477_, lean_object* v_x_2478_, lean_object* v___y_2479_){
_start:
{
lean_object* v_res_2480_; 
v_res_2480_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7(v___y_2477_, v_x_2478_);
lean_dec(v___y_2477_);
return v_res_2480_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__8(lean_object* v___y_2481_){
_start:
{
lean_object* v___f_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; 
lean_inc(v___y_2481_);
v___f_2483_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_2483_, 0, v___y_2481_);
v___x_2484_ = lean_unsigned_to_nat(0u);
v___x_2485_ = 0;
v___x_2486_ = lean_st_ref_get(v___y_2481_);
v___x_2487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2487_, 0, v___x_2486_);
v___x_2488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2488_, 0, v___x_2487_);
v___x_2489_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2484_, v___x_2485_, v___x_2488_, v___f_2483_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__8___boxed(lean_object* v___y_2490_, lean_object* v___y_2491_){
_start:
{
lean_object* v_res_2492_; 
v_res_2492_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__8(v___y_2490_);
lean_dec(v___y_2490_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg(lean_object* v_ch_2498_){
_start:
{
lean_object* v___f_2499_; lean_object* v___f_2500_; lean_object* v___f_2501_; lean_object* v___f_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; 
v___f_2499_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__0));
lean_inc_ref_n(v_ch_2498_, 2);
v___f_2500_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_2500_, 0, v___f_2499_);
lean_closure_set(v___f_2500_, 1, v_ch_2498_);
v___f_2501_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__1));
v___f_2502_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__2));
v___x_2503_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_2503_, 0, lean_box(0));
lean_closure_set(v___x_2503_, 1, lean_box(0));
lean_closure_set(v___x_2503_, 2, v_ch_2498_);
lean_closure_set(v___x_2503_, 3, v___f_2501_);
v___x_2504_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_2504_, 0, lean_box(0));
lean_closure_set(v___x_2504_, 1, lean_box(0));
lean_closure_set(v___x_2504_, 2, v_ch_2498_);
lean_closure_set(v___x_2504_, 3, v___f_2502_);
v___x_2505_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2503_);
lean_ctor_set(v___x_2505_, 1, v___f_2500_);
lean_ctor_set(v___x_2505_, 2, v___x_2504_);
return v___x_2505_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector(lean_object* v_00_u03b1_2506_, lean_object* v_ch_2507_){
_start:
{
lean_object* v___x_2508_; 
v___x_2508_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg(v_ch_2507_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2(lean_object* v_00_u03b1_2509_, lean_object* v_q_2510_, lean_object* v___y_2511_){
_start:
{
lean_object* v___x_2513_; 
v___x_2513_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg(v_q_2510_, v___y_2511_);
return v___x_2513_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___boxed(lean_object* v_00_u03b1_2514_, lean_object* v_q_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2(v_00_u03b1_2514_, v_q_2515_, v___y_2516_);
lean_dec(v___y_2516_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2(lean_object* v_00_u03b1_2519_, lean_object* v_x_2520_, lean_object* v_x_2521_, lean_object* v___y_2522_){
_start:
{
lean_object* v___x_2524_; 
v___x_2524_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_x_2520_, v_x_2521_);
return v___x_2524_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___boxed(lean_object* v_00_u03b1_2525_, lean_object* v_x_2526_, lean_object* v_x_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_){
_start:
{
lean_object* v_res_2530_; 
v_res_2530_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2(v_00_u03b1_2525_, v_x_2526_, v_x_2527_, v___y_2528_);
lean_dec(v___y_2528_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(lean_object* v_c_2531_, uint8_t v_b_2532_){
_start:
{
lean_object* v_promise_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; 
v_promise_2534_ = lean_ctor_get(v_c_2531_, 0);
v___x_2535_ = lean_box(v_b_2532_);
v___x_2536_ = lean_io_promise_resolve(v___x_2535_, v_promise_2534_);
return v___x_2536_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg___boxed(lean_object* v_c_2537_, lean_object* v_b_2538_, lean_object* v_a_2539_){
_start:
{
uint8_t v_b_boxed_2540_; lean_object* v_res_2541_; 
v_b_boxed_2540_ = lean_unbox(v_b_2538_);
v_res_2541_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_c_2537_, v_b_boxed_2540_);
lean_dec_ref(v_c_2537_);
return v_res_2541_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve(lean_object* v_00_u03b1_2542_, lean_object* v_c_2543_, uint8_t v_b_2544_){
_start:
{
lean_object* v___x_2546_; 
v___x_2546_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_c_2543_, v_b_2544_);
return v___x_2546_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___boxed(lean_object* v_00_u03b1_2547_, lean_object* v_c_2548_, lean_object* v_b_2549_, lean_object* v_a_2550_){
_start:
{
uint8_t v_b_boxed_2551_; lean_object* v_res_2552_; 
v_b_boxed_2551_ = lean_unbox(v_b_2549_);
v_res_2552_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve(v_00_u03b1_2547_, v_c_2548_, v_b_boxed_2551_);
lean_dec_ref(v_c_2548_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___lam__0(lean_object* v_x_2553_){
_start:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2555_ = lean_box(0);
v___x_2556_ = lean_st_mk_ref(v___x_2555_);
return v___x_2556_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___lam__0___boxed(lean_object* v_x_2557_, lean_object* v___y_2558_){
_start:
{
lean_object* v_res_2559_; 
v_res_2559_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___lam__0(v_x_2557_);
lean_dec(v_x_2557_);
return v_res_2559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg(lean_object* v_n_2560_, lean_object* v_f_2561_, lean_object* v_xs_2562_, lean_object* v_k_2563_, lean_object* v_acc_2564_){
_start:
{
uint8_t v___x_2566_; 
v___x_2566_ = lean_nat_dec_lt(v_k_2563_, v_n_2560_);
if (v___x_2566_ == 0)
{
lean_dec(v_k_2563_);
lean_dec_ref(v_f_2561_);
return v_acc_2564_;
}
else
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2567_ = lean_array_fget_borrowed(v_xs_2562_, v_k_2563_);
lean_inc_ref(v_f_2561_);
lean_inc(v___x_2567_);
v___x_2568_ = lean_apply_2(v_f_2561_, v___x_2567_, lean_box(0));
v___x_2569_ = lean_unsigned_to_nat(1u);
v___x_2570_ = lean_nat_add(v_k_2563_, v___x_2569_);
lean_dec(v_k_2563_);
v___x_2571_ = lean_array_push(v_acc_2564_, v___x_2568_);
v_k_2563_ = v___x_2570_;
v_acc_2564_ = v___x_2571_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg___boxed(lean_object* v_n_2573_, lean_object* v_f_2574_, lean_object* v_xs_2575_, lean_object* v_k_2576_, lean_object* v_acc_2577_, lean_object* v___y_2578_){
_start:
{
lean_object* v_res_2579_; 
v_res_2579_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg(v_n_2573_, v_f_2574_, v_xs_2575_, v_k_2576_, v_acc_2577_);
lean_dec_ref(v_xs_2575_);
lean_dec(v_n_2573_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg(lean_object* v_capacity_2583_){
_start:
{
lean_object* v___f_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; uint8_t v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; 
v___f_2585_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__0));
lean_inc(v_capacity_2583_);
v___x_2586_ = l_Array_range(v_capacity_2583_);
v___x_2587_ = lean_unsigned_to_nat(0u);
v___x_2588_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__1));
v___x_2589_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg(v_capacity_2583_, v___f_2585_, v___x_2586_, v___x_2587_, v___x_2588_);
lean_dec_ref(v___x_2586_);
v___x_2590_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_2591_ = 0;
v___x_2592_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_2592_, 0, v___x_2590_);
lean_ctor_set(v___x_2592_, 1, v___x_2590_);
lean_ctor_set(v___x_2592_, 2, v_capacity_2583_);
lean_ctor_set(v___x_2592_, 3, v___x_2589_);
lean_ctor_set(v___x_2592_, 4, v___x_2587_);
lean_ctor_set(v___x_2592_, 5, v___x_2587_);
lean_ctor_set(v___x_2592_, 6, v___x_2587_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*7, v___x_2591_);
v___x_2593_ = l_Std_Mutex_new___redArg(v___x_2592_);
return v___x_2593_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___boxed(lean_object* v_capacity_2594_, lean_object* v_a_2595_){
_start:
{
lean_object* v_res_2596_; 
v_res_2596_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg(v_capacity_2594_);
return v_res_2596_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new(lean_object* v_00_u03b1_2597_, lean_object* v_capacity_2598_, lean_object* v_hcap_2599_){
_start:
{
lean_object* v___x_2601_; 
v___x_2601_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg(v_capacity_2598_);
return v___x_2601_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___boxed(lean_object* v_00_u03b1_2602_, lean_object* v_capacity_2603_, lean_object* v_hcap_2604_, lean_object* v_a_2605_){
_start:
{
lean_object* v_res_2606_; 
v_res_2606_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new(v_00_u03b1_2602_, v_capacity_2603_, v_hcap_2604_);
return v_res_2606_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0(lean_object* v_00_u03b1_2607_, lean_object* v_00_u03b2_2608_, lean_object* v_n_2609_, lean_object* v_f_2610_, lean_object* v_xs_2611_, lean_object* v_k_2612_, lean_object* v_h_2613_, lean_object* v_acc_2614_){
_start:
{
lean_object* v___x_2616_; 
v___x_2616_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg(v_n_2609_, v_f_2610_, v_xs_2611_, v_k_2612_, v_acc_2614_);
return v___x_2616_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___boxed(lean_object* v_00_u03b1_2617_, lean_object* v_00_u03b2_2618_, lean_object* v_n_2619_, lean_object* v_f_2620_, lean_object* v_xs_2621_, lean_object* v_k_2622_, lean_object* v_h_2623_, lean_object* v_acc_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v_res_2626_; 
v_res_2626_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0(v_00_u03b1_2617_, v_00_u03b2_2618_, v_n_2619_, v_f_2620_, v_xs_2621_, v_k_2622_, v_h_2623_, v_acc_2624_);
lean_dec_ref(v_xs_2621_);
lean_dec(v_n_2619_);
return v_res_2626_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_incMod(lean_object* v_idx_2627_, lean_object* v_cap_2628_){
_start:
{
lean_object* v___x_2629_; lean_object* v___x_2630_; uint8_t v___x_2631_; 
v___x_2629_ = lean_unsigned_to_nat(1u);
v___x_2630_ = lean_nat_add(v_idx_2627_, v___x_2629_);
v___x_2631_ = lean_nat_dec_eq(v___x_2630_, v_cap_2628_);
if (v___x_2631_ == 0)
{
return v___x_2630_;
}
else
{
lean_object* v___x_2632_; 
lean_dec(v___x_2630_);
v___x_2632_ = lean_unsigned_to_nat(0u);
return v___x_2632_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_incMod___boxed(lean_object* v_idx_2633_, lean_object* v_cap_2634_){
_start:
{
lean_object* v_res_2635_; 
v_res_2635_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_incMod(v_idx_2633_, v_cap_2634_);
lean_dec(v_cap_2634_);
lean_dec(v_idx_2633_);
return v_res_2635_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(lean_object* v_v_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v_st_2640_; lean_object* v___y_2641_; lean_object* v___x_2644_; lean_object* v_producers_2645_; lean_object* v_consumers_2646_; lean_object* v_capacity_2647_; lean_object* v_buf_2648_; lean_object* v_bufCount_2649_; lean_object* v_sendIdx_2650_; lean_object* v_recvIdx_2651_; uint8_t v_closed_2652_; lean_object* v___x_2654_; uint8_t v_isShared_2655_; uint8_t v_isSharedCheck_2678_; 
v___x_2644_ = lean_st_ref_get(v_a_2637_);
v_producers_2645_ = lean_ctor_get(v___x_2644_, 0);
v_consumers_2646_ = lean_ctor_get(v___x_2644_, 1);
v_capacity_2647_ = lean_ctor_get(v___x_2644_, 2);
v_buf_2648_ = lean_ctor_get(v___x_2644_, 3);
v_bufCount_2649_ = lean_ctor_get(v___x_2644_, 4);
v_sendIdx_2650_ = lean_ctor_get(v___x_2644_, 5);
v_recvIdx_2651_ = lean_ctor_get(v___x_2644_, 6);
v_closed_2652_ = lean_ctor_get_uint8(v___x_2644_, sizeof(void*)*7);
v_isSharedCheck_2678_ = !lean_is_exclusive(v___x_2644_);
if (v_isSharedCheck_2678_ == 0)
{
v___x_2654_ = v___x_2644_;
v_isShared_2655_ = v_isSharedCheck_2678_;
goto v_resetjp_2653_;
}
else
{
lean_inc(v_recvIdx_2651_);
lean_inc(v_sendIdx_2650_);
lean_inc(v_bufCount_2649_);
lean_inc(v_buf_2648_);
lean_inc(v_capacity_2647_);
lean_inc(v_consumers_2646_);
lean_inc(v_producers_2645_);
lean_dec(v___x_2644_);
v___x_2654_ = lean_box(0);
v_isShared_2655_ = v_isSharedCheck_2678_;
goto v_resetjp_2653_;
}
v___jp_2639_:
{
lean_object* v___x_2642_; uint8_t v___x_2643_; 
v___x_2642_ = lean_st_ref_swap(v___y_2641_, v_st_2640_);
lean_dec(v___x_2642_);
v___x_2643_ = 1;
return v___x_2643_;
}
v_resetjp_2653_:
{
uint8_t v___x_2656_; 
v___x_2656_ = lean_nat_dec_eq(v_bufCount_2649_, v_capacity_2647_);
if (v___x_2656_ == 0)
{
lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___y_2663_; lean_object* v___x_2674_; uint8_t v___x_2675_; 
v___x_2657_ = lean_array_fget_borrowed(v_buf_2648_, v_sendIdx_2650_);
v___x_2658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2658_, 0, v_v_2636_);
v___x_2659_ = lean_st_ref_swap(v___x_2657_, v___x_2658_);
lean_dec(v___x_2659_);
v___x_2660_ = lean_unsigned_to_nat(1u);
v___x_2661_ = lean_nat_add(v_bufCount_2649_, v___x_2660_);
lean_dec(v_bufCount_2649_);
v___x_2674_ = lean_nat_add(v_sendIdx_2650_, v___x_2660_);
lean_dec(v_sendIdx_2650_);
v___x_2675_ = lean_nat_dec_eq(v___x_2674_, v_capacity_2647_);
if (v___x_2675_ == 0)
{
v___y_2663_ = v___x_2674_;
goto v___jp_2662_;
}
else
{
lean_object* v___x_2676_; 
lean_dec(v___x_2674_);
v___x_2676_ = lean_unsigned_to_nat(0u);
v___y_2663_ = v___x_2676_;
goto v___jp_2662_;
}
v___jp_2662_:
{
lean_object* v___x_2665_; 
lean_inc(v_recvIdx_2651_);
lean_inc(v___y_2663_);
lean_inc(v___x_2661_);
lean_inc_ref(v_buf_2648_);
lean_inc(v_capacity_2647_);
lean_inc_ref(v_consumers_2646_);
lean_inc_ref(v_producers_2645_);
if (v_isShared_2655_ == 0)
{
lean_ctor_set(v___x_2654_, 5, v___y_2663_);
lean_ctor_set(v___x_2654_, 4, v___x_2661_);
v___x_2665_ = v___x_2654_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v_producers_2645_);
lean_ctor_set(v_reuseFailAlloc_2673_, 1, v_consumers_2646_);
lean_ctor_set(v_reuseFailAlloc_2673_, 2, v_capacity_2647_);
lean_ctor_set(v_reuseFailAlloc_2673_, 3, v_buf_2648_);
lean_ctor_set(v_reuseFailAlloc_2673_, 4, v___x_2661_);
lean_ctor_set(v_reuseFailAlloc_2673_, 5, v___y_2663_);
lean_ctor_set(v_reuseFailAlloc_2673_, 6, v_recvIdx_2651_);
lean_ctor_set_uint8(v_reuseFailAlloc_2673_, sizeof(void*)*7, v_closed_2652_);
v___x_2665_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
lean_object* v___x_2666_; 
v___x_2666_ = l_Std_Queue_dequeue_x3f___redArg(v_consumers_2646_);
if (!lean_is_scalar(v___x_2666_))
{
lean_object* v_val_2667_; lean_object* v_fst_2668_; lean_object* v_snd_2669_; uint8_t v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; 
lean_dec_ref(v___x_2665_);
v_val_2667_ = lean_ctor_get(v___x_2666_, 0);
lean_inc(v_val_2667_);
lean_dec_ref_known(v___x_2666_, 1);
v_fst_2668_ = lean_ctor_get(v_val_2667_, 0);
lean_inc(v_fst_2668_);
v_snd_2669_ = lean_ctor_get(v_val_2667_, 1);
lean_inc(v_snd_2669_);
lean_dec(v_val_2667_);
v___x_2670_ = 1;
v___x_2671_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_fst_2668_, v___x_2670_);
lean_dec(v_fst_2668_);
v___x_2672_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_2672_, 0, v_producers_2645_);
lean_ctor_set(v___x_2672_, 1, v_snd_2669_);
lean_ctor_set(v___x_2672_, 2, v_capacity_2647_);
lean_ctor_set(v___x_2672_, 3, v_buf_2648_);
lean_ctor_set(v___x_2672_, 4, v___x_2661_);
lean_ctor_set(v___x_2672_, 5, v___y_2663_);
lean_ctor_set(v___x_2672_, 6, v_recvIdx_2651_);
lean_ctor_set_uint8(v___x_2672_, sizeof(void*)*7, v_closed_2652_);
v_st_2640_ = v___x_2672_;
v___y_2641_ = v_a_2637_;
goto v___jp_2639_;
}
else
{
lean_dec(v___y_2663_);
lean_dec(v___x_2661_);
lean_dec(v_recvIdx_2651_);
lean_dec_ref(v_buf_2648_);
lean_dec(v_capacity_2647_);
lean_dec_ref(v_producers_2645_);
v_st_2640_ = v___x_2665_;
v___y_2641_ = v_a_2637_;
goto v___jp_2639_;
}
}
}
}
else
{
uint8_t v___x_2677_; 
lean_del_object(v___x_2654_);
lean_dec(v_recvIdx_2651_);
lean_dec(v_sendIdx_2650_);
lean_dec(v_bufCount_2649_);
lean_dec_ref(v_buf_2648_);
lean_dec(v_capacity_2647_);
lean_dec_ref(v_consumers_2646_);
lean_dec_ref(v_producers_2645_);
lean_dec(v_v_2636_);
v___x_2677_ = 0;
return v___x_2677_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg___boxed(lean_object* v_v_2679_, lean_object* v_a_2680_, lean_object* v_a_2681_){
_start:
{
uint8_t v_res_2682_; lean_object* v_r_2683_; 
v_res_2682_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(v_v_2679_, v_a_2680_);
lean_dec(v_a_2680_);
v_r_2683_ = lean_box(v_res_2682_);
return v_r_2683_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27(lean_object* v_00_u03b1_2684_, lean_object* v_v_2685_, lean_object* v_a_2686_){
_start:
{
uint8_t v___x_2688_; 
v___x_2688_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(v_v_2685_, v_a_2686_);
return v___x_2688_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___boxed(lean_object* v_00_u03b1_2689_, lean_object* v_v_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_){
_start:
{
uint8_t v_res_2693_; lean_object* v_r_2694_; 
v_res_2693_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27(v_00_u03b1_2689_, v_v_2690_, v_a_2691_);
lean_dec(v_a_2691_);
v_r_2694_ = lean_box(v_res_2693_);
return v_r_2694_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0(lean_object* v_v_2695_, lean_object* v___y_2696_){
_start:
{
lean_object* v___x_2698_; uint8_t v_closed_2699_; 
v___x_2698_ = lean_st_ref_get(v___y_2696_);
v_closed_2699_ = lean_ctor_get_uint8(v___x_2698_, sizeof(void*)*7);
lean_dec(v___x_2698_);
if (v_closed_2699_ == 0)
{
uint8_t v___x_2700_; 
v___x_2700_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(v_v_2695_, v___y_2696_);
return v___x_2700_;
}
else
{
uint8_t v___x_2701_; 
lean_dec(v_v_2695_);
v___x_2701_ = 0;
return v___x_2701_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0___boxed(lean_object* v_v_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_){
_start:
{
uint8_t v_res_2705_; lean_object* v_r_2706_; 
v_res_2705_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0(v_v_2702_, v___y_2703_);
lean_dec(v___y_2703_);
v_r_2706_ = lean_box(v_res_2705_);
return v_r_2706_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg(lean_object* v_ch_2707_, lean_object* v_v_2708_){
_start:
{
lean_object* v___f_2710_; lean_object* v___x_2711_; 
v___f_2710_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2710_, 0, v_v_2708_);
v___x_2711_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_2707_, v___f_2710_);
return v___x_2711_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___boxed(lean_object* v_ch_2712_, lean_object* v_v_2713_, lean_object* v_a_2714_){
_start:
{
lean_object* v_res_2715_; 
v_res_2715_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg(v_ch_2712_, v_v_2713_);
return v_res_2715_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend(lean_object* v_00_u03b1_2716_, lean_object* v_ch_2717_, lean_object* v_v_2718_){
_start:
{
lean_object* v___x_2720_; uint8_t v___x_2721_; 
v___x_2720_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg(v_ch_2717_, v_v_2718_);
v___x_2721_ = lean_unbox(v___x_2720_);
lean_dec(v___x_2720_);
return v___x_2721_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___boxed(lean_object* v_00_u03b1_2722_, lean_object* v_ch_2723_, lean_object* v_v_2724_, lean_object* v_a_2725_){
_start:
{
uint8_t v_res_2726_; lean_object* v_r_2727_; 
v_res_2726_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend(v_00_u03b1_2722_, v_ch_2723_, v_v_2724_);
v_r_2727_ = lean_box(v_res_2726_);
return v_r_2727_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1(lean_object* v_v_2728_, lean_object* v___f_2729_, lean_object* v___y_2730_){
_start:
{
lean_object* v___x_2732_; uint8_t v_closed_2733_; 
v___x_2732_ = lean_st_ref_get(v___y_2730_);
v_closed_2733_ = lean_ctor_get_uint8(v___x_2732_, sizeof(void*)*7);
lean_dec(v___x_2732_);
if (v_closed_2733_ == 0)
{
uint8_t v___x_2734_; 
v___x_2734_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(v_v_2728_, v___y_2730_);
if (v___x_2734_ == 0)
{
lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v_producers_2737_; lean_object* v_consumers_2738_; lean_object* v_capacity_2739_; lean_object* v_buf_2740_; lean_object* v_bufCount_2741_; lean_object* v_sendIdx_2742_; lean_object* v_recvIdx_2743_; uint8_t v_closed_2744_; lean_object* v___x_2746_; uint8_t v_isShared_2747_; uint8_t v_isSharedCheck_2756_; 
v___x_2735_ = lean_io_promise_new();
v___x_2736_ = lean_st_ref_take(v___y_2730_);
v_producers_2737_ = lean_ctor_get(v___x_2736_, 0);
v_consumers_2738_ = lean_ctor_get(v___x_2736_, 1);
v_capacity_2739_ = lean_ctor_get(v___x_2736_, 2);
v_buf_2740_ = lean_ctor_get(v___x_2736_, 3);
v_bufCount_2741_ = lean_ctor_get(v___x_2736_, 4);
v_sendIdx_2742_ = lean_ctor_get(v___x_2736_, 5);
v_recvIdx_2743_ = lean_ctor_get(v___x_2736_, 6);
v_closed_2744_ = lean_ctor_get_uint8(v___x_2736_, sizeof(void*)*7);
v_isSharedCheck_2756_ = !lean_is_exclusive(v___x_2736_);
if (v_isSharedCheck_2756_ == 0)
{
v___x_2746_ = v___x_2736_;
v_isShared_2747_ = v_isSharedCheck_2756_;
goto v_resetjp_2745_;
}
else
{
lean_inc(v_recvIdx_2743_);
lean_inc(v_sendIdx_2742_);
lean_inc(v_bufCount_2741_);
lean_inc(v_buf_2740_);
lean_inc(v_capacity_2739_);
lean_inc(v_consumers_2738_);
lean_inc(v_producers_2737_);
lean_dec(v___x_2736_);
v___x_2746_ = lean_box(0);
v_isShared_2747_ = v_isSharedCheck_2756_;
goto v_resetjp_2745_;
}
v_resetjp_2745_:
{
lean_object* v___x_2748_; lean_object* v___x_2750_; 
lean_inc(v___x_2735_);
v___x_2748_ = l_Std_Queue_enqueue___redArg(v___x_2735_, v_producers_2737_);
if (v_isShared_2747_ == 0)
{
lean_ctor_set(v___x_2746_, 0, v___x_2748_);
v___x_2750_ = v___x_2746_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2755_; 
v_reuseFailAlloc_2755_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2755_, 0, v___x_2748_);
lean_ctor_set(v_reuseFailAlloc_2755_, 1, v_consumers_2738_);
lean_ctor_set(v_reuseFailAlloc_2755_, 2, v_capacity_2739_);
lean_ctor_set(v_reuseFailAlloc_2755_, 3, v_buf_2740_);
lean_ctor_set(v_reuseFailAlloc_2755_, 4, v_bufCount_2741_);
lean_ctor_set(v_reuseFailAlloc_2755_, 5, v_sendIdx_2742_);
lean_ctor_set(v_reuseFailAlloc_2755_, 6, v_recvIdx_2743_);
lean_ctor_set_uint8(v_reuseFailAlloc_2755_, sizeof(void*)*7, v_closed_2744_);
v___x_2750_ = v_reuseFailAlloc_2755_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; 
v___x_2751_ = lean_st_ref_put(v___y_2730_, v___x_2750_);
v___x_2752_ = lean_io_promise_result_opt(v___x_2735_);
lean_dec(v___x_2735_);
v___x_2753_ = lean_unsigned_to_nat(0u);
v___x_2754_ = lean_io_bind_task(v___x_2752_, v___f_2729_, v___x_2753_, v___x_2734_);
return v___x_2754_;
}
}
}
else
{
lean_object* v___x_2757_; 
lean_dec_ref(v___f_2729_);
v___x_2757_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3);
return v___x_2757_;
}
}
else
{
lean_object* v___x_2758_; 
lean_dec_ref(v___f_2729_);
lean_dec(v_v_2728_);
v___x_2758_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1);
return v___x_2758_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1___boxed(lean_object* v_v_2759_, lean_object* v___f_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_){
_start:
{
lean_object* v_res_2763_; 
v_res_2763_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1(v_v_2759_, v___f_2760_, v___y_2761_);
lean_dec(v___y_2761_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0(lean_object* v_ch_2764_, lean_object* v_v_2765_, lean_object* v_res_2766_){
_start:
{
if (!lean_is_scalar(v_res_2766_))
{
lean_object* v_val_2770_; uint8_t v___x_2771_; 
v_val_2770_ = lean_ctor_get(v_res_2766_, 0);
v___x_2771_ = lean_unbox(v_val_2770_);
if (v___x_2771_ == 0)
{
lean_dec(v_v_2765_);
lean_dec_ref(v_ch_2764_);
goto v___jp_2768_;
}
else
{
lean_object* v___x_2772_; 
v___x_2772_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(v_ch_2764_, v_v_2765_);
return v___x_2772_;
}
}
else
{
lean_dec(v_v_2765_);
lean_dec_ref(v_ch_2764_);
goto v___jp_2768_;
}
v___jp_2768_:
{
lean_object* v___x_2769_; 
v___x_2769_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1);
return v___x_2769_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0___boxed(lean_object* v_ch_2773_, lean_object* v_v_2774_, lean_object* v_res_2775_, lean_object* v___y_2776_){
_start:
{
lean_object* v_res_2777_; 
v_res_2777_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0(v_ch_2773_, v_v_2774_, v_res_2775_);
lean_dec(v_res_2775_);
return v_res_2777_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(lean_object* v_ch_2778_, lean_object* v_v_2779_){
_start:
{
lean_object* v___f_2781_; lean_object* v___f_2782_; lean_object* v___x_2783_; 
lean_inc(v_v_2779_);
lean_inc_ref(v_ch_2778_);
v___f_2781_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2781_, 0, v_ch_2778_);
lean_closure_set(v___f_2781_, 1, v_v_2779_);
v___f_2782_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2782_, 0, v_v_2779_);
lean_closure_set(v___f_2782_, 1, v___f_2781_);
v___x_2783_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_2778_, v___f_2782_);
return v___x_2783_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___boxed(lean_object* v_ch_2784_, lean_object* v_v_2785_, lean_object* v_a_2786_){
_start:
{
lean_object* v_res_2787_; 
v_res_2787_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(v_ch_2784_, v_v_2785_);
return v_res_2787_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send(lean_object* v_00_u03b1_2788_, lean_object* v_ch_2789_, lean_object* v_v_2790_){
_start:
{
lean_object* v___x_2792_; 
v___x_2792_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(v_ch_2789_, v_v_2790_);
return v___x_2792_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___boxed(lean_object* v_00_u03b1_2793_, lean_object* v_ch_2794_, lean_object* v_v_2795_, lean_object* v_a_2796_){
_start:
{
lean_object* v_res_2797_; 
v_res_2797_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send(v_00_u03b1_2793_, v_ch_2794_, v_v_2795_);
return v_res_2797_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(uint8_t v___x_2798_, lean_object* v_as_2799_, size_t v_sz_2800_, size_t v_i_2801_, lean_object* v_b_2802_){
_start:
{
uint8_t v___x_2804_; 
v___x_2804_ = lean_usize_dec_lt(v_i_2801_, v_sz_2800_);
if (v___x_2804_ == 0)
{
uint8_t v_tag_2805_; 
v_tag_2805_ = 0;
struct lean_results_1 _res = {v_b_2802_, v_tag_2805_};
return _res;
}
else
{
lean_object* v___x_2806_; lean_object* v_a_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; size_t v___x_2810_; size_t v___x_2811_; 
v___x_2806_ = lean_box(0);
v_a_2807_ = lean_array_uget_borrowed(v_as_2799_, v_i_2801_);
v___x_2808_ = lean_box(v___x_2798_);
v___x_2809_ = lean_io_promise_resolve(v___x_2808_, v_a_2807_);
v___x_2810_ = ((size_t)1ULL);
v___x_2811_ = lean_usize_add(v_i_2801_, v___x_2810_);
v_i_2801_ = v___x_2811_;
v_b_2802_ = v___x_2806_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg___boxed(lean_object* v___x_2814_, lean_object* v_as_2815_, lean_object* v_sz_2816_, lean_object* v_i_2817_, lean_object* v_b_2818_, lean_object* v___y_2819_){
_start:
{
uint8_t v___x_1491__boxed_2820_; size_t v_sz_boxed_2821_; size_t v_i_boxed_2822_; lean_object* v_res_2823_; 
v___x_1491__boxed_2820_ = lean_unbox(v___x_2814_);
v_sz_boxed_2821_ = lean_unbox_usize(v_sz_2816_);
lean_dec(v_sz_2816_);
v_i_boxed_2822_ = lean_unbox_usize(v_i_2817_);
lean_dec(v_i_2817_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(v___x_1491__boxed_2820_, v_as_2815_, v_sz_boxed_2821_, v_i_boxed_2822_, v_b_2818_);
v_res_2823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2823_, 0, _res.v0);
}
lean_dec_ref(v_as_2815_);
return v_res_2823_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(uint8_t v___x_2824_, lean_object* v_as_2825_, size_t v_sz_2826_, size_t v_i_2827_, lean_object* v_b_2828_){
_start:
{
uint8_t v___x_2830_; 
v___x_2830_ = lean_usize_dec_lt(v_i_2827_, v_sz_2826_);
if (v___x_2830_ == 0)
{
uint8_t v_tag_2831_; 
v_tag_2831_ = 0;
struct lean_results_1 _res = {v_b_2828_, v_tag_2831_};
return _res;
}
else
{
lean_object* v___x_2832_; lean_object* v_a_2833_; lean_object* v___x_2834_; size_t v___x_2835_; size_t v___x_2836_; 
v___x_2832_ = lean_box(0);
v_a_2833_ = lean_array_uget_borrowed(v_as_2825_, v_i_2827_);
v___x_2834_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_a_2833_, v___x_2824_);
v___x_2835_ = ((size_t)1ULL);
v___x_2836_ = lean_usize_add(v_i_2827_, v___x_2835_);
v_i_2827_ = v___x_2836_;
v_b_2828_ = v___x_2832_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg___boxed(lean_object* v___x_2839_, lean_object* v_as_2840_, lean_object* v_sz_2841_, lean_object* v_i_2842_, lean_object* v_b_2843_, lean_object* v___y_2844_){
_start:
{
uint8_t v___x_1518__boxed_2845_; size_t v_sz_boxed_2846_; size_t v_i_boxed_2847_; lean_object* v_res_2848_; 
v___x_1518__boxed_2845_ = lean_unbox(v___x_2839_);
v_sz_boxed_2846_ = lean_unbox_usize(v_sz_2841_);
lean_dec(v_sz_2841_);
v_i_boxed_2847_ = lean_unbox_usize(v_i_2842_);
lean_dec(v_i_2842_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(v___x_1518__boxed_2845_, v_as_2840_, v_sz_boxed_2846_, v_i_boxed_2847_, v_b_2843_);
v_res_2848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2848_, 0, _res.v0);
}
lean_dec_ref(v_as_2840_);
return v_res_2848_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0(lean_object* v___y_2849_){
_start:
{
lean_object* v___x_2851_; uint8_t v_closed_2852_; 
v___x_2851_ = lean_st_ref_get(v___y_2849_);
v_closed_2852_ = lean_ctor_get_uint8(v___x_2851_, sizeof(void*)*7);
if (v_closed_2852_ == 0)
{
lean_object* v_producers_2853_; lean_object* v_consumers_2854_; lean_object* v_capacity_2855_; lean_object* v_buf_2856_; lean_object* v_bufCount_2857_; lean_object* v_sendIdx_2858_; lean_object* v_recvIdx_2859_; lean_object* v___x_2861_; uint8_t v_isShared_2862_; uint8_t v_isSharedCheck_2880_; 
v_producers_2853_ = lean_ctor_get(v___x_2851_, 0);
v_consumers_2854_ = lean_ctor_get(v___x_2851_, 1);
v_capacity_2855_ = lean_ctor_get(v___x_2851_, 2);
v_buf_2856_ = lean_ctor_get(v___x_2851_, 3);
v_bufCount_2857_ = lean_ctor_get(v___x_2851_, 4);
v_sendIdx_2858_ = lean_ctor_get(v___x_2851_, 5);
v_recvIdx_2859_ = lean_ctor_get(v___x_2851_, 6);
v_isSharedCheck_2880_ = !lean_is_exclusive(v___x_2851_);
if (v_isSharedCheck_2880_ == 0)
{
v___x_2861_ = v___x_2851_;
v_isShared_2862_ = v_isSharedCheck_2880_;
goto v_resetjp_2860_;
}
else
{
lean_inc(v_recvIdx_2859_);
lean_inc(v_sendIdx_2858_);
lean_inc(v_bufCount_2857_);
lean_inc(v_buf_2856_);
lean_inc(v_capacity_2855_);
lean_inc(v_consumers_2854_);
lean_inc(v_producers_2853_);
lean_dec(v___x_2851_);
v___x_2861_ = lean_box(0);
v_isShared_2862_ = v_isSharedCheck_2880_;
goto v_resetjp_2860_;
}
v_resetjp_2860_:
{
lean_object* v___x_2863_; lean_object* v___x_2864_; size_t v_sz_2865_; size_t v___x_2866_; lean_object* v___y_2867_; uint8_t v___y_2868_; 
v___x_2863_ = l_Std_Queue_toArray___redArg(v_consumers_2854_);
v___x_2864_ = lean_box(0);
v_sz_2865_ = lean_array_size(v___x_2863_);
v___x_2866_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(v_closed_2852_, v___x_2863_, v_sz_2865_, v___x_2866_, v___x_2864_);
v___y_2867_ = _res.v0;
v___y_2868_ = _res.v1;
}
lean_dec_ref(v___x_2863_);
if (v___y_2868_ == 0)
{
lean_object* v___x_2869_; size_t v_sz_2870_; lean_object* v___y_2871_; uint8_t v___y_2872_; 
lean_dec(v___y_2867_);
v___x_2869_ = l_Std_Queue_toArray___redArg(v_producers_2853_);
v_sz_2870_ = lean_array_size(v___x_2869_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(v_closed_2852_, v___x_2869_, v_sz_2870_, v___x_2866_, v___x_2864_);
v___y_2871_ = _res.v0;
v___y_2872_ = _res.v1;
}
lean_dec_ref(v___x_2869_);
if (v___y_2872_ == 0)
{
lean_object* v___x_2873_; uint8_t v___x_2874_; lean_object* v___x_2876_; 
lean_dec(v___y_2871_);
v___x_2873_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_2874_ = 1;
if (v_isShared_2862_ == 0)
{
lean_ctor_set(v___x_2861_, 1, v___x_2873_);
lean_ctor_set(v___x_2861_, 0, v___x_2873_);
v___x_2876_ = v___x_2861_;
goto v_reusejp_2875_;
}
else
{
lean_object* v_reuseFailAlloc_2879_; 
v_reuseFailAlloc_2879_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2879_, 0, v___x_2873_);
lean_ctor_set(v_reuseFailAlloc_2879_, 1, v___x_2873_);
lean_ctor_set(v_reuseFailAlloc_2879_, 2, v_capacity_2855_);
lean_ctor_set(v_reuseFailAlloc_2879_, 3, v_buf_2856_);
lean_ctor_set(v_reuseFailAlloc_2879_, 4, v_bufCount_2857_);
lean_ctor_set(v_reuseFailAlloc_2879_, 5, v_sendIdx_2858_);
lean_ctor_set(v_reuseFailAlloc_2879_, 6, v_recvIdx_2859_);
v___x_2876_ = v_reuseFailAlloc_2879_;
goto v_reusejp_2875_;
}
v_reusejp_2875_:
{
lean_object* v___x_2877_; uint8_t v_tag_2878_; 
lean_ctor_set_uint8(v___x_2876_, sizeof(void*)*7, v___x_2874_);
v___x_2877_ = lean_st_ref_swap(v___y_2849_, v___x_2876_);
lean_dec(v___x_2877_);
v_tag_2878_ = 0;
struct lean_results_1 _res = {v___x_2864_, v_tag_2878_};
return _res;
}
}
else
{
lean_del_object(v___x_2861_);
lean_dec(v_recvIdx_2859_);
lean_dec(v_sendIdx_2858_);
lean_dec(v_bufCount_2857_);
lean_dec_ref(v_buf_2856_);
lean_dec(v_capacity_2855_);
struct lean_results_1 _res = {v___y_2871_, v___y_2872_};
return _res;
}
}
else
{
lean_del_object(v___x_2861_);
lean_dec(v_recvIdx_2859_);
lean_dec(v_sendIdx_2858_);
lean_dec(v_bufCount_2857_);
lean_dec_ref(v_buf_2856_);
lean_dec(v_capacity_2855_);
lean_dec_ref(v_producers_2853_);
struct lean_results_1 _res = {v___y_2867_, v___y_2868_};
return _res;
}
}
}
else
{
uint8_t v___x_2881_; uint8_t v_tag_2882_; lean_object* v___x_2883_; 
lean_dec(v___x_2851_);
v___x_2881_ = 1;
v_tag_2882_ = 1;
v___x_2883_ = lean_box(v___x_2881_);
struct lean_results_1 _res = {v___x_2883_, v_tag_2882_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0___boxed(lean_object* v___y_2884_, lean_object* v___y_2885_){
_start:
{
lean_object* v_res_2886_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0(v___y_2884_);
v_res_2886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2886_, 0, _res.v0);
}
lean_dec(v___y_2884_);
return v_res_2886_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(lean_object* v_ch_2888_){
_start:
{
lean_object* v___f_2890_; 
v___f_2890_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___closed__0));
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_ch_2888_, v___f_2890_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___boxed(lean_object* v_ch_2893_, lean_object* v_a_2894_){
_start:
{
lean_object* v_res_2895_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(v_ch_2893_);
v_res_2895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2895_, 0, _res.v0);
}
return v_res_2895_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close(lean_object* v_00_u03b1_2896_, lean_object* v_ch_2897_){
_start:
{
return l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(v_ch_2897_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___boxed(lean_object* v_00_u03b1_2901_, lean_object* v_ch_2902_, lean_object* v_a_2903_){
_start:
{
lean_object* v_res_2904_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close(v_00_u03b1_2901_, v_ch_2902_);
v_res_2904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2904_, 0, _res.v0);
}
return v_res_2904_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0(lean_object* v_00_u03b1_2905_, uint8_t v___x_2906_, lean_object* v_as_2907_, size_t v_sz_2908_, size_t v_i_2909_, lean_object* v_b_2910_, lean_object* v___y_2911_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(v___x_2906_, v_as_2907_, v_sz_2908_, v_i_2909_, v_b_2910_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___boxed(lean_object* v_00_u03b1_2915_, lean_object* v___x_2916_, lean_object* v_as_2917_, lean_object* v_sz_2918_, lean_object* v_i_2919_, lean_object* v_b_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_){
_start:
{
uint8_t v___x_1624__boxed_2923_; size_t v_sz_boxed_2924_; size_t v_i_boxed_2925_; lean_object* v_res_2926_; 
v___x_1624__boxed_2923_ = lean_unbox(v___x_2916_);
v_sz_boxed_2924_ = lean_unbox_usize(v_sz_2918_);
lean_dec(v_sz_2918_);
v_i_boxed_2925_ = lean_unbox_usize(v_i_2919_);
lean_dec(v_i_2919_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0(v_00_u03b1_2915_, v___x_1624__boxed_2923_, v_as_2917_, v_sz_boxed_2924_, v_i_boxed_2925_, v_b_2920_, v___y_2921_);
v_res_2926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2926_, 0, _res.v0);
}
lean_dec(v___y_2921_);
lean_dec_ref(v_as_2917_);
return v_res_2926_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1(lean_object* v_00_u03b1_2927_, uint8_t v___x_2928_, lean_object* v_as_2929_, size_t v_sz_2930_, size_t v_i_2931_, lean_object* v_b_2932_, lean_object* v___y_2933_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(v___x_2928_, v_as_2929_, v_sz_2930_, v_i_2931_, v_b_2932_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___boxed(lean_object* v_00_u03b1_2937_, lean_object* v___x_2938_, lean_object* v_as_2939_, lean_object* v_sz_2940_, lean_object* v_i_2941_, lean_object* v_b_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_){
_start:
{
uint8_t v___x_1639__boxed_2945_; size_t v_sz_boxed_2946_; size_t v_i_boxed_2947_; lean_object* v_res_2948_; 
v___x_1639__boxed_2945_ = lean_unbox(v___x_2938_);
v_sz_boxed_2946_ = lean_unbox_usize(v_sz_2940_);
lean_dec(v_sz_2940_);
v_i_boxed_2947_ = lean_unbox_usize(v_i_2941_);
lean_dec(v_i_2941_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1(v_00_u03b1_2937_, v___x_1639__boxed_2945_, v_as_2939_, v_sz_boxed_2946_, v_i_boxed_2947_, v_b_2942_, v___y_2943_);
v_res_2948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2948_, 0, _res.v0);
}
lean_dec(v___y_2943_);
lean_dec_ref(v_as_2939_);
return v_res_2948_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___lam__0(lean_object* v___y_2949_){
_start:
{
lean_object* v___x_2951_; uint8_t v_closed_2952_; 
v___x_2951_ = lean_st_ref_get(v___y_2949_);
v_closed_2952_ = lean_ctor_get_uint8(v___x_2951_, sizeof(void*)*7);
lean_dec(v___x_2951_);
return v_closed_2952_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___lam__0___boxed(lean_object* v___y_2953_, lean_object* v___y_2954_){
_start:
{
uint8_t v_res_2955_; lean_object* v_r_2956_; 
v_res_2955_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___lam__0(v___y_2953_);
lean_dec(v___y_2953_);
v_r_2956_ = lean_box(v_res_2955_);
return v_r_2956_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg(lean_object* v_ch_2958_){
_start:
{
lean_object* v___f_2960_; lean_object* v___x_2961_; 
v___f_2960_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___closed__0));
v___x_2961_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_2958_, v___f_2960_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___boxed(lean_object* v_ch_2962_, lean_object* v_a_2963_){
_start:
{
lean_object* v_res_2964_; 
v_res_2964_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg(v_ch_2962_);
return v_res_2964_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed(lean_object* v_00_u03b1_2965_, lean_object* v_ch_2966_){
_start:
{
lean_object* v___x_2968_; uint8_t v___x_2969_; 
v___x_2968_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg(v_ch_2966_);
v___x_2969_ = lean_unbox(v___x_2968_);
lean_dec(v___x_2968_);
return v___x_2969_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___boxed(lean_object* v_00_u03b1_2970_, lean_object* v_ch_2971_, lean_object* v_a_2972_){
_start:
{
uint8_t v_res_2973_; lean_object* v_r_2974_; 
v_res_2973_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed(v_00_u03b1_2970_, v_ch_2971_);
v_r_2974_ = lean_box(v_res_2973_);
return v_r_2974_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__0(lean_object* v_toApplicative_2975_, lean_object* v_a_2976_, lean_object* v_a_2977_){
_start:
{
lean_object* v_toPure_2978_; lean_object* v___x_2979_; 
v_toPure_2978_ = lean_ctor_get(v_toApplicative_2975_, 1);
lean_inc(v_toPure_2978_);
lean_dec_ref(v_toApplicative_2975_);
v___x_2979_ = lean_apply_2(v_toPure_2978_, lean_box(0), v_a_2976_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1(lean_object* v_inst_2980_, lean_object* v_toBind_2981_, lean_object* v___f_2982_, lean_object* v_____r_2983_, lean_object* v_st_2984_, lean_object* v___y_2985_){
_start:
{
lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; 
lean_inc(v___y_2985_);
v___x_2986_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_2986_, 0, lean_box(0));
lean_closure_set(v___x_2986_, 1, lean_box(0));
lean_closure_set(v___x_2986_, 2, v___y_2985_);
lean_closure_set(v___x_2986_, 3, v_st_2984_);
v___x_2987_ = lean_apply_2(v_inst_2980_, lean_box(0), v___x_2986_);
v___x_2988_ = lean_apply_4(v_toBind_2981_, lean_box(0), lean_box(0), v___x_2987_, v___f_2982_);
return v___x_2988_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1___boxed(lean_object* v_inst_2989_, lean_object* v_toBind_2990_, lean_object* v___f_2991_, lean_object* v_____r_2992_, lean_object* v_st_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v_res_2995_; 
v_res_2995_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1(v_inst_2989_, v_toBind_2990_, v___f_2991_, v_____r_2992_, v_st_2993_, v___y_2994_);
lean_dec(v___y_2994_);
return v_res_2995_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2(lean_object* v_snd_2996_, lean_object* v_consumers_2997_, lean_object* v_capacity_2998_, lean_object* v_buf_2999_, lean_object* v___x_3000_, lean_object* v_sendIdx_3001_, lean_object* v___y_3002_, uint8_t v_closed_3003_, lean_object* v___f_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_){
_start:
{
lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; 
v___x_3007_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3007_, 0, v_snd_2996_);
lean_ctor_set(v___x_3007_, 1, v_consumers_2997_);
lean_ctor_set(v___x_3007_, 2, v_capacity_2998_);
lean_ctor_set(v___x_3007_, 3, v_buf_2999_);
lean_ctor_set(v___x_3007_, 4, v___x_3000_);
lean_ctor_set(v___x_3007_, 5, v_sendIdx_3001_);
lean_ctor_set(v___x_3007_, 6, v___y_3002_);
lean_ctor_set_uint8(v___x_3007_, sizeof(void*)*7, v_closed_3003_);
v___x_3008_ = lean_box(0);
lean_inc(v_a_3005_);
v___x_3009_ = lean_apply_3(v___f_3004_, v___x_3008_, v___x_3007_, v_a_3005_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2___boxed(lean_object* v_snd_3010_, lean_object* v_consumers_3011_, lean_object* v_capacity_3012_, lean_object* v_buf_3013_, lean_object* v___x_3014_, lean_object* v_sendIdx_3015_, lean_object* v___y_3016_, lean_object* v_closed_3017_, lean_object* v___f_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_){
_start:
{
uint8_t v_closed_boxed_3021_; lean_object* v_res_3022_; 
v_closed_boxed_3021_ = lean_unbox(v_closed_3017_);
v_res_3022_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2(v_snd_3010_, v_consumers_3011_, v_capacity_3012_, v_buf_3013_, v___x_3014_, v_sendIdx_3015_, v___y_3016_, v_closed_boxed_3021_, v___f_3018_, v_a_3019_, v_a_3020_);
lean_dec(v_a_3019_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3(lean_object* v_toApplicative_3023_, lean_object* v_inst_3024_, lean_object* v_toBind_3025_, lean_object* v_bufCount_3026_, lean_object* v_producers_3027_, lean_object* v_consumers_3028_, lean_object* v_capacity_3029_, lean_object* v_buf_3030_, lean_object* v_sendIdx_3031_, uint8_t v_closed_3032_, lean_object* v_a_3033_, uint8_t v___x_3034_, lean_object* v_inst_3035_, lean_object* v_recvIdx_3036_, lean_object* v___x_3037_, lean_object* v_a_3038_){
_start:
{
lean_object* v___f_3039_; lean_object* v___f_3040_; lean_object* v___y_3042_; lean_object* v___x_3058_; lean_object* v___x_3059_; uint8_t v___x_3060_; 
v___f_3039_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3039_, 0, v_toApplicative_3023_);
lean_closure_set(v___f_3039_, 1, v_a_3038_);
lean_inc_ref(v___f_3039_);
lean_inc(v_toBind_3025_);
lean_inc(v_inst_3024_);
v___f_3040_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_3040_, 0, v_inst_3024_);
lean_closure_set(v___f_3040_, 1, v_toBind_3025_);
lean_closure_set(v___f_3040_, 2, v___f_3039_);
v___x_3058_ = lean_unsigned_to_nat(1u);
v___x_3059_ = lean_nat_add(v_recvIdx_3036_, v___x_3058_);
v___x_3060_ = lean_nat_dec_eq(v___x_3059_, v_capacity_3029_);
if (v___x_3060_ == 0)
{
lean_dec(v___x_3037_);
v___y_3042_ = v___x_3059_;
goto v___jp_3041_;
}
else
{
lean_dec(v___x_3059_);
v___y_3042_ = v___x_3037_;
goto v___jp_3041_;
}
v___jp_3041_:
{
lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3043_ = lean_unsigned_to_nat(1u);
v___x_3044_ = lean_nat_sub(v_bufCount_3026_, v___x_3043_);
lean_inc(v___y_3042_);
lean_inc(v_sendIdx_3031_);
lean_inc(v___x_3044_);
lean_inc_ref(v_buf_3030_);
lean_inc(v_capacity_3029_);
lean_inc_ref(v_consumers_3028_);
lean_inc_ref(v_producers_3027_);
v___x_3045_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3045_, 0, v_producers_3027_);
lean_ctor_set(v___x_3045_, 1, v_consumers_3028_);
lean_ctor_set(v___x_3045_, 2, v_capacity_3029_);
lean_ctor_set(v___x_3045_, 3, v_buf_3030_);
lean_ctor_set(v___x_3045_, 4, v___x_3044_);
lean_ctor_set(v___x_3045_, 5, v_sendIdx_3031_);
lean_ctor_set(v___x_3045_, 6, v___y_3042_);
lean_ctor_set_uint8(v___x_3045_, sizeof(void*)*7, v_closed_3032_);
v___x_3046_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3027_);
if (!lean_is_scalar(v___x_3046_))
{
lean_object* v_val_3049_; lean_object* v_fst_3050_; lean_object* v_snd_3051_; lean_object* v___x_3052_; lean_object* v___f_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
lean_dec_ref_known(v___x_3045_, 7);
lean_dec_ref(v___f_3039_);
lean_dec(v_inst_3024_);
v_val_3049_ = lean_ctor_get(v___x_3046_, 0);
lean_inc(v_val_3049_);
lean_dec_ref_known(v___x_3046_, 1);
v_fst_3050_ = lean_ctor_get(v_val_3049_, 0);
lean_inc(v_fst_3050_);
v_snd_3051_ = lean_ctor_get(v_val_3049_, 1);
lean_inc(v_snd_3051_);
lean_dec(v_val_3049_);
v___x_3052_ = lean_box(v_closed_3032_);
lean_inc(v_a_3033_);
v___f_3053_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2___boxed), 11, 10);
lean_closure_set(v___f_3053_, 0, v_snd_3051_);
lean_closure_set(v___f_3053_, 1, v_consumers_3028_);
lean_closure_set(v___f_3053_, 2, v_capacity_3029_);
lean_closure_set(v___f_3053_, 3, v_buf_3030_);
lean_closure_set(v___f_3053_, 4, v___x_3044_);
lean_closure_set(v___f_3053_, 5, v_sendIdx_3031_);
lean_closure_set(v___f_3053_, 6, v___y_3042_);
lean_closure_set(v___f_3053_, 7, v___x_3052_);
lean_closure_set(v___f_3053_, 8, v___f_3040_);
lean_closure_set(v___f_3053_, 9, v_a_3033_);
v___x_3054_ = lean_box(v___x_3034_);
v___x_3055_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_3055_, 0, lean_box(0));
lean_closure_set(v___x_3055_, 1, v___x_3054_);
lean_closure_set(v___x_3055_, 2, v_fst_3050_);
v___x_3056_ = lean_apply_2(v_inst_3035_, lean_box(0), v___x_3055_);
v___x_3057_ = lean_apply_4(v_toBind_3025_, lean_box(0), lean_box(0), v___x_3056_, v___f_3053_);
return v___x_3057_;
}
else
{
lean_object* v___x_3047_; lean_object* v___x_3048_; 
lean_dec(v___x_3044_);
lean_dec(v___y_3042_);
lean_dec_ref(v___f_3040_);
lean_dec(v_inst_3035_);
lean_dec(v_sendIdx_3031_);
lean_dec_ref(v_buf_3030_);
lean_dec(v_capacity_3029_);
lean_dec_ref(v_consumers_3028_);
v___x_3047_ = lean_box(0);
v___x_3048_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1(v_inst_3024_, v_toBind_3025_, v___f_3039_, v___x_3047_, v___x_3045_, v_a_3033_);
return v___x_3048_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3___boxed(lean_object* v_toApplicative_3061_, lean_object* v_inst_3062_, lean_object* v_toBind_3063_, lean_object* v_bufCount_3064_, lean_object* v_producers_3065_, lean_object* v_consumers_3066_, lean_object* v_capacity_3067_, lean_object* v_buf_3068_, lean_object* v_sendIdx_3069_, lean_object* v_closed_3070_, lean_object* v_a_3071_, lean_object* v___x_3072_, lean_object* v_inst_3073_, lean_object* v_recvIdx_3074_, lean_object* v___x_3075_, lean_object* v_a_3076_){
_start:
{
uint8_t v_closed_boxed_3077_; uint8_t v___x_489__boxed_3078_; lean_object* v_res_3079_; 
v_closed_boxed_3077_ = lean_unbox(v_closed_3070_);
v___x_489__boxed_3078_ = lean_unbox(v___x_3072_);
v_res_3079_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3(v_toApplicative_3061_, v_inst_3062_, v_toBind_3063_, v_bufCount_3064_, v_producers_3065_, v_consumers_3066_, v_capacity_3067_, v_buf_3068_, v_sendIdx_3069_, v_closed_boxed_3077_, v_a_3071_, v___x_489__boxed_3078_, v_inst_3073_, v_recvIdx_3074_, v___x_3075_, v_a_3076_);
lean_dec(v_recvIdx_3074_);
lean_dec(v_a_3071_);
lean_dec(v_bufCount_3064_);
return v_res_3079_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4(lean_object* v_toApplicative_3080_, lean_object* v_inst_3081_, lean_object* v_toBind_3082_, lean_object* v_a_3083_, lean_object* v_inst_3084_, lean_object* v_a_3085_){
_start:
{
lean_object* v_producers_3086_; lean_object* v_consumers_3087_; lean_object* v_capacity_3088_; lean_object* v_buf_3089_; lean_object* v_bufCount_3090_; lean_object* v_sendIdx_3091_; lean_object* v_recvIdx_3092_; uint8_t v_closed_3093_; lean_object* v___x_3094_; uint8_t v___x_3095_; 
v_producers_3086_ = lean_ctor_get(v_a_3085_, 0);
lean_inc_ref(v_producers_3086_);
v_consumers_3087_ = lean_ctor_get(v_a_3085_, 1);
lean_inc_ref(v_consumers_3087_);
v_capacity_3088_ = lean_ctor_get(v_a_3085_, 2);
lean_inc(v_capacity_3088_);
v_buf_3089_ = lean_ctor_get(v_a_3085_, 3);
lean_inc_ref(v_buf_3089_);
v_bufCount_3090_ = lean_ctor_get(v_a_3085_, 4);
lean_inc(v_bufCount_3090_);
v_sendIdx_3091_ = lean_ctor_get(v_a_3085_, 5);
lean_inc(v_sendIdx_3091_);
v_recvIdx_3092_ = lean_ctor_get(v_a_3085_, 6);
lean_inc(v_recvIdx_3092_);
v_closed_3093_ = lean_ctor_get_uint8(v_a_3085_, sizeof(void*)*7);
lean_dec_ref(v_a_3085_);
v___x_3094_ = lean_unsigned_to_nat(0u);
v___x_3095_ = lean_nat_dec_eq(v_bufCount_3090_, v___x_3094_);
if (v___x_3095_ == 0)
{
uint8_t v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___f_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3096_ = 1;
v___x_3097_ = lean_box(v_closed_3093_);
v___x_3098_ = lean_box(v___x_3096_);
lean_inc(v_recvIdx_3092_);
lean_inc(v_a_3083_);
lean_inc_ref(v_buf_3089_);
lean_inc(v_toBind_3082_);
lean_inc(v_inst_3081_);
v___f_3099_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3___boxed), 16, 15);
lean_closure_set(v___f_3099_, 0, v_toApplicative_3080_);
lean_closure_set(v___f_3099_, 1, v_inst_3081_);
lean_closure_set(v___f_3099_, 2, v_toBind_3082_);
lean_closure_set(v___f_3099_, 3, v_bufCount_3090_);
lean_closure_set(v___f_3099_, 4, v_producers_3086_);
lean_closure_set(v___f_3099_, 5, v_consumers_3087_);
lean_closure_set(v___f_3099_, 6, v_capacity_3088_);
lean_closure_set(v___f_3099_, 7, v_buf_3089_);
lean_closure_set(v___f_3099_, 8, v_sendIdx_3091_);
lean_closure_set(v___f_3099_, 9, v___x_3097_);
lean_closure_set(v___f_3099_, 10, v_a_3083_);
lean_closure_set(v___f_3099_, 11, v___x_3098_);
lean_closure_set(v___f_3099_, 12, v_inst_3084_);
lean_closure_set(v___f_3099_, 13, v_recvIdx_3092_);
lean_closure_set(v___f_3099_, 14, v___x_3094_);
v___x_3100_ = lean_array_fget(v_buf_3089_, v_recvIdx_3092_);
lean_dec(v_recvIdx_3092_);
lean_dec_ref(v_buf_3089_);
v___x_3101_ = lean_box(0);
v___x_3102_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_swap___boxed), 5, 4);
lean_closure_set(v___x_3102_, 0, lean_box(0));
lean_closure_set(v___x_3102_, 1, lean_box(0));
lean_closure_set(v___x_3102_, 2, v___x_3100_);
lean_closure_set(v___x_3102_, 3, v___x_3101_);
v___x_3103_ = lean_apply_2(v_inst_3081_, lean_box(0), v___x_3102_);
v___x_3104_ = lean_apply_4(v_toBind_3082_, lean_box(0), lean_box(0), v___x_3103_, v___f_3099_);
return v___x_3104_;
}
else
{
lean_object* v_toPure_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; 
lean_dec(v_recvIdx_3092_);
lean_dec(v_sendIdx_3091_);
lean_dec(v_bufCount_3090_);
lean_dec_ref(v_buf_3089_);
lean_dec(v_capacity_3088_);
lean_dec_ref(v_consumers_3087_);
lean_dec_ref(v_producers_3086_);
lean_dec(v_inst_3084_);
lean_dec(v_toBind_3082_);
lean_dec(v_inst_3081_);
v_toPure_3105_ = lean_ctor_get(v_toApplicative_3080_, 1);
lean_inc(v_toPure_3105_);
lean_dec_ref(v_toApplicative_3080_);
v___x_3106_ = lean_box(0);
v___x_3107_ = lean_apply_2(v_toPure_3105_, lean_box(0), v___x_3106_);
return v___x_3107_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4___boxed(lean_object* v_toApplicative_3108_, lean_object* v_inst_3109_, lean_object* v_toBind_3110_, lean_object* v_a_3111_, lean_object* v_inst_3112_, lean_object* v_a_3113_){
_start:
{
lean_object* v_res_3114_; 
v_res_3114_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4(v_toApplicative_3108_, v_inst_3109_, v_toBind_3110_, v_a_3111_, v_inst_3112_, v_a_3113_);
lean_dec(v_a_3111_);
return v_res_3114_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg(lean_object* v_inst_3115_, lean_object* v_inst_3116_, lean_object* v_inst_3117_, lean_object* v_a_3118_){
_start:
{
lean_object* v_toApplicative_3119_; lean_object* v_toBind_3120_; lean_object* v___f_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; 
v_toApplicative_3119_ = lean_ctor_get(v_inst_3115_, 0);
lean_inc_ref(v_toApplicative_3119_);
v_toBind_3120_ = lean_ctor_get(v_inst_3115_, 1);
lean_inc_n(v_toBind_3120_, 2);
lean_dec_ref(v_inst_3115_);
lean_inc_n(v_a_3118_, 2);
lean_inc(v_inst_3116_);
v___f_3121_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_3121_, 0, v_toApplicative_3119_);
lean_closure_set(v___f_3121_, 1, v_inst_3116_);
lean_closure_set(v___f_3121_, 2, v_toBind_3120_);
lean_closure_set(v___f_3121_, 3, v_a_3118_);
lean_closure_set(v___f_3121_, 4, v_inst_3117_);
v___x_3122_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3122_, 0, lean_box(0));
lean_closure_set(v___x_3122_, 1, lean_box(0));
lean_closure_set(v___x_3122_, 2, v_a_3118_);
v___x_3123_ = lean_apply_2(v_inst_3116_, lean_box(0), v___x_3122_);
v___x_3124_ = lean_apply_4(v_toBind_3120_, lean_box(0), lean_box(0), v___x_3123_, v___f_3121_);
return v___x_3124_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___boxed(lean_object* v_inst_3125_, lean_object* v_inst_3126_, lean_object* v_inst_3127_, lean_object* v_a_3128_){
_start:
{
lean_object* v_res_3129_; 
v_res_3129_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg(v_inst_3125_, v_inst_3126_, v_inst_3127_, v_a_3128_);
lean_dec(v_a_3128_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27(lean_object* v_m_3130_, lean_object* v_00_u03b1_3131_, lean_object* v_inst_3132_, lean_object* v_inst_3133_, lean_object* v_inst_3134_, lean_object* v_a_3135_){
_start:
{
lean_object* v___x_3136_; 
v___x_3136_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg(v_inst_3132_, v_inst_3133_, v_inst_3134_, v_a_3135_);
return v___x_3136_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___boxed(lean_object* v_m_3137_, lean_object* v_00_u03b1_3138_, lean_object* v_inst_3139_, lean_object* v_inst_3140_, lean_object* v_inst_3141_, lean_object* v_a_3142_){
_start:
{
lean_object* v_res_3143_; 
v_res_3143_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27(v_m_3137_, v_00_u03b1_3138_, v_inst_3139_, v_inst_3140_, v_inst_3141_, v_a_3142_);
lean_dec(v_a_3142_);
return v_res_3143_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg(lean_object* v_a_3144_){
_start:
{
lean_object* v___x_3146_; lean_object* v_producers_3147_; lean_object* v_consumers_3148_; lean_object* v_capacity_3149_; lean_object* v_buf_3150_; lean_object* v_bufCount_3151_; lean_object* v_sendIdx_3152_; lean_object* v_recvIdx_3153_; uint8_t v_closed_3154_; lean_object* v___x_3156_; uint8_t v_isShared_3157_; uint8_t v_isSharedCheck_3186_; 
v___x_3146_ = lean_st_ref_get(v_a_3144_);
v_producers_3147_ = lean_ctor_get(v___x_3146_, 0);
v_consumers_3148_ = lean_ctor_get(v___x_3146_, 1);
v_capacity_3149_ = lean_ctor_get(v___x_3146_, 2);
v_buf_3150_ = lean_ctor_get(v___x_3146_, 3);
v_bufCount_3151_ = lean_ctor_get(v___x_3146_, 4);
v_sendIdx_3152_ = lean_ctor_get(v___x_3146_, 5);
v_recvIdx_3153_ = lean_ctor_get(v___x_3146_, 6);
v_closed_3154_ = lean_ctor_get_uint8(v___x_3146_, sizeof(void*)*7);
v_isSharedCheck_3186_ = !lean_is_exclusive(v___x_3146_);
if (v_isSharedCheck_3186_ == 0)
{
v___x_3156_ = v___x_3146_;
v_isShared_3157_ = v_isSharedCheck_3186_;
goto v_resetjp_3155_;
}
else
{
lean_inc(v_recvIdx_3153_);
lean_inc(v_sendIdx_3152_);
lean_inc(v_bufCount_3151_);
lean_inc(v_buf_3150_);
lean_inc(v_capacity_3149_);
lean_inc(v_consumers_3148_);
lean_inc(v_producers_3147_);
lean_dec(v___x_3146_);
v___x_3156_ = lean_box(0);
v_isShared_3157_ = v_isSharedCheck_3186_;
goto v_resetjp_3155_;
}
v_resetjp_3155_:
{
lean_object* v___x_3158_; uint8_t v___x_3159_; 
v___x_3158_ = lean_unsigned_to_nat(0u);
v___x_3159_ = lean_nat_dec_eq(v_bufCount_3151_, v___x_3158_);
if (v___x_3159_ == 0)
{
uint8_t v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v_st_3165_; lean_object* v___y_3166_; lean_object* v___y_3169_; lean_object* v___x_3182_; lean_object* v___x_3183_; uint8_t v___x_3184_; 
v___x_3160_ = 1;
v___x_3161_ = lean_array_fget_borrowed(v_buf_3150_, v_recvIdx_3153_);
v___x_3162_ = lean_box(0);
v___x_3163_ = lean_st_ref_swap(v___x_3161_, v___x_3162_);
v___x_3182_ = lean_unsigned_to_nat(1u);
v___x_3183_ = lean_nat_add(v_recvIdx_3153_, v___x_3182_);
lean_dec(v_recvIdx_3153_);
v___x_3184_ = lean_nat_dec_eq(v___x_3183_, v_capacity_3149_);
if (v___x_3184_ == 0)
{
v___y_3169_ = v___x_3183_;
goto v___jp_3168_;
}
else
{
lean_dec(v___x_3183_);
v___y_3169_ = v___x_3158_;
goto v___jp_3168_;
}
v___jp_3164_:
{
lean_object* v___x_3167_; 
v___x_3167_ = lean_st_ref_swap(v___y_3166_, v_st_3165_);
lean_dec(v___x_3167_);
return v___x_3163_;
}
v___jp_3168_:
{
lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3173_; 
v___x_3170_ = lean_unsigned_to_nat(1u);
v___x_3171_ = lean_nat_sub(v_bufCount_3151_, v___x_3170_);
lean_dec(v_bufCount_3151_);
lean_inc(v___y_3169_);
lean_inc(v_sendIdx_3152_);
lean_inc(v___x_3171_);
lean_inc_ref(v_buf_3150_);
lean_inc(v_capacity_3149_);
lean_inc_ref(v_consumers_3148_);
lean_inc_ref(v_producers_3147_);
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 6, v___y_3169_);
lean_ctor_set(v___x_3156_, 4, v___x_3171_);
v___x_3173_ = v___x_3156_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v_producers_3147_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v_consumers_3148_);
lean_ctor_set(v_reuseFailAlloc_3181_, 2, v_capacity_3149_);
lean_ctor_set(v_reuseFailAlloc_3181_, 3, v_buf_3150_);
lean_ctor_set(v_reuseFailAlloc_3181_, 4, v___x_3171_);
lean_ctor_set(v_reuseFailAlloc_3181_, 5, v_sendIdx_3152_);
lean_ctor_set(v_reuseFailAlloc_3181_, 6, v___y_3169_);
lean_ctor_set_uint8(v_reuseFailAlloc_3181_, sizeof(void*)*7, v_closed_3154_);
v___x_3173_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
lean_object* v___x_3174_; 
v___x_3174_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3147_);
if (!lean_is_scalar(v___x_3174_))
{
lean_object* v_val_3175_; lean_object* v_fst_3176_; lean_object* v_snd_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; 
lean_dec_ref(v___x_3173_);
v_val_3175_ = lean_ctor_get(v___x_3174_, 0);
lean_inc(v_val_3175_);
lean_dec_ref_known(v___x_3174_, 1);
v_fst_3176_ = lean_ctor_get(v_val_3175_, 0);
lean_inc(v_fst_3176_);
v_snd_3177_ = lean_ctor_get(v_val_3175_, 1);
lean_inc(v_snd_3177_);
lean_dec(v_val_3175_);
v___x_3178_ = lean_box(v___x_3160_);
v___x_3179_ = lean_io_promise_resolve(v___x_3178_, v_fst_3176_);
lean_dec(v_fst_3176_);
v___x_3180_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3180_, 0, v_snd_3177_);
lean_ctor_set(v___x_3180_, 1, v_consumers_3148_);
lean_ctor_set(v___x_3180_, 2, v_capacity_3149_);
lean_ctor_set(v___x_3180_, 3, v_buf_3150_);
lean_ctor_set(v___x_3180_, 4, v___x_3171_);
lean_ctor_set(v___x_3180_, 5, v_sendIdx_3152_);
lean_ctor_set(v___x_3180_, 6, v___y_3169_);
lean_ctor_set_uint8(v___x_3180_, sizeof(void*)*7, v_closed_3154_);
v_st_3165_ = v___x_3180_;
v___y_3166_ = v_a_3144_;
goto v___jp_3164_;
}
else
{
lean_dec(v___x_3171_);
lean_dec(v___y_3169_);
lean_dec(v_sendIdx_3152_);
lean_dec_ref(v_buf_3150_);
lean_dec(v_capacity_3149_);
lean_dec_ref(v_consumers_3148_);
v_st_3165_ = v___x_3173_;
v___y_3166_ = v_a_3144_;
goto v___jp_3164_;
}
}
}
}
else
{
lean_object* v___x_3185_; 
lean_del_object(v___x_3156_);
lean_dec(v_recvIdx_3153_);
lean_dec(v_sendIdx_3152_);
lean_dec(v_bufCount_3151_);
lean_dec_ref(v_buf_3150_);
lean_dec(v_capacity_3149_);
lean_dec_ref(v_consumers_3148_);
lean_dec_ref(v_producers_3147_);
v___x_3185_ = lean_box(0);
return v___x_3185_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg___boxed(lean_object* v_a_3187_, lean_object* v___y_3188_){
_start:
{
lean_object* v_res_3189_; 
v_res_3189_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg(v_a_3187_);
lean_dec(v_a_3187_);
return v_res_3189_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0(lean_object* v_00_u03b1_3190_, lean_object* v_a_3191_){
_start:
{
lean_object* v___x_3193_; 
v___x_3193_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg(v_a_3191_);
return v___x_3193_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___boxed(lean_object* v_00_u03b1_3194_, lean_object* v_a_3195_, lean_object* v___y_3196_){
_start:
{
lean_object* v_res_3197_; 
v_res_3197_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0(v_00_u03b1_3194_, v_a_3195_);
lean_dec(v_a_3195_);
return v_res_3197_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg(lean_object* v_ch_3199_){
_start:
{
lean_object* v___f_3201_; lean_object* v___x_3202_; 
v___f_3201_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg___closed__0));
v___x_3202_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_3199_, v___f_3201_);
return v___x_3202_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg___boxed(lean_object* v_ch_3203_, lean_object* v_a_3204_){
_start:
{
lean_object* v_res_3205_; 
v_res_3205_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg(v_ch_3203_);
return v_res_3205_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv(lean_object* v_00_u03b1_3206_, lean_object* v_ch_3207_){
_start:
{
lean_object* v___x_3209_; 
v___x_3209_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg(v_ch_3207_);
return v___x_3209_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___boxed(lean_object* v_00_u03b1_3210_, lean_object* v_ch_3211_, lean_object* v_a_3212_){
_start:
{
lean_object* v_res_3213_; 
v_res_3213_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv(v_00_u03b1_3210_, v_ch_3211_);
return v_res_3213_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0(lean_object* v_val_3214_, lean_object* v_ch_3215_, lean_object* v_res_3216_){
_start:
{
if (!lean_is_scalar(v_res_3216_))
{
lean_object* v_val_3220_; uint8_t v___x_3221_; 
v_val_3220_ = lean_ctor_get(v_res_3216_, 0);
v___x_3221_ = lean_unbox(v_val_3220_);
if (v___x_3221_ == 0)
{
lean_dec_ref(v_ch_3215_);
goto v___jp_3218_;
}
else
{
lean_object* v___x_3222_; 
lean_dec(v_val_3214_);
v___x_3222_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(v_ch_3215_);
return v___x_3222_;
}
}
else
{
lean_dec_ref(v_ch_3215_);
goto v___jp_3218_;
}
v___jp_3218_:
{
lean_object* v___x_3219_; 
v___x_3219_ = lean_task_pure(v_val_3214_);
return v___x_3219_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0___boxed(lean_object* v_val_3223_, lean_object* v_ch_3224_, lean_object* v_res_3225_, lean_object* v___y_3226_){
_start:
{
lean_object* v_res_3227_; 
v_res_3227_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0(v_val_3223_, v_ch_3224_, v_res_3225_);
lean_dec(v_res_3225_);
return v_res_3227_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1(lean_object* v_ch_3228_, lean_object* v___y_3229_){
_start:
{
lean_object* v___x_3231_; 
v___x_3231_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg(v___y_3229_);
if (!lean_is_scalar(v___x_3231_))
{
lean_object* v___x_3260_; 
lean_dec_ref(v_ch_3228_);
v___x_3260_ = lean_task_pure(v___x_3231_);
return v___x_3260_;
}
else
{
lean_object* v___f_3232_; lean_object* v___x_3233_; uint8_t v_closed_3234_; 
v___f_3232_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3232_, 0, v___x_3231_);
lean_closure_set(v___f_3232_, 1, v_ch_3228_);
v___x_3233_ = lean_st_ref_get(v___y_3229_);
v_closed_3234_ = lean_ctor_get_uint8(v___x_3233_, sizeof(void*)*7);
lean_dec(v___x_3233_);
if (v_closed_3234_ == 0)
{
lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v_producers_3237_; lean_object* v_consumers_3238_; lean_object* v_capacity_3239_; lean_object* v_buf_3240_; lean_object* v_bufCount_3241_; lean_object* v_sendIdx_3242_; lean_object* v_recvIdx_3243_; uint8_t v_closed_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3258_; 
v___x_3235_ = lean_io_promise_new();
v___x_3236_ = lean_st_ref_take(v___y_3229_);
v_producers_3237_ = lean_ctor_get(v___x_3236_, 0);
v_consumers_3238_ = lean_ctor_get(v___x_3236_, 1);
v_capacity_3239_ = lean_ctor_get(v___x_3236_, 2);
v_buf_3240_ = lean_ctor_get(v___x_3236_, 3);
v_bufCount_3241_ = lean_ctor_get(v___x_3236_, 4);
v_sendIdx_3242_ = lean_ctor_get(v___x_3236_, 5);
v_recvIdx_3243_ = lean_ctor_get(v___x_3236_, 6);
v_closed_3244_ = lean_ctor_get_uint8(v___x_3236_, sizeof(void*)*7);
v_isSharedCheck_3258_ = !lean_is_exclusive(v___x_3236_);
if (v_isSharedCheck_3258_ == 0)
{
v___x_3246_ = v___x_3236_;
v_isShared_3247_ = v_isSharedCheck_3258_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_recvIdx_3243_);
lean_inc(v_sendIdx_3242_);
lean_inc(v_bufCount_3241_);
lean_inc(v_buf_3240_);
lean_inc(v_capacity_3239_);
lean_inc(v_consumers_3238_);
lean_inc(v_producers_3237_);
lean_dec(v___x_3236_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3258_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3252_; 
v___x_3248_ = lean_box(0);
lean_inc(v___x_3235_);
v___x_3249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3249_, 0, v___x_3235_);
lean_ctor_set(v___x_3249_, 1, v___x_3248_);
v___x_3250_ = l_Std_Queue_enqueue___redArg(v___x_3249_, v_consumers_3238_);
if (v_isShared_3247_ == 0)
{
lean_ctor_set(v___x_3246_, 1, v___x_3250_);
v___x_3252_ = v___x_3246_;
goto v_reusejp_3251_;
}
else
{
lean_object* v_reuseFailAlloc_3257_; 
v_reuseFailAlloc_3257_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3257_, 0, v_producers_3237_);
lean_ctor_set(v_reuseFailAlloc_3257_, 1, v___x_3250_);
lean_ctor_set(v_reuseFailAlloc_3257_, 2, v_capacity_3239_);
lean_ctor_set(v_reuseFailAlloc_3257_, 3, v_buf_3240_);
lean_ctor_set(v_reuseFailAlloc_3257_, 4, v_bufCount_3241_);
lean_ctor_set(v_reuseFailAlloc_3257_, 5, v_sendIdx_3242_);
lean_ctor_set(v_reuseFailAlloc_3257_, 6, v_recvIdx_3243_);
lean_ctor_set_uint8(v_reuseFailAlloc_3257_, sizeof(void*)*7, v_closed_3244_);
v___x_3252_ = v_reuseFailAlloc_3257_;
goto v_reusejp_3251_;
}
v_reusejp_3251_:
{
lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; 
v___x_3253_ = lean_st_ref_put(v___y_3229_, v___x_3252_);
v___x_3254_ = lean_io_promise_result_opt(v___x_3235_);
lean_dec(v___x_3235_);
v___x_3255_ = lean_unsigned_to_nat(0u);
v___x_3256_ = lean_io_bind_task(v___x_3254_, v___f_3232_, v___x_3255_, v_closed_3234_);
return v___x_3256_;
}
}
}
else
{
lean_object* v___x_3259_; 
lean_dec_ref(v___f_3232_);
v___x_3259_ = lean_task_pure(v___x_3231_);
return v___x_3259_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1___boxed(lean_object* v_ch_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_){
_start:
{
lean_object* v_res_3264_; 
v_res_3264_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1(v_ch_3261_, v___y_3262_);
lean_dec(v___y_3262_);
return v_res_3264_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(lean_object* v_ch_3265_){
_start:
{
lean_object* v___f_3267_; lean_object* v___x_3268_; 
lean_inc_ref(v_ch_3265_);
v___f_3267_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3267_, 0, v_ch_3265_);
v___x_3268_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_3265_, v___f_3267_);
return v___x_3268_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___boxed(lean_object* v_ch_3269_, lean_object* v_a_3270_){
_start:
{
lean_object* v_res_3271_; 
v_res_3271_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(v_ch_3269_);
return v_res_3271_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv(lean_object* v_00_u03b1_3272_, lean_object* v_ch_3273_){
_start:
{
lean_object* v___x_3275_; 
v___x_3275_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(v_ch_3273_);
return v___x_3275_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___boxed(lean_object* v_00_u03b1_3276_, lean_object* v_ch_3277_, lean_object* v_a_3278_){
_start:
{
lean_object* v_res_3279_; 
v_res_3279_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv(v_00_u03b1_3276_, v_ch_3277_);
return v_res_3279_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0(lean_object* v_toApplicative_3280_, lean_object* v_a_3281_){
_start:
{
uint8_t v___y_3283_; lean_object* v_bufCount_3287_; uint8_t v_closed_3288_; lean_object* v___x_3289_; uint8_t v___x_3290_; 
v_bufCount_3287_ = lean_ctor_get(v_a_3281_, 4);
v_closed_3288_ = lean_ctor_get_uint8(v_a_3281_, sizeof(void*)*7);
v___x_3289_ = lean_unsigned_to_nat(0u);
v___x_3290_ = lean_nat_dec_eq(v_bufCount_3287_, v___x_3289_);
if (v___x_3290_ == 0)
{
uint8_t v___x_3291_; 
v___x_3291_ = 1;
v___y_3283_ = v___x_3291_;
goto v___jp_3282_;
}
else
{
v___y_3283_ = v_closed_3288_;
goto v___jp_3282_;
}
v___jp_3282_:
{
lean_object* v_toPure_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; 
v_toPure_3284_ = lean_ctor_get(v_toApplicative_3280_, 1);
lean_inc(v_toPure_3284_);
lean_dec_ref(v_toApplicative_3280_);
v___x_3285_ = lean_box(v___y_3283_);
v___x_3286_ = lean_apply_2(v_toPure_3284_, lean_box(0), v___x_3285_);
return v___x_3286_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_3292_, lean_object* v_a_3293_){
_start:
{
lean_object* v_res_3294_; 
v_res_3294_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0(v_toApplicative_3292_, v_a_3293_);
lean_dec_ref(v_a_3293_);
return v_res_3294_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg(lean_object* v_inst_3295_, lean_object* v_inst_3296_, lean_object* v_a_3297_){
_start:
{
lean_object* v_toApplicative_3298_; lean_object* v_toBind_3299_; lean_object* v___f_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; 
v_toApplicative_3298_ = lean_ctor_get(v_inst_3295_, 0);
lean_inc_ref(v_toApplicative_3298_);
v_toBind_3299_ = lean_ctor_get(v_inst_3295_, 1);
lean_inc(v_toBind_3299_);
lean_dec_ref(v_inst_3295_);
v___f_3300_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3300_, 0, v_toApplicative_3298_);
lean_inc(v_a_3297_);
v___x_3301_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3301_, 0, lean_box(0));
lean_closure_set(v___x_3301_, 1, lean_box(0));
lean_closure_set(v___x_3301_, 2, v_a_3297_);
v___x_3302_ = lean_apply_2(v_inst_3296_, lean_box(0), v___x_3301_);
v___x_3303_ = lean_apply_4(v_toBind_3299_, lean_box(0), lean_box(0), v___x_3302_, v___f_3300_);
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___boxed(lean_object* v_inst_3304_, lean_object* v_inst_3305_, lean_object* v_a_3306_){
_start:
{
lean_object* v_res_3307_; 
v_res_3307_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg(v_inst_3304_, v_inst_3305_, v_a_3306_);
lean_dec(v_a_3306_);
return v_res_3307_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27(lean_object* v_m_3308_, lean_object* v_00_u03b1_3309_, lean_object* v_inst_3310_, lean_object* v_inst_3311_, lean_object* v_a_3312_){
_start:
{
lean_object* v_toApplicative_3313_; lean_object* v_toBind_3314_; lean_object* v___f_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; 
v_toApplicative_3313_ = lean_ctor_get(v_inst_3310_, 0);
lean_inc_ref(v_toApplicative_3313_);
v_toBind_3314_ = lean_ctor_get(v_inst_3310_, 1);
lean_inc(v_toBind_3314_);
lean_dec_ref(v_inst_3310_);
v___f_3315_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3315_, 0, v_toApplicative_3313_);
lean_inc(v_a_3312_);
v___x_3316_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3316_, 0, lean_box(0));
lean_closure_set(v___x_3316_, 1, lean_box(0));
lean_closure_set(v___x_3316_, 2, v_a_3312_);
v___x_3317_ = lean_apply_2(v_inst_3311_, lean_box(0), v___x_3316_);
v___x_3318_ = lean_apply_4(v_toBind_3314_, lean_box(0), lean_box(0), v___x_3317_, v___f_3315_);
return v___x_3318_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___boxed(lean_object* v_m_3319_, lean_object* v_00_u03b1_3320_, lean_object* v_inst_3321_, lean_object* v_inst_3322_, lean_object* v_a_3323_){
_start:
{
lean_object* v_res_3324_; 
v_res_3324_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27(v_m_3319_, v_00_u03b1_3320_, v_inst_3321_, v_inst_3322_, v_a_3323_);
lean_dec(v_a_3323_);
return v_res_3324_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(lean_object* v_a_3325_){
_start:
{
lean_object* v___x_3327_; lean_object* v_producers_3328_; lean_object* v_consumers_3329_; lean_object* v_capacity_3330_; lean_object* v_buf_3331_; lean_object* v_bufCount_3332_; lean_object* v_sendIdx_3333_; lean_object* v_recvIdx_3334_; uint8_t v_closed_3335_; lean_object* v___x_3337_; uint8_t v_isShared_3338_; uint8_t v_isSharedCheck_3369_; 
v___x_3327_ = lean_st_ref_get(v_a_3325_);
v_producers_3328_ = lean_ctor_get(v___x_3327_, 0);
v_consumers_3329_ = lean_ctor_get(v___x_3327_, 1);
v_capacity_3330_ = lean_ctor_get(v___x_3327_, 2);
v_buf_3331_ = lean_ctor_get(v___x_3327_, 3);
v_bufCount_3332_ = lean_ctor_get(v___x_3327_, 4);
v_sendIdx_3333_ = lean_ctor_get(v___x_3327_, 5);
v_recvIdx_3334_ = lean_ctor_get(v___x_3327_, 6);
v_closed_3335_ = lean_ctor_get_uint8(v___x_3327_, sizeof(void*)*7);
v_isSharedCheck_3369_ = !lean_is_exclusive(v___x_3327_);
if (v_isSharedCheck_3369_ == 0)
{
v___x_3337_ = v___x_3327_;
v_isShared_3338_ = v_isSharedCheck_3369_;
goto v_resetjp_3336_;
}
else
{
lean_inc(v_recvIdx_3334_);
lean_inc(v_sendIdx_3333_);
lean_inc(v_bufCount_3332_);
lean_inc(v_buf_3331_);
lean_inc(v_capacity_3330_);
lean_inc(v_consumers_3329_);
lean_inc(v_producers_3328_);
lean_dec(v___x_3327_);
v___x_3337_ = lean_box(0);
v_isShared_3338_ = v_isSharedCheck_3369_;
goto v_resetjp_3336_;
}
v_resetjp_3336_:
{
lean_object* v___x_3339_; uint8_t v___x_3340_; 
v___x_3339_ = lean_unsigned_to_nat(0u);
v___x_3340_ = lean_nat_dec_eq(v_bufCount_3332_, v___x_3339_);
if (v___x_3340_ == 0)
{
uint8_t v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v_st_3346_; lean_object* v___y_3347_; lean_object* v___y_3351_; lean_object* v___x_3364_; lean_object* v___x_3365_; uint8_t v___x_3366_; 
v___x_3341_ = 1;
v___x_3342_ = lean_array_fget_borrowed(v_buf_3331_, v_recvIdx_3334_);
v___x_3343_ = lean_box(0);
v___x_3344_ = lean_st_ref_swap(v___x_3342_, v___x_3343_);
v___x_3364_ = lean_unsigned_to_nat(1u);
v___x_3365_ = lean_nat_add(v_recvIdx_3334_, v___x_3364_);
lean_dec(v_recvIdx_3334_);
v___x_3366_ = lean_nat_dec_eq(v___x_3365_, v_capacity_3330_);
if (v___x_3366_ == 0)
{
v___y_3351_ = v___x_3365_;
goto v___jp_3350_;
}
else
{
lean_dec(v___x_3365_);
v___y_3351_ = v___x_3339_;
goto v___jp_3350_;
}
v___jp_3345_:
{
lean_object* v___x_3348_; uint8_t v_tag_3349_; 
v___x_3348_ = lean_st_ref_swap(v___y_3347_, v_st_3346_);
lean_dec(v___x_3348_);
v_tag_3349_ = 0;
struct lean_results_1 _res = {v___x_3344_, v_tag_3349_};
return _res;
}
v___jp_3350_:
{
lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3355_; 
v___x_3352_ = lean_unsigned_to_nat(1u);
v___x_3353_ = lean_nat_sub(v_bufCount_3332_, v___x_3352_);
lean_dec(v_bufCount_3332_);
lean_inc(v___y_3351_);
lean_inc(v_sendIdx_3333_);
lean_inc(v___x_3353_);
lean_inc_ref(v_buf_3331_);
lean_inc(v_capacity_3330_);
lean_inc_ref(v_consumers_3329_);
lean_inc_ref(v_producers_3328_);
if (v_isShared_3338_ == 0)
{
lean_ctor_set(v___x_3337_, 6, v___y_3351_);
lean_ctor_set(v___x_3337_, 4, v___x_3353_);
v___x_3355_ = v___x_3337_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3363_; 
v_reuseFailAlloc_3363_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3363_, 0, v_producers_3328_);
lean_ctor_set(v_reuseFailAlloc_3363_, 1, v_consumers_3329_);
lean_ctor_set(v_reuseFailAlloc_3363_, 2, v_capacity_3330_);
lean_ctor_set(v_reuseFailAlloc_3363_, 3, v_buf_3331_);
lean_ctor_set(v_reuseFailAlloc_3363_, 4, v___x_3353_);
lean_ctor_set(v_reuseFailAlloc_3363_, 5, v_sendIdx_3333_);
lean_ctor_set(v_reuseFailAlloc_3363_, 6, v___y_3351_);
lean_ctor_set_uint8(v_reuseFailAlloc_3363_, sizeof(void*)*7, v_closed_3335_);
v___x_3355_ = v_reuseFailAlloc_3363_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
lean_object* v___x_3356_; 
v___x_3356_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3328_);
if (!lean_is_scalar(v___x_3356_))
{
lean_object* v_val_3357_; lean_object* v_fst_3358_; lean_object* v_snd_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; 
lean_dec_ref(v___x_3355_);
v_val_3357_ = lean_ctor_get(v___x_3356_, 0);
lean_inc(v_val_3357_);
lean_dec_ref_known(v___x_3356_, 1);
v_fst_3358_ = lean_ctor_get(v_val_3357_, 0);
lean_inc(v_fst_3358_);
v_snd_3359_ = lean_ctor_get(v_val_3357_, 1);
lean_inc(v_snd_3359_);
lean_dec(v_val_3357_);
v___x_3360_ = lean_box(v___x_3341_);
v___x_3361_ = lean_io_promise_resolve(v___x_3360_, v_fst_3358_);
lean_dec(v_fst_3358_);
v___x_3362_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3362_, 0, v_snd_3359_);
lean_ctor_set(v___x_3362_, 1, v_consumers_3329_);
lean_ctor_set(v___x_3362_, 2, v_capacity_3330_);
lean_ctor_set(v___x_3362_, 3, v_buf_3331_);
lean_ctor_set(v___x_3362_, 4, v___x_3353_);
lean_ctor_set(v___x_3362_, 5, v_sendIdx_3333_);
lean_ctor_set(v___x_3362_, 6, v___y_3351_);
lean_ctor_set_uint8(v___x_3362_, sizeof(void*)*7, v_closed_3335_);
v_st_3346_ = v___x_3362_;
v___y_3347_ = v_a_3325_;
goto v___jp_3345_;
}
else
{
lean_dec(v___x_3353_);
lean_dec(v___y_3351_);
lean_dec(v_sendIdx_3333_);
lean_dec_ref(v_buf_3331_);
lean_dec(v_capacity_3330_);
lean_dec_ref(v_consumers_3329_);
v_st_3346_ = v___x_3355_;
v___y_3347_ = v_a_3325_;
goto v___jp_3345_;
}
}
}
}
else
{
lean_object* v___x_3367_; uint8_t v_tag_3368_; 
lean_del_object(v___x_3337_);
lean_dec(v_recvIdx_3334_);
lean_dec(v_sendIdx_3333_);
lean_dec(v_bufCount_3332_);
lean_dec_ref(v_buf_3331_);
lean_dec(v_capacity_3330_);
lean_dec_ref(v_consumers_3329_);
lean_dec_ref(v_producers_3328_);
v___x_3367_ = lean_box(0);
v_tag_3368_ = 0;
struct lean_results_1 _res = {v___x_3367_, v_tag_3368_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg___boxed(lean_object* v_a_3370_, lean_object* v___y_3371_){
_start:
{
lean_object* v_res_3372_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(v_a_3370_);
v_res_3372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3372_, 0, _res.v0);
}
lean_dec(v_a_3370_);
return v_res_3372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0(lean_object* v_00_u03b1_3373_, lean_object* v_a_3374_){
_start:
{
return l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(v_a_3374_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___boxed(lean_object* v_00_u03b1_3378_, lean_object* v_a_3379_, lean_object* v___y_3380_){
_start:
{
lean_object* v_res_3381_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0(v_00_u03b1_3378_, v_a_3379_);
v_res_3381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3381_, 0, _res.v0);
}
lean_dec(v_a_3379_);
return v_res_3381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(lean_object* v_w_3382_, lean_object* v_lose_3383_){
_start:
{
lean_object* v_finished_3385_; lean_object* v_promise_3386_; lean_object* v___x_3387_; uint8_t v___y_3389_; uint8_t v___x_3397_; 
v_finished_3385_ = lean_ctor_get(v_w_3382_, 0);
v_promise_3386_ = lean_ctor_get(v_w_3382_, 1);
v___x_3387_ = lean_st_ref_take(v_finished_3385_);
v___x_3397_ = lean_unbox(v___x_3387_);
lean_dec(v___x_3387_);
if (v___x_3397_ == 0)
{
uint8_t v___x_3398_; 
v___x_3398_ = 1;
v___y_3389_ = v___x_3398_;
goto v___jp_3388_;
}
else
{
uint8_t v___x_3399_; 
v___x_3399_ = 0;
v___y_3389_ = v___x_3399_;
goto v___jp_3388_;
}
v___jp_3388_:
{
uint8_t v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; 
v___x_3390_ = 1;
v___x_3391_ = lean_box(v___x_3390_);
v___x_3392_ = lean_st_ref_put(v_finished_3385_, v___x_3391_);
if (v___y_3389_ == 0)
{
lean_object* v___x_3393_; 
v___x_3393_ = lean_apply_1(v_lose_3383_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3393_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3393_);
lean_dec_ref(v___x_3393_);
return _res;
}
else
{
lean_object* v___x_3394_; lean_object* v___x_3395_; uint8_t v_tag_3396_; 
lean_dec_ref(v_lose_3383_);
v___x_3394_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__0));
v___x_3395_ = lean_io_promise_resolve(v___x_3394_, v_promise_3386_);
v_tag_3396_ = 0;
struct lean_results_1 _res = {v___x_3395_, v_tag_3396_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg___boxed(lean_object* v_w_3400_, lean_object* v_lose_3401_, lean_object* v___y_3402_){
_start:
{
lean_object* v_res_3403_; 
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(v_w_3400_, v_lose_3401_);
v_res_3403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3403_, 0, _res.v0);
}
lean_dec_ref(v_w_3400_);
return v_res_3403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1(lean_object* v_00_u03b1_3404_, lean_object* v_w_3405_, lean_object* v_lose_3406_){
_start:
{
return l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(v_w_3405_, v_lose_3406_);
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___boxed(lean_object* v_00_u03b1_3410_, lean_object* v_w_3411_, lean_object* v_lose_3412_, lean_object* v___y_3413_){
_start:
{
lean_object* v_res_3414_; 
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1(v_00_u03b1_3410_, v_w_3411_, v_lose_3412_);
v_res_3414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3414_, 0, _res.v0);
}
lean_dec_ref(v_w_3411_);
return v_res_3414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(lean_object* v_w_3415_, lean_object* v_lose_3416_, lean_object* v___y_3417_){
_start:
{
lean_object* v_finished_3419_; lean_object* v_promise_3420_; lean_object* v___x_3421_; uint8_t v___y_3423_; uint8_t v___x_3433_; 
v_finished_3419_ = lean_ctor_get(v_w_3415_, 0);
v_promise_3420_ = lean_ctor_get(v_w_3415_, 1);
v___x_3421_ = lean_st_ref_take(v_finished_3419_);
v___x_3433_ = lean_unbox(v___x_3421_);
lean_dec(v___x_3421_);
if (v___x_3433_ == 0)
{
uint8_t v___x_3434_; 
v___x_3434_ = 1;
v___y_3423_ = v___x_3434_;
goto v___jp_3422_;
}
else
{
uint8_t v___x_3435_; 
v___x_3435_ = 0;
v___y_3423_ = v___x_3435_;
goto v___jp_3422_;
}
v___jp_3422_:
{
uint8_t v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; 
v___x_3424_ = 1;
v___x_3425_ = lean_box(v___x_3424_);
v___x_3426_ = lean_st_ref_put(v_finished_3419_, v___x_3425_);
if (v___y_3423_ == 0)
{
lean_object* v___x_3427_; 
lean_inc(v___y_3417_);
v___x_3427_ = lean_apply_2(v_lose_3416_, v___y_3417_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3427_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3427_);
lean_dec_ref(v___x_3427_);
return _res;
}
else
{
lean_object* v___y_3428_; uint8_t v___y_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; uint8_t v_tag_3432_; 
lean_dec_ref(v_lose_3416_);
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(v___y_3417_);
v___y_3428_ = _res.v0;
v___y_3429_ = _res.v1;
}
v___x_3430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3430_, 0, v___y_3428_);
v___x_3431_ = lean_io_promise_resolve(v___x_3430_, v_promise_3420_);
v_tag_3432_ = 0;
struct lean_results_1 _res = {v___x_3431_, v_tag_3432_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg___boxed(lean_object* v_w_3436_, lean_object* v_lose_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_){
_start:
{
lean_object* v_res_3440_; 
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(v_w_3436_, v_lose_3437_, v___y_3438_);
v_res_3440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3440_, 0, _res.v0);
}
lean_dec(v___y_3438_);
lean_dec_ref(v_w_3436_);
return v_res_3440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2(lean_object* v_00_u03b1_3441_, lean_object* v_w_3442_, lean_object* v_lose_3443_, lean_object* v___y_3444_){
_start:
{
return l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(v_w_3442_, v_lose_3443_, v___y_3444_);
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___boxed(lean_object* v_00_u03b1_3448_, lean_object* v_w_3449_, lean_object* v_lose_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_){
_start:
{
lean_object* v_res_3453_; 
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2(v_00_u03b1_3448_, v_w_3449_, v_lose_3450_, v___y_3451_);
v_res_3453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3453_, 0, _res.v0);
}
lean_dec(v___y_3451_);
lean_dec_ref(v_w_3449_);
return v_res_3453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(lean_object* v_mutex_3454_, lean_object* v_k_3455_){
_start:
{
lean_object* v_ref_3457_; lean_object* v_mutex_3458_; lean_object* v___x_3459_; lean_object* v_r_3460_; 
v_ref_3457_ = lean_ctor_get(v_mutex_3454_, 0);
lean_inc(v_ref_3457_);
v_mutex_3458_ = lean_ctor_get(v_mutex_3454_, 1);
lean_inc(v_mutex_3458_);
lean_dec_ref(v_mutex_3454_);
v___x_3459_ = lean_io_basemutex_lock(v_mutex_3458_);
v_r_3460_ = lean_apply_2(v_k_3455_, v_ref_3457_, lean_box(0));
if (lean_ptr_tag(v_r_3460_) == 0)
{
lean_object* v_a_3461_; lean_object* v___x_3462_; uint8_t v_tag_3463_; 
v_a_3461_ = lean_ctor_get(v_r_3460_, 0);
lean_inc(v_a_3461_);
lean_dec_ref_known(v_r_3460_, 1);
v___x_3462_ = lean_io_basemutex_unlock(v_mutex_3458_);
lean_dec(v_mutex_3458_);
v_tag_3463_ = 0;
struct lean_results_1 _res = {v_a_3461_, v_tag_3463_};
return _res;
}
else
{
lean_object* v_a_3464_; lean_object* v___x_3465_; uint8_t v_tag_3466_; 
v_a_3464_ = lean_ctor_get(v_r_3460_, 0);
lean_inc(v_a_3464_);
lean_dec_ref_known(v_r_3460_, 1);
v___x_3465_ = lean_io_basemutex_unlock(v_mutex_3458_);
lean_dec(v_mutex_3458_);
v_tag_3466_ = 1;
struct lean_results_1 _res = {v_a_3464_, v_tag_3466_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg___boxed(lean_object* v_mutex_3467_, lean_object* v_k_3468_, lean_object* v___y_3469_){
_start:
{
lean_object* v_res_3470_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(v_mutex_3467_, v_k_3468_);
v_res_3470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3470_, 0, _res.v0);
}
return v_res_3470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3(lean_object* v_00_u03b1_3471_, lean_object* v_00_u03b2_3472_, lean_object* v_mutex_3473_, lean_object* v_k_3474_){
_start:
{
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(v_mutex_3473_, v_k_3474_);
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___boxed(lean_object* v_00_u03b1_3478_, lean_object* v_00_u03b2_3479_, lean_object* v_mutex_3480_, lean_object* v_k_3481_, lean_object* v___y_3482_){
_start:
{
lean_object* v_res_3483_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3(v_00_u03b1_3478_, v_00_u03b2_3479_, v_mutex_3480_, v_k_3481_);
v_res_3483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3483_, 0, _res.v0);
}
return v_res_3483_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0(lean_object* v___x_3484_){
_start:
{
uint8_t v_tag_3486_; 
v_tag_3486_ = 0;
struct lean_results_1 _res = {v___x_3484_, v_tag_3486_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0___boxed(lean_object* v___x_3487_, lean_object* v___y_3488_){
_start:
{
lean_object* v_res_3489_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0(v___x_3487_);
v_res_3489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3489_, 0, _res.v0);
}
return v_res_3489_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2(uint8_t v_____do__lift_3490_, lean_object* v___y_3491_){
_start:
{
lean_object* v___x_3493_; lean_object* v_producers_3494_; lean_object* v_consumers_3495_; lean_object* v_capacity_3496_; lean_object* v_buf_3497_; lean_object* v_bufCount_3498_; lean_object* v_sendIdx_3499_; lean_object* v_recvIdx_3500_; uint8_t v_closed_3501_; lean_object* v___x_3503_; uint8_t v_isShared_3504_; uint8_t v_isSharedCheck_3518_; 
v___x_3493_ = lean_st_ref_get(v___y_3491_);
v_producers_3494_ = lean_ctor_get(v___x_3493_, 0);
v_consumers_3495_ = lean_ctor_get(v___x_3493_, 1);
v_capacity_3496_ = lean_ctor_get(v___x_3493_, 2);
v_buf_3497_ = lean_ctor_get(v___x_3493_, 3);
v_bufCount_3498_ = lean_ctor_get(v___x_3493_, 4);
v_sendIdx_3499_ = lean_ctor_get(v___x_3493_, 5);
v_recvIdx_3500_ = lean_ctor_get(v___x_3493_, 6);
v_closed_3501_ = lean_ctor_get_uint8(v___x_3493_, sizeof(void*)*7);
v_isSharedCheck_3518_ = !lean_is_exclusive(v___x_3493_);
if (v_isSharedCheck_3518_ == 0)
{
v___x_3503_ = v___x_3493_;
v_isShared_3504_ = v_isSharedCheck_3518_;
goto v_resetjp_3502_;
}
else
{
lean_inc(v_recvIdx_3500_);
lean_inc(v_sendIdx_3499_);
lean_inc(v_bufCount_3498_);
lean_inc(v_buf_3497_);
lean_inc(v_capacity_3496_);
lean_inc(v_consumers_3495_);
lean_inc(v_producers_3494_);
lean_dec(v___x_3493_);
v___x_3503_ = lean_box(0);
v_isShared_3504_ = v_isSharedCheck_3518_;
goto v_resetjp_3502_;
}
v_resetjp_3502_:
{
lean_object* v___x_3505_; 
v___x_3505_ = l_Std_Queue_dequeue_x3f___redArg(v_consumers_3495_);
if (!lean_is_scalar(v___x_3505_))
{
lean_object* v_val_3508_; lean_object* v_fst_3509_; lean_object* v_snd_3510_; lean_object* v___x_3511_; lean_object* v___x_3513_; 
v_val_3508_ = lean_ctor_get(v___x_3505_, 0);
lean_inc(v_val_3508_);
lean_dec_ref_known(v___x_3505_, 1);
v_fst_3509_ = lean_ctor_get(v_val_3508_, 0);
lean_inc(v_fst_3509_);
v_snd_3510_ = lean_ctor_get(v_val_3508_, 1);
lean_inc(v_snd_3510_);
lean_dec(v_val_3508_);
v___x_3511_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_fst_3509_, v_____do__lift_3490_);
lean_dec(v_fst_3509_);
if (v_isShared_3504_ == 0)
{
lean_ctor_set(v___x_3503_, 1, v_snd_3510_);
v___x_3513_ = v___x_3503_;
goto v_reusejp_3512_;
}
else
{
lean_object* v_reuseFailAlloc_3517_; 
v_reuseFailAlloc_3517_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3517_, 0, v_producers_3494_);
lean_ctor_set(v_reuseFailAlloc_3517_, 1, v_snd_3510_);
lean_ctor_set(v_reuseFailAlloc_3517_, 2, v_capacity_3496_);
lean_ctor_set(v_reuseFailAlloc_3517_, 3, v_buf_3497_);
lean_ctor_set(v_reuseFailAlloc_3517_, 4, v_bufCount_3498_);
lean_ctor_set(v_reuseFailAlloc_3517_, 5, v_sendIdx_3499_);
lean_ctor_set(v_reuseFailAlloc_3517_, 6, v_recvIdx_3500_);
lean_ctor_set_uint8(v_reuseFailAlloc_3517_, sizeof(void*)*7, v_closed_3501_);
v___x_3513_ = v_reuseFailAlloc_3517_;
goto v_reusejp_3512_;
}
v_reusejp_3512_:
{
lean_object* v___x_3514_; lean_object* v___x_3515_; uint8_t v_tag_3516_; 
v___x_3514_ = lean_box(0);
v___x_3515_ = lean_st_ref_swap(v___y_3491_, v___x_3513_);
lean_dec(v___x_3515_);
v_tag_3516_ = 0;
struct lean_results_1 _res = {v___x_3514_, v_tag_3516_};
return _res;
}
}
else
{
lean_object* v___x_3506_; uint8_t v_tag_3507_; 
lean_del_object(v___x_3503_);
lean_dec(v_recvIdx_3500_);
lean_dec(v_sendIdx_3499_);
lean_dec(v_bufCount_3498_);
lean_dec_ref(v_buf_3497_);
lean_dec(v_capacity_3496_);
lean_dec_ref(v_producers_3494_);
v___x_3506_ = lean_box(0);
v_tag_3507_ = 0;
struct lean_results_1 _res = {v___x_3506_, v_tag_3507_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2___boxed(lean_object* v_____do__lift_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_){
_start:
{
uint8_t v_____do__lift_3241__boxed_3522_; lean_object* v_res_3523_; 
v_____do__lift_3241__boxed_3522_ = lean_unbox(v_____do__lift_3519_);
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2(v_____do__lift_3241__boxed_3522_, v___y_3520_);
v_res_3523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3523_, 0, _res.v0);
}
lean_dec(v___y_3520_);
return v_res_3523_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3(lean_object* v_waiter_3524_, lean_object* v___f_3525_, uint8_t v_____do__lift_3526_, lean_object* v___y_3527_){
_start:
{
if (v_____do__lift_3526_ == 0)
{
lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v_producers_3531_; lean_object* v_consumers_3532_; lean_object* v_capacity_3533_; lean_object* v_buf_3534_; lean_object* v_bufCount_3535_; lean_object* v_sendIdx_3536_; lean_object* v_recvIdx_3537_; uint8_t v_closed_3538_; lean_object* v___x_3540_; uint8_t v_isShared_3541_; uint8_t v_isSharedCheck_3553_; 
v___x_3529_ = lean_io_promise_new();
v___x_3530_ = lean_st_ref_take(v___y_3527_);
v_producers_3531_ = lean_ctor_get(v___x_3530_, 0);
v_consumers_3532_ = lean_ctor_get(v___x_3530_, 1);
v_capacity_3533_ = lean_ctor_get(v___x_3530_, 2);
v_buf_3534_ = lean_ctor_get(v___x_3530_, 3);
v_bufCount_3535_ = lean_ctor_get(v___x_3530_, 4);
v_sendIdx_3536_ = lean_ctor_get(v___x_3530_, 5);
v_recvIdx_3537_ = lean_ctor_get(v___x_3530_, 6);
v_closed_3538_ = lean_ctor_get_uint8(v___x_3530_, sizeof(void*)*7);
v_isSharedCheck_3553_ = !lean_is_exclusive(v___x_3530_);
if (v_isSharedCheck_3553_ == 0)
{
v___x_3540_ = v___x_3530_;
v_isShared_3541_ = v_isSharedCheck_3553_;
goto v_resetjp_3539_;
}
else
{
lean_inc(v_recvIdx_3537_);
lean_inc(v_sendIdx_3536_);
lean_inc(v_bufCount_3535_);
lean_inc(v_buf_3534_);
lean_inc(v_capacity_3533_);
lean_inc(v_consumers_3532_);
lean_inc(v_producers_3531_);
lean_dec(v___x_3530_);
v___x_3540_ = lean_box(0);
v_isShared_3541_ = v_isSharedCheck_3553_;
goto v_resetjp_3539_;
}
v_resetjp_3539_:
{
lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3546_; 
v___x_3542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3542_, 0, v_waiter_3524_);
lean_inc(v___x_3529_);
v___x_3543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3543_, 0, v___x_3529_);
lean_ctor_set(v___x_3543_, 1, v___x_3542_);
v___x_3544_ = l_Std_Queue_enqueue___redArg(v___x_3543_, v_consumers_3532_);
if (v_isShared_3541_ == 0)
{
lean_ctor_set(v___x_3540_, 1, v___x_3544_);
v___x_3546_ = v___x_3540_;
goto v_reusejp_3545_;
}
else
{
lean_object* v_reuseFailAlloc_3552_; 
v_reuseFailAlloc_3552_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3552_, 0, v_producers_3531_);
lean_ctor_set(v_reuseFailAlloc_3552_, 1, v___x_3544_);
lean_ctor_set(v_reuseFailAlloc_3552_, 2, v_capacity_3533_);
lean_ctor_set(v_reuseFailAlloc_3552_, 3, v_buf_3534_);
lean_ctor_set(v_reuseFailAlloc_3552_, 4, v_bufCount_3535_);
lean_ctor_set(v_reuseFailAlloc_3552_, 5, v_sendIdx_3536_);
lean_ctor_set(v_reuseFailAlloc_3552_, 6, v_recvIdx_3537_);
lean_ctor_set_uint8(v_reuseFailAlloc_3552_, sizeof(void*)*7, v_closed_3538_);
v___x_3546_ = v_reuseFailAlloc_3552_;
goto v_reusejp_3545_;
}
v_reusejp_3545_:
{
lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; 
v___x_3547_ = lean_st_ref_put(v___y_3527_, v___x_3546_);
v___x_3548_ = lean_io_promise_result_opt(v___x_3529_);
lean_dec(v___x_3529_);
v___x_3549_ = lean_unsigned_to_nat(0u);
return l_EIO_chainTask___redArg(v___x_3548_, v___f_3525_, v___x_3549_, v_____do__lift_3526_);
}
}
}
else
{
lean_object* v___x_3554_; lean_object* v_lose_3555_; lean_object* v___y_3556_; uint8_t v___y_3557_; 
lean_dec_ref(v___f_3525_);
v___x_3554_ = lean_box(v_____do__lift_3526_);
v_lose_3555_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v_lose_3555_, 0, v___x_3554_);
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(v_waiter_3524_, v_lose_3555_, v___y_3527_);
v___y_3556_ = _res.v0;
v___y_3557_ = _res.v1;
}
lean_dec_ref(v_waiter_3524_);
struct lean_results_1 _res = {v___y_3556_, v___y_3557_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3___boxed(lean_object* v_waiter_3558_, lean_object* v___f_3559_, lean_object* v_____do__lift_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_){
_start:
{
uint8_t v_____do__lift_3291__boxed_3563_; lean_object* v_res_3564_; 
v_____do__lift_3291__boxed_3563_ = lean_unbox(v_____do__lift_3560_);
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3(v_waiter_3558_, v___f_3559_, v_____do__lift_3291__boxed_3563_, v___y_3561_);
v_res_3564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3564_, 0, _res.v0);
}
lean_dec(v___y_3561_);
return v_res_3564_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4(lean_object* v___f_3565_, lean_object* v___y_3566_){
_start:
{
lean_object* v___x_3568_; lean_object* v_bufCount_3569_; uint8_t v_closed_3570_; lean_object* v___x_3571_; uint8_t v___x_3572_; 
v___x_3568_ = lean_st_ref_get(v___y_3566_);
v_bufCount_3569_ = lean_ctor_get(v___x_3568_, 4);
lean_inc(v_bufCount_3569_);
v_closed_3570_ = lean_ctor_get_uint8(v___x_3568_, sizeof(void*)*7);
lean_dec(v___x_3568_);
v___x_3571_ = lean_unsigned_to_nat(0u);
v___x_3572_ = lean_nat_dec_eq(v_bufCount_3569_, v___x_3571_);
lean_dec(v_bufCount_3569_);
if (v___x_3572_ == 0)
{
uint8_t v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; 
v___x_3573_ = 1;
v___x_3574_ = lean_box(v___x_3573_);
lean_inc(v___y_3566_);
v___x_3575_ = lean_apply_3(v___f_3565_, v___x_3574_, v___y_3566_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3575_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3575_);
lean_dec_ref(v___x_3575_);
return _res;
}
else
{
lean_object* v___x_3576_; lean_object* v___x_3577_; 
v___x_3576_ = lean_box(v_closed_3570_);
lean_inc(v___y_3566_);
v___x_3577_ = lean_apply_3(v___f_3565_, v___x_3576_, v___y_3566_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3577_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3577_);
lean_dec_ref(v___x_3577_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4___boxed(lean_object* v___f_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_){
_start:
{
lean_object* v_res_3581_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4(v___f_3578_, v___y_3579_);
v_res_3581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3581_, 0, _res.v0);
}
lean_dec(v___y_3579_);
return v_res_3581_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1(lean_object* v_waiter_3584_, lean_object* v_ch_3585_, lean_object* v_x_3586_){
_start:
{
if (!lean_is_scalar(v_x_3586_))
{
lean_object* v_val_3590_; uint8_t v___x_3591_; 
v_val_3590_ = lean_ctor_get(v_x_3586_, 0);
v___x_3591_ = lean_unbox(v_val_3590_);
if (v___x_3591_ == 0)
{
lean_object* v___f_3592_; lean_object* v___y_3593_; uint8_t v___y_3594_; 
lean_dec_ref(v_ch_3585_);
v___f_3592_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___closed__0));
{
struct lean_results_1 _res = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(v_waiter_3584_, v___f_3592_);
v___y_3593_ = _res.v0;
v___y_3594_ = _res.v1;
}
lean_dec_ref(v_waiter_3584_);
struct lean_results_1 _res = {v___y_3593_, v___y_3594_};
return _res;
}
else
{
return l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(v_ch_3585_, v_waiter_3584_);
}
}
else
{
lean_object* v___x_3588_; uint8_t v_tag_3589_; 
lean_dec_ref(v_ch_3585_);
lean_dec_ref(v_waiter_3584_);
v___x_3588_ = lean_box(0);
v_tag_3589_ = 0;
struct lean_results_1 _res = {v___x_3588_, v_tag_3589_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___boxed(lean_object* v_waiter_3597_, lean_object* v_ch_3598_, lean_object* v_x_3599_, lean_object* v___y_3600_){
_start:
{
lean_object* v_res_3601_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1(v_waiter_3597_, v_ch_3598_, v_x_3599_);
v_res_3601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3601_, 0, _res.v0);
}
lean_dec(v_x_3599_);
return v_res_3601_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(lean_object* v_ch_3602_, lean_object* v_waiter_3603_){
_start:
{
lean_object* v___f_3605_; lean_object* v___f_3606_; lean_object* v___f_3607_; 
lean_inc_ref(v_ch_3602_);
lean_inc_ref(v_waiter_3603_);
v___f_3605_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_3605_, 0, v_waiter_3603_);
lean_closure_set(v___f_3605_, 1, v_ch_3602_);
v___f_3606_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3___boxed), 5, 2);
lean_closure_set(v___f_3606_, 0, v_waiter_3603_);
lean_closure_set(v___f_3606_, 1, v___f_3605_);
v___f_3607_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_3607_, 0, v___f_3606_);
return l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(v_ch_3602_, v___f_3607_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___boxed(lean_object* v_ch_3610_, lean_object* v_waiter_3611_, lean_object* v_a_3612_){
_start:
{
lean_object* v_res_3613_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(v_ch_3610_, v_waiter_3611_);
v_res_3613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3613_, 0, _res.v0);
}
return v_res_3613_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux(lean_object* v_00_u03b1_3614_, lean_object* v_ch_3615_, lean_object* v_waiter_3616_){
_start:
{
return l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(v_ch_3615_, v_waiter_3616_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___boxed(lean_object* v_00_u03b1_3620_, lean_object* v_ch_3621_, lean_object* v_waiter_3622_, lean_object* v_a_3623_){
_start:
{
lean_object* v_res_3624_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux(v_00_u03b1_3620_, v_ch_3621_, v_waiter_3622_);
v_res_3624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3624_, 0, _res.v0);
}
return v_res_3624_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0(lean_object* v_x_3625_, lean_object* v_x_3626_){
_start:
{
if (lean_ptr_tag(v_x_3626_) == 0)
{
lean_object* v_a_3628_; lean_object* v___x_3630_; uint8_t v_isShared_3631_; uint8_t v_isSharedCheck_3636_; 
lean_dec_ref(v_x_3625_);
v_a_3628_ = lean_ctor_get(v_x_3626_, 0);
v_isSharedCheck_3636_ = !lean_is_exclusive(v_x_3626_);
if (v_isSharedCheck_3636_ == 0)
{
v___x_3630_ = v_x_3626_;
v_isShared_3631_ = v_isSharedCheck_3636_;
goto v_resetjp_3629_;
}
else
{
lean_inc(v_a_3628_);
lean_dec(v_x_3626_);
v___x_3630_ = lean_box(0);
v_isShared_3631_ = v_isSharedCheck_3636_;
goto v_resetjp_3629_;
}
v_resetjp_3629_:
{
lean_object* v___x_3633_; 
if (v_isShared_3631_ == 0)
{
v___x_3633_ = v___x_3630_;
goto v_reusejp_3632_;
}
else
{
lean_object* v_reuseFailAlloc_3635_; 
v_reuseFailAlloc_3635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3635_, 0, v_a_3628_);
v___x_3633_ = v_reuseFailAlloc_3635_;
goto v_reusejp_3632_;
}
v_reusejp_3632_:
{
lean_object* v___x_3634_; 
v___x_3634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3634_, 0, v___x_3633_);
return v___x_3634_;
}
}
}
else
{
lean_object* v___x_3637_; 
lean_dec_ref_known(v_x_3626_, 1);
v___x_3637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3637_, 0, v_x_3625_);
return v___x_3637_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0___boxed(lean_object* v_x_3638_, lean_object* v_x_3639_, lean_object* v___y_3640_){
_start:
{
lean_object* v_res_3641_; 
v_res_3641_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0(v_x_3638_, v_x_3639_);
return v_res_3641_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1(lean_object* v___x_3642_, uint8_t v___x_3643_, lean_object* v___f_3644_, lean_object* v_____r_3645_, lean_object* v_st_3646_, lean_object* v___y_3647_){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; 
v___x_3649_ = lean_st_ref_swap(v___y_3647_, v_st_3646_);
lean_dec(v___x_3649_);
v___x_3650_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
v___x_3651_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3642_, v___x_3643_, v___x_3650_, v___f_3644_);
return v___x_3651_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1___boxed(lean_object* v___x_3652_, lean_object* v___x_3653_, lean_object* v___f_3654_, lean_object* v_____r_3655_, lean_object* v_st_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_){
_start:
{
uint8_t v___x_3459__boxed_3659_; lean_object* v_res_3660_; 
v___x_3459__boxed_3659_ = lean_unbox(v___x_3653_);
v_res_3660_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1(v___x_3652_, v___x_3459__boxed_3659_, v___f_3654_, v_____r_3655_, v_st_3656_, v___y_3657_);
lean_dec(v___y_3657_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2(lean_object* v_snd_3661_, lean_object* v_consumers_3662_, lean_object* v_capacity_3663_, lean_object* v_buf_3664_, lean_object* v___x_3665_, lean_object* v_sendIdx_3666_, lean_object* v___y_3667_, uint8_t v_closed_3668_, lean_object* v___f_3669_, lean_object* v_a_3670_, lean_object* v_x_3671_){
_start:
{
if (lean_ptr_tag(v_x_3671_) == 0)
{
lean_object* v_a_3673_; lean_object* v___x_3675_; uint8_t v_isShared_3676_; uint8_t v_isSharedCheck_3681_; 
lean_dec_ref(v___f_3669_);
lean_dec(v___y_3667_);
lean_dec(v_sendIdx_3666_);
lean_dec(v___x_3665_);
lean_dec_ref(v_buf_3664_);
lean_dec(v_capacity_3663_);
lean_dec_ref(v_consumers_3662_);
lean_dec_ref(v_snd_3661_);
v_a_3673_ = lean_ctor_get(v_x_3671_, 0);
v_isSharedCheck_3681_ = !lean_is_exclusive(v_x_3671_);
if (v_isSharedCheck_3681_ == 0)
{
v___x_3675_ = v_x_3671_;
v_isShared_3676_ = v_isSharedCheck_3681_;
goto v_resetjp_3674_;
}
else
{
lean_inc(v_a_3673_);
lean_dec(v_x_3671_);
v___x_3675_ = lean_box(0);
v_isShared_3676_ = v_isSharedCheck_3681_;
goto v_resetjp_3674_;
}
v_resetjp_3674_:
{
lean_object* v___x_3678_; 
if (v_isShared_3676_ == 0)
{
v___x_3678_ = v___x_3675_;
goto v_reusejp_3677_;
}
else
{
lean_object* v_reuseFailAlloc_3680_; 
v_reuseFailAlloc_3680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3680_, 0, v_a_3673_);
v___x_3678_ = v_reuseFailAlloc_3680_;
goto v_reusejp_3677_;
}
v_reusejp_3677_:
{
lean_object* v___x_3679_; 
v___x_3679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3679_, 0, v___x_3678_);
return v___x_3679_;
}
}
}
else
{
lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; 
lean_dec_ref_known(v_x_3671_, 1);
v___x_3682_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3682_, 0, v_snd_3661_);
lean_ctor_set(v___x_3682_, 1, v_consumers_3662_);
lean_ctor_set(v___x_3682_, 2, v_capacity_3663_);
lean_ctor_set(v___x_3682_, 3, v_buf_3664_);
lean_ctor_set(v___x_3682_, 4, v___x_3665_);
lean_ctor_set(v___x_3682_, 5, v_sendIdx_3666_);
lean_ctor_set(v___x_3682_, 6, v___y_3667_);
lean_ctor_set_uint8(v___x_3682_, sizeof(void*)*7, v_closed_3668_);
v___x_3683_ = lean_box(0);
lean_inc(v_a_3670_);
v___x_3684_ = lean_apply_4(v___f_3669_, v___x_3683_, v___x_3682_, v_a_3670_, lean_box(0));
return v___x_3684_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2___boxed(lean_object* v_snd_3685_, lean_object* v_consumers_3686_, lean_object* v_capacity_3687_, lean_object* v_buf_3688_, lean_object* v___x_3689_, lean_object* v_sendIdx_3690_, lean_object* v___y_3691_, lean_object* v_closed_3692_, lean_object* v___f_3693_, lean_object* v_a_3694_, lean_object* v_x_3695_, lean_object* v___y_3696_){
_start:
{
uint8_t v_closed_boxed_3697_; lean_object* v_res_3698_; 
v_closed_boxed_3697_ = lean_unbox(v_closed_3692_);
v_res_3698_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2(v_snd_3685_, v_consumers_3686_, v_capacity_3687_, v_buf_3688_, v___x_3689_, v_sendIdx_3690_, v___y_3691_, v_closed_boxed_3697_, v___f_3693_, v_a_3694_, v_x_3695_);
lean_dec(v_a_3694_);
return v_res_3698_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3(lean_object* v___x_3699_, uint8_t v___x_3700_, lean_object* v_bufCount_3701_, lean_object* v_producers_3702_, lean_object* v_consumers_3703_, lean_object* v_capacity_3704_, lean_object* v_buf_3705_, lean_object* v_sendIdx_3706_, uint8_t v_closed_3707_, lean_object* v_a_3708_, uint8_t v___x_3709_, lean_object* v_recvIdx_3710_, lean_object* v_x_3711_){
_start:
{
if (lean_ptr_tag(v_x_3711_) == 0)
{
lean_object* v___x_3713_; 
lean_dec(v_sendIdx_3706_);
lean_dec_ref(v_buf_3705_);
lean_dec(v_capacity_3704_);
lean_dec_ref(v_consumers_3703_);
lean_dec_ref(v_producers_3702_);
lean_dec(v___x_3699_);
v___x_3713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3713_, 0, v_x_3711_);
return v___x_3713_;
}
else
{
lean_object* v___f_3714_; lean_object* v___x_3715_; lean_object* v___f_3716_; lean_object* v___y_3718_; lean_object* v___x_3741_; lean_object* v___x_3742_; uint8_t v___x_3743_; 
v___f_3714_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3714_, 0, v_x_3711_);
v___x_3715_ = lean_box(v___x_3700_);
lean_inc_ref(v___f_3714_);
lean_inc(v___x_3699_);
v___f_3716_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1___boxed), 7, 3);
lean_closure_set(v___f_3716_, 0, v___x_3699_);
lean_closure_set(v___f_3716_, 1, v___x_3715_);
lean_closure_set(v___f_3716_, 2, v___f_3714_);
v___x_3741_ = lean_unsigned_to_nat(1u);
v___x_3742_ = lean_nat_add(v_recvIdx_3710_, v___x_3741_);
v___x_3743_ = lean_nat_dec_eq(v___x_3742_, v_capacity_3704_);
if (v___x_3743_ == 0)
{
v___y_3718_ = v___x_3742_;
goto v___jp_3717_;
}
else
{
lean_dec(v___x_3742_);
lean_inc(v___x_3699_);
v___y_3718_ = v___x_3699_;
goto v___jp_3717_;
}
v___jp_3717_:
{
lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; 
v___x_3719_ = lean_unsigned_to_nat(1u);
v___x_3720_ = lean_nat_sub(v_bufCount_3701_, v___x_3719_);
lean_inc(v___y_3718_);
lean_inc(v_sendIdx_3706_);
lean_inc(v___x_3720_);
lean_inc_ref(v_buf_3705_);
lean_inc(v_capacity_3704_);
lean_inc_ref(v_consumers_3703_);
lean_inc_ref(v_producers_3702_);
v___x_3721_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3721_, 0, v_producers_3702_);
lean_ctor_set(v___x_3721_, 1, v_consumers_3703_);
lean_ctor_set(v___x_3721_, 2, v_capacity_3704_);
lean_ctor_set(v___x_3721_, 3, v_buf_3705_);
lean_ctor_set(v___x_3721_, 4, v___x_3720_);
lean_ctor_set(v___x_3721_, 5, v_sendIdx_3706_);
lean_ctor_set(v___x_3721_, 6, v___y_3718_);
lean_ctor_set_uint8(v___x_3721_, sizeof(void*)*7, v_closed_3707_);
v___x_3722_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3702_);
if (!lean_is_scalar(v___x_3722_))
{
lean_object* v_val_3725_; lean_object* v___x_3727_; uint8_t v_isShared_3728_; uint8_t v_isSharedCheck_3740_; 
lean_dec_ref_known(v___x_3721_, 7);
lean_dec_ref(v___f_3714_);
v_val_3725_ = lean_ctor_get(v___x_3722_, 0);
v_isSharedCheck_3740_ = !lean_is_exclusive(v___x_3722_);
if (v_isSharedCheck_3740_ == 0)
{
v___x_3727_ = v___x_3722_;
v_isShared_3728_ = v_isSharedCheck_3740_;
goto v_resetjp_3726_;
}
else
{
lean_inc(v_val_3725_);
lean_dec(v___x_3722_);
v___x_3727_ = lean_box(0);
v_isShared_3728_ = v_isSharedCheck_3740_;
goto v_resetjp_3726_;
}
v_resetjp_3726_:
{
lean_object* v_fst_3729_; lean_object* v_snd_3730_; lean_object* v___x_3731_; lean_object* v___f_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3736_; 
v_fst_3729_ = lean_ctor_get(v_val_3725_, 0);
lean_inc(v_fst_3729_);
v_snd_3730_ = lean_ctor_get(v_val_3725_, 1);
lean_inc(v_snd_3730_);
lean_dec(v_val_3725_);
v___x_3731_ = lean_box(v_closed_3707_);
lean_inc(v_a_3708_);
v___f_3732_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2___boxed), 12, 10);
lean_closure_set(v___f_3732_, 0, v_snd_3730_);
lean_closure_set(v___f_3732_, 1, v_consumers_3703_);
lean_closure_set(v___f_3732_, 2, v_capacity_3704_);
lean_closure_set(v___f_3732_, 3, v_buf_3705_);
lean_closure_set(v___f_3732_, 4, v___x_3720_);
lean_closure_set(v___f_3732_, 5, v_sendIdx_3706_);
lean_closure_set(v___f_3732_, 6, v___y_3718_);
lean_closure_set(v___f_3732_, 7, v___x_3731_);
lean_closure_set(v___f_3732_, 8, v___f_3716_);
lean_closure_set(v___f_3732_, 9, v_a_3708_);
v___x_3733_ = lean_box(v___x_3709_);
v___x_3734_ = lean_io_promise_resolve(v___x_3733_, v_fst_3729_);
lean_dec(v_fst_3729_);
if (v_isShared_3728_ == 0)
{
lean_ctor_set(v___x_3727_, 0, v___x_3734_);
v___x_3736_ = v___x_3727_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3739_; 
v_reuseFailAlloc_3739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3739_, 0, v___x_3734_);
v___x_3736_ = v_reuseFailAlloc_3739_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
lean_object* v___x_3737_; lean_object* v___x_3738_; 
v___x_3737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3737_, 0, v___x_3736_);
v___x_3738_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3699_, v___x_3700_, v___x_3737_, v___f_3732_);
return v___x_3738_;
}
}
}
else
{
lean_object* v___x_3723_; lean_object* v___x_3724_; 
lean_dec(v___x_3720_);
lean_dec(v___y_3718_);
lean_dec_ref(v___f_3716_);
lean_dec(v_sendIdx_3706_);
lean_dec_ref(v_buf_3705_);
lean_dec(v_capacity_3704_);
lean_dec_ref(v_consumers_3703_);
v___x_3723_ = lean_box(0);
v___x_3724_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1(v___x_3699_, v___x_3700_, v___f_3714_, v___x_3723_, v___x_3721_, v_a_3708_);
return v___x_3724_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3___boxed(lean_object* v___x_3744_, lean_object* v___x_3745_, lean_object* v_bufCount_3746_, lean_object* v_producers_3747_, lean_object* v_consumers_3748_, lean_object* v_capacity_3749_, lean_object* v_buf_3750_, lean_object* v_sendIdx_3751_, lean_object* v_closed_3752_, lean_object* v_a_3753_, lean_object* v___x_3754_, lean_object* v_recvIdx_3755_, lean_object* v_x_3756_, lean_object* v___y_3757_){
_start:
{
uint8_t v___x_3528__boxed_3758_; uint8_t v_closed_boxed_3759_; uint8_t v___x_3529__boxed_3760_; lean_object* v_res_3761_; 
v___x_3528__boxed_3758_ = lean_unbox(v___x_3745_);
v_closed_boxed_3759_ = lean_unbox(v_closed_3752_);
v___x_3529__boxed_3760_ = lean_unbox(v___x_3754_);
v_res_3761_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3(v___x_3744_, v___x_3528__boxed_3758_, v_bufCount_3746_, v_producers_3747_, v_consumers_3748_, v_capacity_3749_, v_buf_3750_, v_sendIdx_3751_, v_closed_boxed_3759_, v_a_3753_, v___x_3529__boxed_3760_, v_recvIdx_3755_, v_x_3756_);
lean_dec(v_recvIdx_3755_);
lean_dec(v_a_3753_);
lean_dec(v_bufCount_3746_);
return v_res_3761_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4(lean_object* v_a_3762_, lean_object* v_x_3763_){
_start:
{
if (lean_ptr_tag(v_x_3763_) == 0)
{
lean_object* v_a_3765_; lean_object* v___x_3767_; uint8_t v_isShared_3768_; uint8_t v_isSharedCheck_3773_; 
v_a_3765_ = lean_ctor_get(v_x_3763_, 0);
v_isSharedCheck_3773_ = !lean_is_exclusive(v_x_3763_);
if (v_isSharedCheck_3773_ == 0)
{
v___x_3767_ = v_x_3763_;
v_isShared_3768_ = v_isSharedCheck_3773_;
goto v_resetjp_3766_;
}
else
{
lean_inc(v_a_3765_);
lean_dec(v_x_3763_);
v___x_3767_ = lean_box(0);
v_isShared_3768_ = v_isSharedCheck_3773_;
goto v_resetjp_3766_;
}
v_resetjp_3766_:
{
lean_object* v___x_3770_; 
if (v_isShared_3768_ == 0)
{
v___x_3770_ = v___x_3767_;
goto v_reusejp_3769_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v_a_3765_);
v___x_3770_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3769_;
}
v_reusejp_3769_:
{
lean_object* v___x_3771_; 
v___x_3771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3771_, 0, v___x_3770_);
return v___x_3771_;
}
}
}
else
{
lean_object* v_a_3774_; lean_object* v___x_3776_; uint8_t v_isShared_3777_; uint8_t v_isSharedCheck_3802_; 
v_a_3774_ = lean_ctor_get(v_x_3763_, 0);
v_isSharedCheck_3802_ = !lean_is_exclusive(v_x_3763_);
if (v_isSharedCheck_3802_ == 0)
{
v___x_3776_ = v_x_3763_;
v_isShared_3777_ = v_isSharedCheck_3802_;
goto v_resetjp_3775_;
}
else
{
lean_inc(v_a_3774_);
lean_dec(v_x_3763_);
v___x_3776_ = lean_box(0);
v_isShared_3777_ = v_isSharedCheck_3802_;
goto v_resetjp_3775_;
}
v_resetjp_3775_:
{
lean_object* v_producers_3778_; lean_object* v_consumers_3779_; lean_object* v_capacity_3780_; lean_object* v_buf_3781_; lean_object* v_bufCount_3782_; lean_object* v_sendIdx_3783_; lean_object* v_recvIdx_3784_; uint8_t v_closed_3785_; lean_object* v___x_3786_; uint8_t v___x_3787_; 
v_producers_3778_ = lean_ctor_get(v_a_3774_, 0);
lean_inc_ref(v_producers_3778_);
v_consumers_3779_ = lean_ctor_get(v_a_3774_, 1);
lean_inc_ref(v_consumers_3779_);
v_capacity_3780_ = lean_ctor_get(v_a_3774_, 2);
lean_inc(v_capacity_3780_);
v_buf_3781_ = lean_ctor_get(v_a_3774_, 3);
lean_inc_ref(v_buf_3781_);
v_bufCount_3782_ = lean_ctor_get(v_a_3774_, 4);
lean_inc(v_bufCount_3782_);
v_sendIdx_3783_ = lean_ctor_get(v_a_3774_, 5);
lean_inc(v_sendIdx_3783_);
v_recvIdx_3784_ = lean_ctor_get(v_a_3774_, 6);
lean_inc(v_recvIdx_3784_);
v_closed_3785_ = lean_ctor_get_uint8(v_a_3774_, sizeof(void*)*7);
lean_dec(v_a_3774_);
v___x_3786_ = lean_unsigned_to_nat(0u);
v___x_3787_ = lean_nat_dec_eq(v_bufCount_3782_, v___x_3786_);
if (v___x_3787_ == 0)
{
uint8_t v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___f_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3797_; 
v___x_3788_ = 1;
v___x_3789_ = lean_box(v___x_3787_);
v___x_3790_ = lean_box(v_closed_3785_);
v___x_3791_ = lean_box(v___x_3788_);
lean_inc(v_recvIdx_3784_);
lean_inc(v_a_3762_);
lean_inc_ref(v_buf_3781_);
v___f_3792_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3___boxed), 14, 12);
lean_closure_set(v___f_3792_, 0, v___x_3786_);
lean_closure_set(v___f_3792_, 1, v___x_3789_);
lean_closure_set(v___f_3792_, 2, v_bufCount_3782_);
lean_closure_set(v___f_3792_, 3, v_producers_3778_);
lean_closure_set(v___f_3792_, 4, v_consumers_3779_);
lean_closure_set(v___f_3792_, 5, v_capacity_3780_);
lean_closure_set(v___f_3792_, 6, v_buf_3781_);
lean_closure_set(v___f_3792_, 7, v_sendIdx_3783_);
lean_closure_set(v___f_3792_, 8, v___x_3790_);
lean_closure_set(v___f_3792_, 9, v_a_3762_);
lean_closure_set(v___f_3792_, 10, v___x_3791_);
lean_closure_set(v___f_3792_, 11, v_recvIdx_3784_);
v___x_3793_ = lean_array_fget(v_buf_3781_, v_recvIdx_3784_);
lean_dec(v_recvIdx_3784_);
lean_dec_ref(v_buf_3781_);
v___x_3794_ = lean_box(0);
v___x_3795_ = lean_st_ref_swap(v___x_3793_, v___x_3794_);
lean_dec(v___x_3793_);
if (v_isShared_3777_ == 0)
{
lean_ctor_set(v___x_3776_, 0, v___x_3795_);
v___x_3797_ = v___x_3776_;
goto v_reusejp_3796_;
}
else
{
lean_object* v_reuseFailAlloc_3800_; 
v_reuseFailAlloc_3800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3800_, 0, v___x_3795_);
v___x_3797_ = v_reuseFailAlloc_3800_;
goto v_reusejp_3796_;
}
v_reusejp_3796_:
{
lean_object* v___x_3798_; lean_object* v___x_3799_; 
v___x_3798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3798_, 0, v___x_3797_);
v___x_3799_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3786_, v___x_3787_, v___x_3798_, v___f_3792_);
return v___x_3799_;
}
}
else
{
lean_object* v___x_3801_; 
lean_dec(v_recvIdx_3784_);
lean_dec(v_sendIdx_3783_);
lean_dec(v_bufCount_3782_);
lean_dec_ref(v_buf_3781_);
lean_dec(v_capacity_3780_);
lean_dec_ref(v_consumers_3779_);
lean_dec_ref(v_producers_3778_);
lean_del_object(v___x_3776_);
v___x_3801_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__1));
return v___x_3801_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4___boxed(lean_object* v_a_3803_, lean_object* v_x_3804_, lean_object* v___y_3805_){
_start:
{
lean_object* v_res_3806_; 
v_res_3806_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4(v_a_3803_, v_x_3804_);
lean_dec(v_a_3803_);
return v_res_3806_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg(lean_object* v_a_3807_){
_start:
{
lean_object* v___f_3809_; lean_object* v___x_3810_; uint8_t v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; 
lean_inc(v_a_3807_);
v___f_3809_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_3809_, 0, v_a_3807_);
v___x_3810_ = lean_unsigned_to_nat(0u);
v___x_3811_ = 0;
v___x_3812_ = lean_st_ref_get(v_a_3807_);
v___x_3813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3812_);
v___x_3814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3814_, 0, v___x_3813_);
v___x_3815_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3810_, v___x_3811_, v___x_3814_, v___f_3809_);
return v___x_3815_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___boxed(lean_object* v_a_3816_, lean_object* v___y_3817_){
_start:
{
lean_object* v_res_3818_; 
v_res_3818_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg(v_a_3816_);
lean_dec(v_a_3816_);
return v_res_3818_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0(lean_object* v_00_u03b1_3819_, lean_object* v_a_3820_){
_start:
{
lean_object* v___x_3822_; 
v___x_3822_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg(v_a_3820_);
return v___x_3822_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_3823_, lean_object* v_a_3824_, lean_object* v___y_3825_){
_start:
{
lean_object* v_res_3826_; 
v_res_3826_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0(v_00_u03b1_3823_, v_a_3824_);
lean_dec(v_a_3824_);
return v_res_3826_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1(lean_object* v_ch_3827_, lean_object* v_x_3828_){
_start:
{
lean_object* v_val_3831_; lean_object* v___y_3833_; uint8_t v___y_3834_; 
{
struct lean_results_1 _res = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(v_ch_3827_, v_x_3828_);
v___y_3833_ = _res.v0;
v___y_3834_ = _res.v1;
}
if (v___y_3834_ == 0)
{
lean_object* v___x_3835_; 
v___x_3835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3835_, 0, v___y_3833_);
v_val_3831_ = v___x_3835_;
goto v___jp_3830_;
}
else
{
lean_object* v___x_3836_; 
v___x_3836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3836_, 0, v___y_3833_);
v_val_3831_ = v___x_3836_;
goto v___jp_3830_;
}
v___jp_3830_:
{
lean_object* v___x_3832_; 
v___x_3832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3832_, 0, v_val_3831_);
return v___x_3832_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1___boxed(lean_object* v_ch_3837_, lean_object* v_x_3838_, lean_object* v___y_3839_){
_start:
{
lean_object* v_res_3840_; 
v_res_3840_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1(v_ch_3837_, v_x_3838_);
return v_res_3840_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0(lean_object* v___y_3841_, lean_object* v___f_3842_, lean_object* v_x_3843_){
_start:
{
if (lean_ptr_tag(v_x_3843_) == 0)
{
lean_object* v_a_3845_; lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3853_; 
lean_dec_ref(v___f_3842_);
v_a_3845_ = lean_ctor_get(v_x_3843_, 0);
v_isSharedCheck_3853_ = !lean_is_exclusive(v_x_3843_);
if (v_isSharedCheck_3853_ == 0)
{
v___x_3847_ = v_x_3843_;
v_isShared_3848_ = v_isSharedCheck_3853_;
goto v_resetjp_3846_;
}
else
{
lean_inc(v_a_3845_);
lean_dec(v_x_3843_);
v___x_3847_ = lean_box(0);
v_isShared_3848_ = v_isSharedCheck_3853_;
goto v_resetjp_3846_;
}
v_resetjp_3846_:
{
lean_object* v___x_3850_; 
if (v_isShared_3848_ == 0)
{
v___x_3850_ = v___x_3847_;
goto v_reusejp_3849_;
}
else
{
lean_object* v_reuseFailAlloc_3852_; 
v_reuseFailAlloc_3852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3852_, 0, v_a_3845_);
v___x_3850_ = v_reuseFailAlloc_3852_;
goto v_reusejp_3849_;
}
v_reusejp_3849_:
{
lean_object* v___x_3851_; 
v___x_3851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3851_, 0, v___x_3850_);
return v___x_3851_;
}
}
}
else
{
lean_object* v_a_3854_; uint8_t v___x_3855_; 
v_a_3854_ = lean_ctor_get(v_x_3843_, 0);
lean_inc(v_a_3854_);
lean_dec_ref_known(v_x_3843_, 1);
v___x_3855_ = lean_unbox(v_a_3854_);
lean_dec(v_a_3854_);
if (v___x_3855_ == 0)
{
lean_object* v___x_3856_; 
lean_dec_ref(v___f_3842_);
v___x_3856_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__1));
return v___x_3856_;
}
else
{
lean_object* v___x_3857_; uint8_t v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; 
v___x_3857_ = lean_unsigned_to_nat(0u);
v___x_3858_ = 0;
v___x_3859_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg(v___y_3841_);
v___x_3860_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3857_, v___x_3858_, v___x_3859_, v___f_3842_);
return v___x_3860_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0___boxed(lean_object* v___y_3861_, lean_object* v___f_3862_, lean_object* v_x_3863_, lean_object* v___y_3864_){
_start:
{
lean_object* v_res_3865_; 
v_res_3865_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0(v___y_3861_, v___f_3862_, v_x_3863_);
lean_dec(v___y_3861_);
return v_res_3865_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__2(lean_object* v___x_3866_, lean_object* v_x_3867_){
_start:
{
uint8_t v___y_3870_; 
if (lean_ptr_tag(v_x_3867_) == 0)
{
lean_object* v_a_3874_; lean_object* v___x_3876_; uint8_t v_isShared_3877_; uint8_t v_isSharedCheck_3882_; 
v_a_3874_ = lean_ctor_get(v_x_3867_, 0);
v_isSharedCheck_3882_ = !lean_is_exclusive(v_x_3867_);
if (v_isSharedCheck_3882_ == 0)
{
v___x_3876_ = v_x_3867_;
v_isShared_3877_ = v_isSharedCheck_3882_;
goto v_resetjp_3875_;
}
else
{
lean_inc(v_a_3874_);
lean_dec(v_x_3867_);
v___x_3876_ = lean_box(0);
v_isShared_3877_ = v_isSharedCheck_3882_;
goto v_resetjp_3875_;
}
v_resetjp_3875_:
{
lean_object* v___x_3879_; 
if (v_isShared_3877_ == 0)
{
v___x_3879_ = v___x_3876_;
goto v_reusejp_3878_;
}
else
{
lean_object* v_reuseFailAlloc_3881_; 
v_reuseFailAlloc_3881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3881_, 0, v_a_3874_);
v___x_3879_ = v_reuseFailAlloc_3881_;
goto v_reusejp_3878_;
}
v_reusejp_3878_:
{
lean_object* v___x_3880_; 
v___x_3880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3880_, 0, v___x_3879_);
return v___x_3880_;
}
}
}
else
{
lean_object* v_a_3883_; lean_object* v_bufCount_3884_; uint8_t v_closed_3885_; uint8_t v___x_3886_; 
v_a_3883_ = lean_ctor_get(v_x_3867_, 0);
lean_inc(v_a_3883_);
lean_dec_ref_known(v_x_3867_, 1);
v_bufCount_3884_ = lean_ctor_get(v_a_3883_, 4);
lean_inc(v_bufCount_3884_);
v_closed_3885_ = lean_ctor_get_uint8(v_a_3883_, sizeof(void*)*7);
lean_dec(v_a_3883_);
v___x_3886_ = lean_nat_dec_eq(v_bufCount_3884_, v___x_3866_);
lean_dec(v_bufCount_3884_);
if (v___x_3886_ == 0)
{
uint8_t v___x_3887_; 
v___x_3887_ = 1;
v___y_3870_ = v___x_3887_;
goto v___jp_3869_;
}
else
{
v___y_3870_ = v_closed_3885_;
goto v___jp_3869_;
}
}
v___jp_3869_:
{
lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; 
v___x_3871_ = lean_box(v___y_3870_);
v___x_3872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3872_, 0, v___x_3871_);
v___x_3873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3873_, 0, v___x_3872_);
return v___x_3873_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__2___boxed(lean_object* v___x_3888_, lean_object* v_x_3889_, lean_object* v___y_3890_){
_start:
{
lean_object* v_res_3891_; 
v_res_3891_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__2(v___x_3888_, v_x_3889_);
lean_dec(v___x_3888_);
return v_res_3891_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3(lean_object* v___f_3894_, lean_object* v___y_3895_){
_start:
{
lean_object* v___f_3897_; lean_object* v___x_3898_; lean_object* v___f_3899_; uint8_t v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; 
lean_inc(v___y_3895_);
v___f_3897_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3897_, 0, v___y_3895_);
lean_closure_set(v___f_3897_, 1, v___f_3894_);
v___x_3898_ = lean_unsigned_to_nat(0u);
v___f_3899_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3___closed__0));
v___x_3900_ = 0;
v___x_3901_ = lean_st_ref_get(v___y_3895_);
v___x_3902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3902_, 0, v___x_3901_);
v___x_3903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3903_, 0, v___x_3902_);
v___x_3904_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3898_, v___x_3900_, v___x_3903_, v___f_3899_);
v___x_3905_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3898_, v___x_3900_, v___x_3904_, v___f_3897_);
return v___x_3905_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3___boxed(lean_object* v___f_3906_, lean_object* v___y_3907_, lean_object* v___y_3908_){
_start:
{
lean_object* v_res_3909_; 
v_res_3909_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3(v___f_3906_, v___y_3907_);
lean_dec(v___y_3907_);
return v_res_3909_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4(lean_object* v_producers_3910_, lean_object* v_capacity_3911_, lean_object* v_buf_3912_, lean_object* v_bufCount_3913_, lean_object* v_sendIdx_3914_, lean_object* v_recvIdx_3915_, uint8_t v_closed_3916_, lean_object* v___y_3917_, lean_object* v_x_3918_){
_start:
{
if (lean_ptr_tag(v_x_3918_) == 0)
{
lean_object* v_a_3920_; lean_object* v___x_3922_; uint8_t v_isShared_3923_; uint8_t v_isSharedCheck_3928_; 
lean_dec(v_recvIdx_3915_);
lean_dec(v_sendIdx_3914_);
lean_dec(v_bufCount_3913_);
lean_dec_ref(v_buf_3912_);
lean_dec(v_capacity_3911_);
lean_dec_ref(v_producers_3910_);
v_a_3920_ = lean_ctor_get(v_x_3918_, 0);
v_isSharedCheck_3928_ = !lean_is_exclusive(v_x_3918_);
if (v_isSharedCheck_3928_ == 0)
{
v___x_3922_ = v_x_3918_;
v_isShared_3923_ = v_isSharedCheck_3928_;
goto v_resetjp_3921_;
}
else
{
lean_inc(v_a_3920_);
lean_dec(v_x_3918_);
v___x_3922_ = lean_box(0);
v_isShared_3923_ = v_isSharedCheck_3928_;
goto v_resetjp_3921_;
}
v_resetjp_3921_:
{
lean_object* v___x_3925_; 
if (v_isShared_3923_ == 0)
{
v___x_3925_ = v___x_3922_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3927_; 
v_reuseFailAlloc_3927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3927_, 0, v_a_3920_);
v___x_3925_ = v_reuseFailAlloc_3927_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
lean_object* v___x_3926_; 
v___x_3926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3926_, 0, v___x_3925_);
return v___x_3926_;
}
}
}
else
{
lean_object* v_a_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; 
v_a_3929_ = lean_ctor_get(v_x_3918_, 0);
lean_inc(v_a_3929_);
lean_dec_ref_known(v_x_3918_, 1);
v___x_3930_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3930_, 0, v_producers_3910_);
lean_ctor_set(v___x_3930_, 1, v_a_3929_);
lean_ctor_set(v___x_3930_, 2, v_capacity_3911_);
lean_ctor_set(v___x_3930_, 3, v_buf_3912_);
lean_ctor_set(v___x_3930_, 4, v_bufCount_3913_);
lean_ctor_set(v___x_3930_, 5, v_sendIdx_3914_);
lean_ctor_set(v___x_3930_, 6, v_recvIdx_3915_);
lean_ctor_set_uint8(v___x_3930_, sizeof(void*)*7, v_closed_3916_);
v___x_3931_ = lean_st_ref_swap(v___y_3917_, v___x_3930_);
lean_dec(v___x_3931_);
v___x_3932_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_3932_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4___boxed(lean_object* v_producers_3933_, lean_object* v_capacity_3934_, lean_object* v_buf_3935_, lean_object* v_bufCount_3936_, lean_object* v_sendIdx_3937_, lean_object* v_recvIdx_3938_, lean_object* v_closed_3939_, lean_object* v___y_3940_, lean_object* v_x_3941_, lean_object* v___y_3942_){
_start:
{
uint8_t v_closed_boxed_3943_; lean_object* v_res_3944_; 
v_closed_boxed_3943_ = lean_unbox(v_closed_3939_);
v_res_3944_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4(v_producers_3933_, v_capacity_3934_, v_buf_3935_, v_bufCount_3936_, v_sendIdx_3937_, v_recvIdx_3938_, v_closed_boxed_3943_, v___y_3940_, v_x_3941_);
lean_dec(v___y_3940_);
return v_res_3944_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v_tail_3945_, lean_object* v_x_3946_, lean_object* v_head_3947_, lean_object* v_x_3948_, lean_object* v___y_3949_){
_start:
{
lean_object* v_res_3950_; 
v_res_3950_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0(v_tail_3945_, v_x_3946_, v_head_3947_, v_x_3948_);
return v_res_3950_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(lean_object* v_x_3951_, lean_object* v_x_3952_){
_start:
{
if (!lean_is_scalar(v_x_3951_))
{
lean_object* v_head_3956_; lean_object* v_tail_3957_; lean_object* v_waiter_3958_; lean_object* v___f_3959_; lean_object* v___x_3960_; uint8_t v___x_3961_; 
v_head_3956_ = lean_ctor_get(v_x_3951_, 0);
lean_inc(v_head_3956_);
v_tail_3957_ = lean_ctor_get(v_x_3951_, 1);
lean_inc(v_tail_3957_);
lean_dec_ref_known(v_x_3951_, 2);
v_waiter_3958_ = lean_ctor_get(v_head_3956_, 1);
lean_inc(v_waiter_3958_);
v___f_3959_ = lean_alloc_closure((void*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3959_, 0, v_tail_3957_);
lean_closure_set(v___f_3959_, 1, v_x_3952_);
lean_closure_set(v___f_3959_, 2, v_head_3956_);
v___x_3960_ = lean_unsigned_to_nat(0u);
v___x_3961_ = 0;
if (!lean_is_scalar(v_waiter_3958_))
{
lean_object* v_val_3964_; lean_object* v___x_3966_; uint8_t v_isShared_3967_; uint8_t v_isSharedCheck_3977_; 
v_val_3964_ = lean_ctor_get(v_waiter_3958_, 0);
v_isSharedCheck_3977_ = !lean_is_exclusive(v_waiter_3958_);
if (v_isSharedCheck_3977_ == 0)
{
v___x_3966_ = v_waiter_3958_;
v_isShared_3967_ = v_isSharedCheck_3977_;
goto v_resetjp_3965_;
}
else
{
lean_inc(v_val_3964_);
lean_dec(v_waiter_3958_);
v___x_3966_ = lean_box(0);
v_isShared_3967_ = v_isSharedCheck_3977_;
goto v_resetjp_3965_;
}
v_resetjp_3965_:
{
lean_object* v_finished_3968_; lean_object* v___f_3969_; lean_object* v___x_3970_; lean_object* v___x_3972_; 
v_finished_3968_ = lean_ctor_get(v_val_3964_, 0);
lean_inc(v_finished_3968_);
lean_dec(v_val_3964_);
v___f_3969_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__2));
v___x_3970_ = lean_st_ref_get(v_finished_3968_);
lean_dec(v_finished_3968_);
if (v_isShared_3967_ == 0)
{
lean_ctor_set(v___x_3966_, 0, v___x_3970_);
v___x_3972_ = v___x_3966_;
goto v_reusejp_3971_;
}
else
{
lean_object* v_reuseFailAlloc_3976_; 
v_reuseFailAlloc_3976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3976_, 0, v___x_3970_);
v___x_3972_ = v_reuseFailAlloc_3976_;
goto v_reusejp_3971_;
}
v_reusejp_3971_:
{
lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; 
v___x_3973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3973_, 0, v___x_3972_);
v___x_3974_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3960_, v___x_3961_, v___x_3973_, v___f_3969_);
v___x_3975_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3960_, v___x_3961_, v___x_3974_, v___f_3959_);
return v___x_3975_;
}
}
}
else
{
lean_object* v___x_3962_; lean_object* v___x_3963_; 
v___x_3962_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__1));
v___x_3963_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3960_, v___x_3961_, v___x_3962_, v___f_3959_);
return v___x_3963_;
}
}
else
{
lean_object* v___x_3954_; lean_object* v___x_3955_; 
v___x_3954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3954_, 0, v_x_3952_);
v___x_3955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3955_, 0, v___x_3954_);
return v___x_3955_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0(lean_object* v_tail_3978_, lean_object* v_x_3979_, lean_object* v_head_3980_, lean_object* v_x_3981_){
_start:
{
if (lean_ptr_tag(v_x_3981_) == 0)
{
lean_object* v_a_3983_; lean_object* v___x_3985_; uint8_t v_isShared_3986_; uint8_t v_isSharedCheck_3991_; 
lean_dec_ref(v_head_3980_);
lean_dec(v_x_3979_);
lean_dec(v_tail_3978_);
v_a_3983_ = lean_ctor_get(v_x_3981_, 0);
v_isSharedCheck_3991_ = !lean_is_exclusive(v_x_3981_);
if (v_isSharedCheck_3991_ == 0)
{
v___x_3985_ = v_x_3981_;
v_isShared_3986_ = v_isSharedCheck_3991_;
goto v_resetjp_3984_;
}
else
{
lean_inc(v_a_3983_);
lean_dec(v_x_3981_);
v___x_3985_ = lean_box(0);
v_isShared_3986_ = v_isSharedCheck_3991_;
goto v_resetjp_3984_;
}
v_resetjp_3984_:
{
lean_object* v___x_3988_; 
if (v_isShared_3986_ == 0)
{
v___x_3988_ = v___x_3985_;
goto v_reusejp_3987_;
}
else
{
lean_object* v_reuseFailAlloc_3990_; 
v_reuseFailAlloc_3990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3990_, 0, v_a_3983_);
v___x_3988_ = v_reuseFailAlloc_3990_;
goto v_reusejp_3987_;
}
v_reusejp_3987_:
{
lean_object* v___x_3989_; 
v___x_3989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3989_, 0, v___x_3988_);
return v___x_3989_;
}
}
}
else
{
lean_object* v_a_3992_; uint8_t v___x_3993_; 
v_a_3992_ = lean_ctor_get(v_x_3981_, 0);
lean_inc(v_a_3992_);
lean_dec_ref_known(v_x_3981_, 1);
v___x_3993_ = lean_unbox(v_a_3992_);
lean_dec(v_a_3992_);
if (v___x_3993_ == 0)
{
lean_object* v___x_3994_; 
lean_dec_ref(v_head_3980_);
v___x_3994_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_tail_3978_, v_x_3979_);
return v___x_3994_;
}
else
{
lean_object* v___x_3995_; lean_object* v___x_3996_; 
v___x_3995_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3995_, 0, v_head_3980_);
lean_ctor_set(v___x_3995_, 1, v_x_3979_);
v___x_3996_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_tail_3978_, v___x_3995_);
return v___x_3996_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___boxed(lean_object* v_x_3997_, lean_object* v_x_3998_, lean_object* v___y_3999_){
_start:
{
lean_object* v_res_4000_; 
v_res_4000_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_x_3997_, v_x_3998_);
return v_res_4000_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__0(lean_object* v_x_4001_){
_start:
{
if (lean_ptr_tag(v_x_4001_) == 0)
{
lean_object* v___x_4003_; 
v___x_4003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4003_, 0, v_x_4001_);
return v___x_4003_;
}
else
{
lean_object* v_a_4004_; lean_object* v___x_4006_; uint8_t v_isShared_4007_; uint8_t v_isSharedCheck_4013_; 
v_a_4004_ = lean_ctor_get(v_x_4001_, 0);
v_isSharedCheck_4013_ = !lean_is_exclusive(v_x_4001_);
if (v_isSharedCheck_4013_ == 0)
{
v___x_4006_ = v_x_4001_;
v_isShared_4007_ = v_isSharedCheck_4013_;
goto v_resetjp_4005_;
}
else
{
lean_inc(v_a_4004_);
lean_dec(v_x_4001_);
v___x_4006_ = lean_box(0);
v_isShared_4007_ = v_isSharedCheck_4013_;
goto v_resetjp_4005_;
}
v_resetjp_4005_:
{
lean_object* v___x_4008_; lean_object* v___x_4010_; 
v___x_4008_ = l_List_reverse___redArg(v_a_4004_);
if (v_isShared_4007_ == 0)
{
lean_ctor_set(v___x_4006_, 0, v___x_4008_);
v___x_4010_ = v___x_4006_;
goto v_reusejp_4009_;
}
else
{
lean_object* v_reuseFailAlloc_4012_; 
v_reuseFailAlloc_4012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4012_, 0, v___x_4008_);
v___x_4010_ = v_reuseFailAlloc_4012_;
goto v_reusejp_4009_;
}
v_reusejp_4009_:
{
lean_object* v___x_4011_; 
v___x_4011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4011_, 0, v___x_4010_);
return v___x_4011_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__0___boxed(lean_object* v_x_4014_, lean_object* v___y_4015_){
_start:
{
lean_object* v_res_4016_; 
v_res_4016_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__0(v_x_4014_);
return v_res_4016_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2(lean_object* v_a_4017_, lean_object* v___x_4018_, lean_object* v_x_4019_){
_start:
{
if (lean_ptr_tag(v_x_4019_) == 0)
{
lean_object* v_a_4021_; lean_object* v___x_4023_; uint8_t v_isShared_4024_; uint8_t v_isSharedCheck_4029_; 
lean_dec(v___x_4018_);
lean_dec(v_a_4017_);
v_a_4021_ = lean_ctor_get(v_x_4019_, 0);
v_isSharedCheck_4029_ = !lean_is_exclusive(v_x_4019_);
if (v_isSharedCheck_4029_ == 0)
{
v___x_4023_ = v_x_4019_;
v_isShared_4024_ = v_isSharedCheck_4029_;
goto v_resetjp_4022_;
}
else
{
lean_inc(v_a_4021_);
lean_dec(v_x_4019_);
v___x_4023_ = lean_box(0);
v_isShared_4024_ = v_isSharedCheck_4029_;
goto v_resetjp_4022_;
}
v_resetjp_4022_:
{
lean_object* v___x_4026_; 
if (v_isShared_4024_ == 0)
{
v___x_4026_ = v___x_4023_;
goto v_reusejp_4025_;
}
else
{
lean_object* v_reuseFailAlloc_4028_; 
v_reuseFailAlloc_4028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4028_, 0, v_a_4021_);
v___x_4026_ = v_reuseFailAlloc_4028_;
goto v_reusejp_4025_;
}
v_reusejp_4025_:
{
lean_object* v___x_4027_; 
v___x_4027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4027_, 0, v___x_4026_);
return v___x_4027_;
}
}
}
else
{
lean_object* v_a_4030_; lean_object* v___x_4032_; uint8_t v_isShared_4033_; uint8_t v_isSharedCheck_4046_; 
v_a_4030_ = lean_ctor_get(v_x_4019_, 0);
v_isSharedCheck_4046_ = !lean_is_exclusive(v_x_4019_);
if (v_isSharedCheck_4046_ == 0)
{
v___x_4032_ = v_x_4019_;
v_isShared_4033_ = v_isSharedCheck_4046_;
goto v_resetjp_4031_;
}
else
{
lean_inc(v_a_4030_);
lean_dec(v_x_4019_);
v___x_4032_ = lean_box(0);
v_isShared_4033_ = v_isSharedCheck_4046_;
goto v_resetjp_4031_;
}
v_resetjp_4031_:
{
uint8_t v___x_4034_; 
v___x_4034_ = l_List_isEmpty___redArg(v_a_4017_);
if (v___x_4034_ == 0)
{
lean_object* v___x_4035_; lean_object* v___x_4037_; 
lean_dec(v___x_4018_);
v___x_4035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4035_, 0, v_a_4030_);
lean_ctor_set(v___x_4035_, 1, v_a_4017_);
if (v_isShared_4033_ == 0)
{
lean_ctor_set(v___x_4032_, 0, v___x_4035_);
v___x_4037_ = v___x_4032_;
goto v_reusejp_4036_;
}
else
{
lean_object* v_reuseFailAlloc_4039_; 
v_reuseFailAlloc_4039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4039_, 0, v___x_4035_);
v___x_4037_ = v_reuseFailAlloc_4039_;
goto v_reusejp_4036_;
}
v_reusejp_4036_:
{
lean_object* v___x_4038_; 
v___x_4038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4038_, 0, v___x_4037_);
return v___x_4038_;
}
}
else
{
lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4043_; 
lean_dec(v_a_4017_);
v___x_4040_ = l_List_reverse___redArg(v_a_4030_);
v___x_4041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4041_, 0, v___x_4018_);
lean_ctor_set(v___x_4041_, 1, v___x_4040_);
if (v_isShared_4033_ == 0)
{
lean_ctor_set(v___x_4032_, 0, v___x_4041_);
v___x_4043_ = v___x_4032_;
goto v_reusejp_4042_;
}
else
{
lean_object* v_reuseFailAlloc_4045_; 
v_reuseFailAlloc_4045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4045_, 0, v___x_4041_);
v___x_4043_ = v_reuseFailAlloc_4045_;
goto v_reusejp_4042_;
}
v_reusejp_4042_:
{
lean_object* v___x_4044_; 
v___x_4044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4044_, 0, v___x_4043_);
return v___x_4044_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2___boxed(lean_object* v_a_4047_, lean_object* v___x_4048_, lean_object* v_x_4049_, lean_object* v___y_4050_){
_start:
{
lean_object* v_res_4051_; 
v_res_4051_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2(v_a_4047_, v___x_4048_, v_x_4049_);
return v_res_4051_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1(lean_object* v___x_4052_, lean_object* v_eList_4053_, lean_object* v___f_4054_, lean_object* v_x_4055_){
_start:
{
if (lean_ptr_tag(v_x_4055_) == 0)
{
lean_object* v_a_4057_; lean_object* v___x_4059_; uint8_t v_isShared_4060_; uint8_t v_isSharedCheck_4065_; 
lean_dec_ref(v___f_4054_);
lean_dec(v_eList_4053_);
lean_dec(v___x_4052_);
v_a_4057_ = lean_ctor_get(v_x_4055_, 0);
v_isSharedCheck_4065_ = !lean_is_exclusive(v_x_4055_);
if (v_isSharedCheck_4065_ == 0)
{
v___x_4059_ = v_x_4055_;
v_isShared_4060_ = v_isSharedCheck_4065_;
goto v_resetjp_4058_;
}
else
{
lean_inc(v_a_4057_);
lean_dec(v_x_4055_);
v___x_4059_ = lean_box(0);
v_isShared_4060_ = v_isSharedCheck_4065_;
goto v_resetjp_4058_;
}
v_resetjp_4058_:
{
lean_object* v___x_4062_; 
if (v_isShared_4060_ == 0)
{
v___x_4062_ = v___x_4059_;
goto v_reusejp_4061_;
}
else
{
lean_object* v_reuseFailAlloc_4064_; 
v_reuseFailAlloc_4064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4064_, 0, v_a_4057_);
v___x_4062_ = v_reuseFailAlloc_4064_;
goto v_reusejp_4061_;
}
v_reusejp_4061_:
{
lean_object* v___x_4063_; 
v___x_4063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4063_, 0, v___x_4062_);
return v___x_4063_;
}
}
}
else
{
lean_object* v_a_4066_; lean_object* v___f_4067_; lean_object* v___x_4068_; uint8_t v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; 
v_a_4066_ = lean_ctor_get(v_x_4055_, 0);
lean_inc(v_a_4066_);
lean_dec_ref_known(v_x_4055_, 1);
lean_inc(v___x_4052_);
v___f_4067_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4067_, 0, v_a_4066_);
lean_closure_set(v___f_4067_, 1, v___x_4052_);
v___x_4068_ = lean_unsigned_to_nat(0u);
v___x_4069_ = 0;
v___x_4070_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_eList_4053_, v___x_4052_);
v___x_4071_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4068_, v___x_4069_, v___x_4070_, v___f_4054_);
v___x_4072_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4068_, v___x_4069_, v___x_4071_, v___f_4067_);
return v___x_4072_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1___boxed(lean_object* v___x_4073_, lean_object* v_eList_4074_, lean_object* v___f_4075_, lean_object* v_x_4076_, lean_object* v___y_4077_){
_start:
{
lean_object* v_res_4078_; 
v_res_4078_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1(v___x_4073_, v_eList_4074_, v___f_4075_, v_x_4076_);
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg(lean_object* v_q_4080_, lean_object* v___y_4081_){
_start:
{
lean_object* v_eList_4083_; lean_object* v_dList_4084_; lean_object* v___f_4085_; lean_object* v___x_4086_; lean_object* v___f_4087_; lean_object* v___x_4088_; uint8_t v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; lean_object* v___x_4092_; 
v_eList_4083_ = lean_ctor_get(v_q_4080_, 0);
lean_inc(v_eList_4083_);
v_dList_4084_ = lean_ctor_get(v_q_4080_, 1);
lean_inc(v_dList_4084_);
lean_dec_ref(v_q_4080_);
v___f_4085_ = ((lean_object*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___closed__0));
v___x_4086_ = lean_box(0);
v___f_4087_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4087_, 0, v___x_4086_);
lean_closure_set(v___f_4087_, 1, v_eList_4083_);
lean_closure_set(v___f_4087_, 2, v___f_4085_);
v___x_4088_ = lean_unsigned_to_nat(0u);
v___x_4089_ = 0;
v___x_4090_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_dList_4084_, v___x_4086_);
v___x_4091_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4088_, v___x_4089_, v___x_4090_, v___f_4085_);
v___x_4092_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4088_, v___x_4089_, v___x_4091_, v___f_4087_);
return v___x_4092_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___boxed(lean_object* v_q_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_){
_start:
{
lean_object* v_res_4096_; 
v_res_4096_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg(v_q_4093_, v___y_4094_);
lean_dec(v___y_4094_);
return v_res_4096_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5(lean_object* v___y_4097_, lean_object* v_x_4098_){
_start:
{
if (lean_ptr_tag(v_x_4098_) == 0)
{
lean_object* v_a_4100_; lean_object* v___x_4102_; uint8_t v_isShared_4103_; uint8_t v_isSharedCheck_4108_; 
v_a_4100_ = lean_ctor_get(v_x_4098_, 0);
v_isSharedCheck_4108_ = !lean_is_exclusive(v_x_4098_);
if (v_isSharedCheck_4108_ == 0)
{
v___x_4102_ = v_x_4098_;
v_isShared_4103_ = v_isSharedCheck_4108_;
goto v_resetjp_4101_;
}
else
{
lean_inc(v_a_4100_);
lean_dec(v_x_4098_);
v___x_4102_ = lean_box(0);
v_isShared_4103_ = v_isSharedCheck_4108_;
goto v_resetjp_4101_;
}
v_resetjp_4101_:
{
lean_object* v___x_4105_; 
if (v_isShared_4103_ == 0)
{
v___x_4105_ = v___x_4102_;
goto v_reusejp_4104_;
}
else
{
lean_object* v_reuseFailAlloc_4107_; 
v_reuseFailAlloc_4107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4107_, 0, v_a_4100_);
v___x_4105_ = v_reuseFailAlloc_4107_;
goto v_reusejp_4104_;
}
v_reusejp_4104_:
{
lean_object* v___x_4106_; 
v___x_4106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4106_, 0, v___x_4105_);
return v___x_4106_;
}
}
}
else
{
lean_object* v_a_4109_; lean_object* v_producers_4110_; lean_object* v_consumers_4111_; lean_object* v_capacity_4112_; lean_object* v_buf_4113_; lean_object* v_bufCount_4114_; lean_object* v_sendIdx_4115_; lean_object* v_recvIdx_4116_; uint8_t v_closed_4117_; lean_object* v___x_4118_; lean_object* v___f_4119_; lean_object* v___x_4120_; uint8_t v___x_4121_; lean_object* v___x_4122_; lean_object* v___x_4123_; 
v_a_4109_ = lean_ctor_get(v_x_4098_, 0);
lean_inc(v_a_4109_);
lean_dec_ref_known(v_x_4098_, 1);
v_producers_4110_ = lean_ctor_get(v_a_4109_, 0);
lean_inc_ref(v_producers_4110_);
v_consumers_4111_ = lean_ctor_get(v_a_4109_, 1);
lean_inc_ref(v_consumers_4111_);
v_capacity_4112_ = lean_ctor_get(v_a_4109_, 2);
lean_inc(v_capacity_4112_);
v_buf_4113_ = lean_ctor_get(v_a_4109_, 3);
lean_inc_ref(v_buf_4113_);
v_bufCount_4114_ = lean_ctor_get(v_a_4109_, 4);
lean_inc(v_bufCount_4114_);
v_sendIdx_4115_ = lean_ctor_get(v_a_4109_, 5);
lean_inc(v_sendIdx_4115_);
v_recvIdx_4116_ = lean_ctor_get(v_a_4109_, 6);
lean_inc(v_recvIdx_4116_);
v_closed_4117_ = lean_ctor_get_uint8(v_a_4109_, sizeof(void*)*7);
lean_dec(v_a_4109_);
v___x_4118_ = lean_box(v_closed_4117_);
lean_inc(v___y_4097_);
v___f_4119_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4___boxed), 10, 8);
lean_closure_set(v___f_4119_, 0, v_producers_4110_);
lean_closure_set(v___f_4119_, 1, v_capacity_4112_);
lean_closure_set(v___f_4119_, 2, v_buf_4113_);
lean_closure_set(v___f_4119_, 3, v_bufCount_4114_);
lean_closure_set(v___f_4119_, 4, v_sendIdx_4115_);
lean_closure_set(v___f_4119_, 5, v_recvIdx_4116_);
lean_closure_set(v___f_4119_, 6, v___x_4118_);
lean_closure_set(v___f_4119_, 7, v___y_4097_);
v___x_4120_ = lean_unsigned_to_nat(0u);
v___x_4121_ = 0;
v___x_4122_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg(v_consumers_4111_, v___y_4097_);
v___x_4123_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4120_, v___x_4121_, v___x_4122_, v___f_4119_);
return v___x_4123_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5___boxed(lean_object* v___y_4124_, lean_object* v_x_4125_, lean_object* v___y_4126_){
_start:
{
lean_object* v_res_4127_; 
v_res_4127_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5(v___y_4124_, v_x_4125_);
lean_dec(v___y_4124_);
return v_res_4127_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__6(lean_object* v___y_4128_){
_start:
{
lean_object* v___f_4130_; lean_object* v___x_4131_; uint8_t v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; 
lean_inc(v___y_4128_);
v___f_4130_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_4130_, 0, v___y_4128_);
v___x_4131_ = lean_unsigned_to_nat(0u);
v___x_4132_ = 0;
v___x_4133_ = lean_st_ref_get(v___y_4128_);
v___x_4134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4134_, 0, v___x_4133_);
v___x_4135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4135_, 0, v___x_4134_);
v___x_4136_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4131_, v___x_4132_, v___x_4135_, v___f_4130_);
return v___x_4136_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__6___boxed(lean_object* v___y_4137_, lean_object* v___y_4138_){
_start:
{
lean_object* v_res_4139_; 
v_res_4139_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__6(v___y_4137_);
lean_dec(v___y_4137_);
return v_res_4139_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg(lean_object* v_ch_4143_){
_start:
{
lean_object* v___f_4144_; lean_object* v___f_4145_; lean_object* v___f_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; 
lean_inc_ref_n(v_ch_4143_, 2);
v___f_4144_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4144_, 0, v_ch_4143_);
v___f_4145_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__0));
v___f_4146_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__1));
v___x_4147_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_4147_, 0, lean_box(0));
lean_closure_set(v___x_4147_, 1, lean_box(0));
lean_closure_set(v___x_4147_, 2, v_ch_4143_);
lean_closure_set(v___x_4147_, 3, v___f_4145_);
v___x_4148_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_4148_, 0, lean_box(0));
lean_closure_set(v___x_4148_, 1, lean_box(0));
lean_closure_set(v___x_4148_, 2, v_ch_4143_);
lean_closure_set(v___x_4148_, 3, v___f_4146_);
v___x_4149_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4149_, 0, v___x_4147_);
lean_ctor_set(v___x_4149_, 1, v___f_4144_);
lean_ctor_set(v___x_4149_, 2, v___x_4148_);
return v___x_4149_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector(lean_object* v_00_u03b1_4150_, lean_object* v_ch_4151_){
_start:
{
lean_object* v___x_4152_; 
v___x_4152_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg(v_ch_4151_);
return v___x_4152_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1(lean_object* v_00_u03b1_4153_, lean_object* v_q_4154_, lean_object* v___y_4155_){
_start:
{
lean_object* v___x_4157_; 
v___x_4157_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg(v_q_4154_, v___y_4155_);
return v___x_4157_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___boxed(lean_object* v_00_u03b1_4158_, lean_object* v_q_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_){
_start:
{
lean_object* v_res_4162_; 
v_res_4162_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1(v_00_u03b1_4158_, v_q_4159_, v___y_4160_);
lean_dec(v___y_4160_);
return v_res_4162_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1(lean_object* v_00_u03b1_4163_, lean_object* v_x_4164_, lean_object* v_x_4165_, lean_object* v___y_4166_){
_start:
{
lean_object* v___x_4168_; 
v___x_4168_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_x_4164_, v_x_4165_);
return v___x_4168_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___boxed(lean_object* v_00_u03b1_4169_, lean_object* v_x_4170_, lean_object* v_x_4171_, lean_object* v___y_4172_, lean_object* v___y_4173_){
_start:
{
lean_object* v_res_4174_; 
v_res_4174_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1(v_00_u03b1_4169_, v_x_4170_, v_x_4171_, v___y_4172_);
lean_dec(v___y_4172_);
return v_res_4174_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl___redArg(lean_object* v_x_4175_){
_start:
{
lean_object* v___x_4176_; 
v___x_4176_ = lean_obj_tag_nat(v_x_4175_);
return v___x_4176_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl___redArg___boxed(lean_object* v_x_4177_){
_start:
{
lean_object* v_res_4178_; 
v_res_4178_ = l_Std_CloseableChannel_Flavors_ctorIdx___impl___redArg(v_x_4177_);
lean_dec_ref(v_x_4177_);
return v_res_4178_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl(lean_object* v_00_u03b1_4179_, lean_object* v_x_4180_){
_start:
{
lean_object* v___x_4181_; 
v___x_4181_ = lean_obj_tag_nat(v_x_4180_);
return v___x_4181_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl___boxed(lean_object* v_00_u03b1_4182_, lean_object* v_x_4183_){
_start:
{
lean_object* v_res_4184_; 
v_res_4184_ = l_Std_CloseableChannel_Flavors_ctorIdx___impl(v_00_u03b1_4182_, v_x_4183_);
lean_dec_ref(v_x_4183_);
return v_res_4184_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorElim___redArg(lean_object* v_t_4185_, lean_object* v_k_4186_){
_start:
{
lean_object* v_ch_4187_; lean_object* v___x_4188_; 
v_ch_4187_ = lean_ctor_get(v_t_4185_, 0);
lean_inc_ref(v_ch_4187_);
lean_dec_ref(v_t_4185_);
v___x_4188_ = lean_apply_1(v_k_4186_, v_ch_4187_);
return v___x_4188_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorElim(lean_object* v_00_u03b1_4189_, lean_object* v_motive_4190_, lean_object* v_ctorIdx_4191_, lean_object* v_t_4192_, lean_object* v_h_4193_, lean_object* v_k_4194_){
_start:
{
lean_object* v___x_4195_; 
v___x_4195_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4192_, v_k_4194_);
return v___x_4195_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorElim___boxed(lean_object* v_00_u03b1_4196_, lean_object* v_motive_4197_, lean_object* v_ctorIdx_4198_, lean_object* v_t_4199_, lean_object* v_h_4200_, lean_object* v_k_4201_){
_start:
{
lean_object* v_res_4202_; 
v_res_4202_ = l_Std_CloseableChannel_Flavors_ctorElim(v_00_u03b1_4196_, v_motive_4197_, v_ctorIdx_4198_, v_t_4199_, v_h_4200_, v_k_4201_);
lean_dec(v_ctorIdx_4198_);
return v_res_4202_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_unbounded_elim___redArg(lean_object* v_t_4203_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_unbounded_4204_){
_start:
{
lean_object* v___x_4205_; 
v___x_4205_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4203_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_unbounded_4204_);
return v___x_4205_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_unbounded_elim(lean_object* v_00_u03b1_4206_, lean_object* v_motive_4207_, lean_object* v_t_4208_, lean_object* v_h_4209_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_unbounded_4210_){
_start:
{
lean_object* v___x_4211_; 
v___x_4211_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4208_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_unbounded_4210_);
return v___x_4211_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_zero_elim___redArg(lean_object* v_t_4212_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_zero_4213_){
_start:
{
lean_object* v___x_4214_; 
v___x_4214_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4212_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_zero_4213_);
return v___x_4214_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_zero_elim(lean_object* v_00_u03b1_4215_, lean_object* v_motive_4216_, lean_object* v_t_4217_, lean_object* v_h_4218_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_zero_4219_){
_start:
{
lean_object* v___x_4220_; 
v___x_4220_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4217_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_zero_4219_);
return v___x_4220_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_bounded_elim___redArg(lean_object* v_t_4221_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_bounded_4222_){
_start:
{
lean_object* v___x_4223_; 
v___x_4223_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4221_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_bounded_4222_);
return v___x_4223_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_bounded_elim(lean_object* v_00_u03b1_4224_, lean_object* v_motive_4225_, lean_object* v_t_4226_, lean_object* v_h_4227_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_bounded_4228_){
_start:
{
lean_object* v___x_4229_; 
v___x_4229_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4226_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_bounded_4228_);
return v___x_4229_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new___redArg(lean_object* v_capacity_4230_){
_start:
{
if (!lean_is_scalar(v_capacity_4230_))
{
lean_object* v_val_4234_; lean_object* v___x_4236_; uint8_t v_isShared_4237_; uint8_t v_isSharedCheck_4251_; 
v_val_4234_ = lean_ctor_get(v_capacity_4230_, 0);
v_isSharedCheck_4251_ = !lean_is_exclusive(v_capacity_4230_);
if (v_isSharedCheck_4251_ == 0)
{
v___x_4236_ = v_capacity_4230_;
v_isShared_4237_ = v_isSharedCheck_4251_;
goto v_resetjp_4235_;
}
else
{
lean_inc(v_val_4234_);
lean_dec(v_capacity_4230_);
v___x_4236_ = lean_box(0);
v_isShared_4237_ = v_isSharedCheck_4251_;
goto v_resetjp_4235_;
}
v_resetjp_4235_:
{
lean_object* v_zero_4238_; uint8_t v_isZero_4239_; 
v_zero_4238_ = lean_unsigned_to_nat(0u);
v_isZero_4239_ = lean_nat_dec_eq(v_val_4234_, v_zero_4238_);
if (v_isZero_4239_ == 1)
{
lean_object* v___x_4240_; lean_object* v___x_4242_; 
lean_dec(v_val_4234_);
v___x_4240_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg();
if (v_isShared_4237_ == 0)
{
lean_ctor_set(v___x_4236_, 0, v___x_4240_);
v___x_4242_ = v___x_4236_;
goto v_reusejp_4241_;
}
else
{
lean_object* v_reuseFailAlloc_4243_; 
v_reuseFailAlloc_4243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4243_, 0, v___x_4240_);
v___x_4242_ = v_reuseFailAlloc_4243_;
goto v_reusejp_4241_;
}
v_reusejp_4241_:
{
return v___x_4242_;
}
}
else
{
lean_object* v_one_4244_; lean_object* v_n_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4249_; 
v_one_4244_ = lean_unsigned_to_nat(1u);
v_n_4245_ = lean_nat_sub(v_val_4234_, v_one_4244_);
lean_dec(v_val_4234_);
v___x_4246_ = lean_nat_add(v_n_4245_, v_one_4244_);
lean_dec(v_n_4245_);
v___x_4247_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg(v___x_4246_);
if (v_isShared_4237_ == 0)
{
lean_ctor_set_tag(v___x_4236_, 2);
lean_ctor_set(v___x_4236_, 0, v___x_4247_);
v___x_4249_ = v___x_4236_;
goto v_reusejp_4248_;
}
else
{
lean_object* v_reuseFailAlloc_4250_; 
v_reuseFailAlloc_4250_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4250_, 0, v___x_4247_);
v___x_4249_ = v_reuseFailAlloc_4250_;
goto v_reusejp_4248_;
}
v_reusejp_4248_:
{
return v___x_4249_;
}
}
}
}
else
{
lean_object* v___x_4232_; lean_object* v___x_4233_; 
v___x_4232_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg();
v___x_4233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4233_, 0, v___x_4232_);
return v___x_4233_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new___redArg___boxed(lean_object* v_capacity_4252_, lean_object* v_a_4253_){
_start:
{
lean_object* v_res_4254_; 
v_res_4254_ = l_Std_CloseableChannel_new___redArg(v_capacity_4252_);
return v_res_4254_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new(lean_object* v_00_u03b1_4255_, lean_object* v_capacity_4256_){
_start:
{
lean_object* v___x_4258_; 
v___x_4258_ = l_Std_CloseableChannel_new___redArg(v_capacity_4256_);
return v___x_4258_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new___boxed(lean_object* v_00_u03b1_4259_, lean_object* v_capacity_4260_, lean_object* v_a_4261_){
_start:
{
lean_object* v_res_4262_; 
v_res_4262_ = l_Std_CloseableChannel_new(v_00_u03b1_4259_, v_capacity_4260_);
return v_res_4262_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_trySend___redArg(lean_object* v_ch_4263_, lean_object* v_v_4264_){
_start:
{
switch(lean_ptr_tag(v_ch_4263_))
{
case 0:
{
lean_object* v_ch_4266_; uint8_t v___x_4267_; 
v_ch_4266_ = lean_ctor_get(v_ch_4263_, 0);
lean_inc_ref(v_ch_4266_);
lean_dec_ref_known(v_ch_4263_, 1);
v___x_4267_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(v_ch_4266_, v_v_4264_);
return v___x_4267_;
}
case 1:
{
lean_object* v_ch_4268_; lean_object* v___x_4269_; uint8_t v___x_4270_; 
v_ch_4268_ = lean_ctor_get(v_ch_4263_, 0);
lean_inc_ref(v_ch_4268_);
lean_dec_ref_known(v_ch_4263_, 1);
v___x_4269_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg(v_ch_4268_, v_v_4264_);
v___x_4270_ = lean_unbox(v___x_4269_);
lean_dec(v___x_4269_);
return v___x_4270_;
}
case 2:
{
lean_object* v_ch_4271_; lean_object* v___x_4272_; uint8_t v___x_4273_; 
v_ch_4271_ = lean_ctor_get(v_ch_4263_, 0);
lean_inc_ref(v_ch_4271_);
lean_dec_ref_known(v_ch_4263_, 1);
v___x_4272_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg(v_ch_4271_, v_v_4264_);
v___x_4273_ = lean_unbox(v___x_4272_);
lean_dec(v___x_4272_);
return v___x_4273_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_trySend___redArg___boxed(lean_object* v_ch_4274_, lean_object* v_v_4275_, lean_object* v_a_4276_){
_start:
{
uint8_t v_res_4277_; lean_object* v_r_4278_; 
v_res_4277_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4274_, v_v_4275_);
v_r_4278_ = lean_box(v_res_4277_);
return v_r_4278_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_trySend(lean_object* v_00_u03b1_4279_, lean_object* v_ch_4280_, lean_object* v_v_4281_){
_start:
{
uint8_t v___x_4283_; 
v___x_4283_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4280_, v_v_4281_);
return v___x_4283_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_trySend___boxed(lean_object* v_00_u03b1_4284_, lean_object* v_ch_4285_, lean_object* v_v_4286_, lean_object* v_a_4287_){
_start:
{
uint8_t v_res_4288_; lean_object* v_r_4289_; 
v_res_4288_ = l_Std_CloseableChannel_trySend(v_00_u03b1_4284_, v_ch_4285_, v_v_4286_);
v_r_4289_ = lean_box(v_res_4288_);
return v_r_4289_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send___redArg(lean_object* v_ch_4290_, lean_object* v_v_4291_){
_start:
{
switch(lean_ptr_tag(v_ch_4290_))
{
case 0:
{
lean_object* v_ch_4293_; lean_object* v___x_4294_; 
v_ch_4293_ = lean_ctor_get(v_ch_4290_, 0);
lean_inc_ref(v_ch_4293_);
lean_dec_ref_known(v_ch_4290_, 1);
v___x_4294_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg(v_ch_4293_, v_v_4291_);
return v___x_4294_;
}
case 1:
{
lean_object* v_ch_4295_; lean_object* v___x_4296_; 
v_ch_4295_ = lean_ctor_get(v_ch_4290_, 0);
lean_inc_ref(v_ch_4295_);
lean_dec_ref_known(v_ch_4290_, 1);
v___x_4296_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(v_ch_4295_, v_v_4291_);
return v___x_4296_;
}
case 2:
{
lean_object* v_ch_4297_; lean_object* v___x_4298_; 
v_ch_4297_ = lean_ctor_get(v_ch_4290_, 0);
lean_inc_ref(v_ch_4297_);
lean_dec_ref_known(v_ch_4290_, 1);
v___x_4298_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(v_ch_4297_, v_v_4291_);
return v___x_4298_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send___redArg___boxed(lean_object* v_ch_4299_, lean_object* v_v_4300_, lean_object* v_a_4301_){
_start:
{
lean_object* v_res_4302_; 
v_res_4302_ = l_Std_CloseableChannel_send___redArg(v_ch_4299_, v_v_4300_);
return v_res_4302_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send(lean_object* v_00_u03b1_4303_, lean_object* v_ch_4304_, lean_object* v_v_4305_){
_start:
{
lean_object* v___x_4307_; 
v___x_4307_ = l_Std_CloseableChannel_send___redArg(v_ch_4304_, v_v_4305_);
return v___x_4307_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send___boxed(lean_object* v_00_u03b1_4308_, lean_object* v_ch_4309_, lean_object* v_v_4310_, lean_object* v_a_4311_){
_start:
{
lean_object* v_res_4312_; 
v_res_4312_ = l_Std_CloseableChannel_send(v_00_u03b1_4308_, v_ch_4309_, v_v_4310_);
return v_res_4312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_close___redArg(lean_object* v_ch_4313_){
_start:
{
switch(lean_ptr_tag(v_ch_4313_))
{
case 0:
{
lean_object* v_ch_4315_; 
v_ch_4315_ = lean_ctor_get(v_ch_4313_, 0);
lean_inc_ref(v_ch_4315_);
lean_dec_ref_known(v_ch_4313_, 1);
return l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(v_ch_4315_);
}
case 1:
{
lean_object* v_ch_4318_; 
v_ch_4318_ = lean_ctor_get(v_ch_4313_, 0);
lean_inc_ref(v_ch_4318_);
lean_dec_ref_known(v_ch_4313_, 1);
return l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(v_ch_4318_);
}
case 2:
{
lean_object* v_ch_4321_; 
v_ch_4321_ = lean_ctor_get(v_ch_4313_, 0);
lean_inc_ref(v_ch_4321_);
lean_dec_ref_known(v_ch_4313_, 1);
return l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(v_ch_4321_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close___redArg___boxed(lean_object* v_ch_4324_, lean_object* v_a_4325_){
_start:
{
lean_object* v_res_4326_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_close___redArg(v_ch_4324_);
v_res_4326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4326_, 0, _res.v0);
}
return v_res_4326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_close(lean_object* v_00_u03b1_4327_, lean_object* v_ch_4328_){
_start:
{
return l_Std_CloseableChannel_close___redArg(v_ch_4328_);
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close___boxed(lean_object* v_00_u03b1_4332_, lean_object* v_ch_4333_, lean_object* v_a_4334_){
_start:
{
lean_object* v_res_4335_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_close(v_00_u03b1_4332_, v_ch_4333_);
v_res_4335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4335_, 0, _res.v0);
}
return v_res_4335_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_isClosed___redArg(lean_object* v_ch_4336_){
_start:
{
switch(lean_ptr_tag(v_ch_4336_))
{
case 0:
{
lean_object* v_ch_4338_; lean_object* v___x_4339_; uint8_t v___x_4340_; 
v_ch_4338_ = lean_ctor_get(v_ch_4336_, 0);
lean_inc_ref(v_ch_4338_);
lean_dec_ref_known(v_ch_4336_, 1);
v___x_4339_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg(v_ch_4338_);
v___x_4340_ = lean_unbox(v___x_4339_);
lean_dec(v___x_4339_);
return v___x_4340_;
}
case 1:
{
lean_object* v_ch_4341_; lean_object* v___x_4342_; uint8_t v___x_4343_; 
v_ch_4341_ = lean_ctor_get(v_ch_4336_, 0);
lean_inc_ref(v_ch_4341_);
lean_dec_ref_known(v_ch_4336_, 1);
v___x_4342_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg(v_ch_4341_);
v___x_4343_ = lean_unbox(v___x_4342_);
lean_dec(v___x_4342_);
return v___x_4343_;
}
case 2:
{
lean_object* v_ch_4344_; lean_object* v___x_4345_; uint8_t v___x_4346_; 
v_ch_4344_ = lean_ctor_get(v_ch_4336_, 0);
lean_inc_ref(v_ch_4344_);
lean_dec_ref_known(v_ch_4336_, 1);
v___x_4345_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg(v_ch_4344_);
v___x_4346_ = lean_unbox(v___x_4345_);
lean_dec(v___x_4345_);
return v___x_4346_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_isClosed___redArg___boxed(lean_object* v_ch_4347_, lean_object* v_a_4348_){
_start:
{
uint8_t v_res_4349_; lean_object* v_r_4350_; 
v_res_4349_ = l_Std_CloseableChannel_isClosed___redArg(v_ch_4347_);
v_r_4350_ = lean_box(v_res_4349_);
return v_r_4350_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_isClosed(lean_object* v_00_u03b1_4351_, lean_object* v_ch_4352_){
_start:
{
uint8_t v___x_4354_; 
v___x_4354_ = l_Std_CloseableChannel_isClosed___redArg(v_ch_4352_);
return v___x_4354_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_isClosed___boxed(lean_object* v_00_u03b1_4355_, lean_object* v_ch_4356_, lean_object* v_a_4357_){
_start:
{
uint8_t v_res_4358_; lean_object* v_r_4359_; 
v_res_4358_ = l_Std_CloseableChannel_isClosed(v_00_u03b1_4355_, v_ch_4356_);
v_r_4359_ = lean_box(v_res_4358_);
return v_r_4359_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv___redArg(lean_object* v_ch_4360_){
_start:
{
switch(lean_ptr_tag(v_ch_4360_))
{
case 0:
{
lean_object* v_ch_4362_; lean_object* v___x_4363_; 
v_ch_4362_ = lean_ctor_get(v_ch_4360_, 0);
lean_inc_ref(v_ch_4362_);
lean_dec_ref_known(v_ch_4360_, 1);
v___x_4363_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg(v_ch_4362_);
return v___x_4363_;
}
case 1:
{
lean_object* v_ch_4364_; lean_object* v___x_4365_; 
v_ch_4364_ = lean_ctor_get(v_ch_4360_, 0);
lean_inc_ref(v_ch_4364_);
lean_dec_ref_known(v_ch_4360_, 1);
v___x_4365_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg(v_ch_4364_);
return v___x_4365_;
}
case 2:
{
lean_object* v_ch_4366_; lean_object* v___x_4367_; 
v_ch_4366_ = lean_ctor_get(v_ch_4360_, 0);
lean_inc_ref(v_ch_4366_);
lean_dec_ref_known(v_ch_4360_, 1);
v___x_4367_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg(v_ch_4366_);
return v___x_4367_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv___redArg___boxed(lean_object* v_ch_4368_, lean_object* v_a_4369_){
_start:
{
lean_object* v_res_4370_; 
v_res_4370_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4368_);
return v_res_4370_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv(lean_object* v_00_u03b1_4371_, lean_object* v_ch_4372_){
_start:
{
lean_object* v___x_4374_; 
v___x_4374_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4372_);
return v___x_4374_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv___boxed(lean_object* v_00_u03b1_4375_, lean_object* v_ch_4376_, lean_object* v_a_4377_){
_start:
{
lean_object* v_res_4378_; 
v_res_4378_ = l_Std_CloseableChannel_tryRecv(v_00_u03b1_4375_, v_ch_4376_);
return v_res_4378_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv___redArg(lean_object* v_ch_4379_){
_start:
{
switch(lean_ptr_tag(v_ch_4379_))
{
case 0:
{
lean_object* v_ch_4381_; lean_object* v___x_4382_; 
v_ch_4381_ = lean_ctor_get(v_ch_4379_, 0);
lean_inc_ref(v_ch_4381_);
lean_dec_ref_known(v_ch_4379_, 1);
v___x_4382_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg(v_ch_4381_);
return v___x_4382_;
}
case 1:
{
lean_object* v_ch_4383_; lean_object* v___x_4384_; 
v_ch_4383_ = lean_ctor_get(v_ch_4379_, 0);
lean_inc_ref(v_ch_4383_);
lean_dec_ref_known(v_ch_4379_, 1);
v___x_4384_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg(v_ch_4383_);
return v___x_4384_;
}
case 2:
{
lean_object* v_ch_4385_; lean_object* v___x_4386_; 
v_ch_4385_ = lean_ctor_get(v_ch_4379_, 0);
lean_inc_ref(v_ch_4385_);
lean_dec_ref_known(v_ch_4379_, 1);
v___x_4386_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(v_ch_4385_);
return v___x_4386_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv___redArg___boxed(lean_object* v_ch_4387_, lean_object* v_a_4388_){
_start:
{
lean_object* v_res_4389_; 
v_res_4389_ = l_Std_CloseableChannel_recv___redArg(v_ch_4387_);
return v_res_4389_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv(lean_object* v_00_u03b1_4390_, lean_object* v_ch_4391_){
_start:
{
lean_object* v___x_4393_; 
v___x_4393_ = l_Std_CloseableChannel_recv___redArg(v_ch_4391_);
return v___x_4393_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv___boxed(lean_object* v_00_u03b1_4394_, lean_object* v_ch_4395_, lean_object* v_a_4396_){
_start:
{
lean_object* v_res_4397_; 
v_res_4397_ = l_Std_CloseableChannel_recv(v_00_u03b1_4394_, v_ch_4395_);
return v_res_4397_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recvSelector___redArg(lean_object* v_ch_4398_){
_start:
{
switch(lean_ptr_tag(v_ch_4398_))
{
case 0:
{
lean_object* v_ch_4399_; lean_object* v___x_4400_; 
v_ch_4399_ = lean_ctor_get(v_ch_4398_, 0);
lean_inc_ref(v_ch_4399_);
lean_dec_ref_known(v_ch_4398_, 1);
v___x_4400_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg(v_ch_4399_);
return v___x_4400_;
}
case 1:
{
lean_object* v_ch_4401_; lean_object* v___x_4402_; 
v_ch_4401_ = lean_ctor_get(v_ch_4398_, 0);
lean_inc_ref(v_ch_4401_);
lean_dec_ref_known(v_ch_4398_, 1);
v___x_4402_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg(v_ch_4401_);
return v___x_4402_;
}
case 2:
{
lean_object* v_ch_4403_; lean_object* v___x_4404_; 
v_ch_4403_ = lean_ctor_get(v_ch_4398_, 0);
lean_inc_ref(v_ch_4403_);
lean_dec_ref_known(v_ch_4398_, 1);
v___x_4404_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg(v_ch_4403_);
return v___x_4404_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recvSelector(lean_object* v_00_u03b1_4405_, lean_object* v_ch_4406_){
_start:
{
lean_object* v___x_4407_; 
v___x_4407_ = l_Std_CloseableChannel_recvSelector___redArg(v_ch_4406_);
return v___x_4407_;
}
}
static lean_object* _init_l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_4408_; lean_object* v___x_4409_; 
v___x_4408_ = lean_box(0);
v___x_4409_ = lean_task_pure(v___x_4408_);
return v___x_4409_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg___lam__0(lean_object* v_f_4410_, lean_object* v_ch_4411_, lean_object* v_prio_4412_, lean_object* v_x_4413_){
_start:
{
if (!lean_is_scalar(v_x_4413_))
{
lean_object* v_val_4416_; lean_object* v___x_4417_; lean_object* v___x_4418_; 
v_val_4416_ = lean_ctor_get(v_x_4413_, 0);
lean_inc(v_val_4416_);
lean_dec_ref_known(v_x_4413_, 1);
lean_inc_ref(v_f_4410_);
v___x_4417_ = lean_apply_2(v_f_4410_, v_val_4416_, lean_box(0));
v___x_4418_ = l_Std_CloseableChannel_forAsync___redArg(v_f_4410_, v_ch_4411_, v_prio_4412_);
return v___x_4418_;
}
else
{
lean_object* v___x_4415_; 
lean_dec(v_prio_4412_);
lean_dec_ref(v_ch_4411_);
lean_dec_ref(v_f_4410_);
v___x_4415_ = lean_obj_once(&l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0, &l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0_once, _init_l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0);
return v___x_4415_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg___lam__0___boxed(lean_object* v_f_4419_, lean_object* v_ch_4420_, lean_object* v_prio_4421_, lean_object* v_x_4422_, lean_object* v___y_4423_){
_start:
{
lean_object* v_res_4424_; 
v_res_4424_ = l_Std_CloseableChannel_forAsync___redArg___lam__0(v_f_4419_, v_ch_4420_, v_prio_4421_, v_x_4422_);
return v_res_4424_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg(lean_object* v_f_4425_, lean_object* v_ch_4426_, lean_object* v_prio_4427_){
_start:
{
lean_object* v___f_4429_; lean_object* v___x_4430_; uint8_t v___x_4431_; lean_object* v___x_4432_; 
lean_inc(v_prio_4427_);
lean_inc_ref(v_ch_4426_);
v___f_4429_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_forAsync___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4429_, 0, v_f_4425_);
lean_closure_set(v___f_4429_, 1, v_ch_4426_);
lean_closure_set(v___f_4429_, 2, v_prio_4427_);
v___x_4430_ = l_Std_CloseableChannel_recv___redArg(v_ch_4426_);
v___x_4431_ = 0;
v___x_4432_ = lean_io_bind_task(v___x_4430_, v___f_4429_, v_prio_4427_, v___x_4431_);
return v___x_4432_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg___boxed(lean_object* v_f_4433_, lean_object* v_ch_4434_, lean_object* v_prio_4435_, lean_object* v_a_4436_){
_start:
{
lean_object* v_res_4437_; 
v_res_4437_ = l_Std_CloseableChannel_forAsync___redArg(v_f_4433_, v_ch_4434_, v_prio_4435_);
return v_res_4437_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync(lean_object* v_00_u03b1_4438_, lean_object* v_f_4439_, lean_object* v_ch_4440_, lean_object* v_prio_4441_){
_start:
{
lean_object* v___x_4443_; 
v___x_4443_ = l_Std_CloseableChannel_forAsync___redArg(v_f_4439_, v_ch_4440_, v_prio_4441_);
return v___x_4443_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___boxed(lean_object* v_00_u03b1_4444_, lean_object* v_f_4445_, lean_object* v_ch_4446_, lean_object* v_prio_4447_, lean_object* v_a_4448_){
_start:
{
lean_object* v_res_4449_; 
v_res_4449_ = l_Std_CloseableChannel_forAsync(v_00_u03b1_4444_, v_f_4445_, v_ch_4446_, v_prio_4447_);
return v_res_4449_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0(lean_object* v_x_4450_){
_start:
{
lean_object* v___x_4452_; uint8_t v_tag_4453_; 
v___x_4452_ = lean_box(0);
v_tag_4453_ = 0;
struct lean_results_1 _res = {v___x_4452_, v_tag_4453_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0___boxed(lean_object* v_x_4454_, lean_object* v___y_4455_){
_start:
{
lean_object* v_res_4456_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0(v_x_4454_);
v_res_4456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4456_, 0, _res.v0);
}
lean_dec_ref(v_x_4454_);
return v_res_4456_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg(){
_start:
{
lean_object* v___x_4463_; 
v___x_4463_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__2));
return v___x_4463_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___boxed(lean_object* v___dummy_4464_){
_start:
{
lean_object* v_res_4465_; 
v_res_4465_ = l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg();
return v_res_4465_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_4466_; 
v___x_4466_ = l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg();
return v___x_4466_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited(lean_object* v_00_u03b1_4467_, lean_object* v_inst_4468_){
_start:
{
lean_object* v___x_4469_; 
v___x_4469_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0, &l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0_once, _init_l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0);
return v___x_4469_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___boxed(lean_object* v_00_u03b1_4470_, lean_object* v_inst_4471_){
_start:
{
lean_object* v_res_4472_; 
v_res_4472_ = l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited(v_00_u03b1_4470_, v_inst_4471_);
lean_dec(v_inst_4471_);
return v_res_4472_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__0(lean_object* v_a_4473_){
_start:
{
uint8_t v_tag_4474_; 
v_tag_4474_ = 1;
struct lean_results_1 _res = {v_a_4473_, v_tag_4474_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__0___boxed(lean_object* v_a_4475_){
_start:
{
lean_object* v_res_4476_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__0(v_a_4475_);
v_res_4476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4476_, 0, _res.v0);
}
return v_res_4476_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1(lean_object* v___f_4477_, lean_object* v_x_4478_){
_start:
{
if (lean_ptr_tag(v_x_4478_) == 0)
{
lean_object* v_a_4480_; lean_object* v___x_4482_; uint8_t v_isShared_4483_; uint8_t v_isSharedCheck_4488_; 
lean_dec_ref(v___f_4477_);
v_a_4480_ = lean_ctor_get(v_x_4478_, 0);
v_isSharedCheck_4488_ = !lean_is_exclusive(v_x_4478_);
if (v_isSharedCheck_4488_ == 0)
{
v___x_4482_ = v_x_4478_;
v_isShared_4483_ = v_isSharedCheck_4488_;
goto v_resetjp_4481_;
}
else
{
lean_inc(v_a_4480_);
lean_dec(v_x_4478_);
v___x_4482_ = lean_box(0);
v_isShared_4483_ = v_isSharedCheck_4488_;
goto v_resetjp_4481_;
}
v_resetjp_4481_:
{
lean_object* v___x_4485_; 
if (v_isShared_4483_ == 0)
{
v___x_4485_ = v___x_4482_;
goto v_reusejp_4484_;
}
else
{
lean_object* v_reuseFailAlloc_4487_; 
v_reuseFailAlloc_4487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4487_, 0, v_a_4480_);
v___x_4485_ = v_reuseFailAlloc_4487_;
goto v_reusejp_4484_;
}
v_reusejp_4484_:
{
lean_object* v___x_4486_; 
v___x_4486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4486_, 0, v___x_4485_);
return v___x_4486_;
}
}
}
else
{
lean_object* v_a_4489_; 
v_a_4489_ = lean_ctor_get(v_x_4478_, 0);
lean_inc(v_a_4489_);
lean_dec_ref_known(v_x_4478_, 1);
if (lean_obj_tag(v_a_4489_) == 0)
{
lean_object* v_a_4490_; lean_object* v___x_4492_; uint8_t v_isShared_4493_; uint8_t v_isSharedCheck_4498_; 
lean_dec_ref(v___f_4477_);
v_a_4490_ = lean_ctor_get(v_a_4489_, 0);
v_isSharedCheck_4498_ = !lean_is_exclusive(v_a_4489_);
if (v_isSharedCheck_4498_ == 0)
{
v___x_4492_ = v_a_4489_;
v_isShared_4493_ = v_isSharedCheck_4498_;
goto v_resetjp_4491_;
}
else
{
lean_inc(v_a_4490_);
lean_dec(v_a_4489_);
v___x_4492_ = lean_box(0);
v_isShared_4493_ = v_isSharedCheck_4498_;
goto v_resetjp_4491_;
}
v_resetjp_4491_:
{
lean_object* v___x_4495_; 
if (v_isShared_4493_ == 0)
{
v___x_4495_ = v___x_4492_;
goto v_reusejp_4494_;
}
else
{
lean_object* v_reuseFailAlloc_4497_; 
v_reuseFailAlloc_4497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4497_, 0, v_a_4490_);
v___x_4495_ = v_reuseFailAlloc_4497_;
goto v_reusejp_4494_;
}
v_reusejp_4494_:
{
lean_object* v___x_4496_; 
v___x_4496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4496_, 0, v___x_4495_);
return v___x_4496_;
}
}
}
else
{
lean_object* v_a_4499_; lean_object* v___x_4500_; uint8_t v___x_4501_; lean_object* v___x_4502_; lean_object* v___x_4503_; 
v_a_4499_ = lean_ctor_get(v_a_4489_, 0);
lean_inc(v_a_4499_);
lean_dec_ref_known(v_a_4489_, 1);
v___x_4500_ = lean_unsigned_to_nat(0u);
v___x_4501_ = 1;
v___x_4502_ = lean_task_map(v___f_4477_, v_a_4499_, v___x_4500_, v___x_4501_);
v___x_4503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4503_, 0, v___x_4502_);
return v___x_4503_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed(lean_object* v___f_4504_, lean_object* v_x_4505_, lean_object* v___y_4506_){
_start:
{
lean_object* v_res_4507_; 
v_res_4507_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1(v___f_4504_, v_x_4505_);
return v_res_4507_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2(lean_object* v___f_4508_, lean_object* v_receiver_4509_){
_start:
{
lean_object* v___x_4511_; uint8_t v___x_4512_; lean_object* v___x_4513_; lean_object* v___x_4514_; lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; 
v___x_4511_ = lean_unsigned_to_nat(0u);
v___x_4512_ = 0;
v___x_4513_ = l_Std_CloseableChannel_recv___redArg(v_receiver_4509_);
v___x_4514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4514_, 0, v___x_4513_);
v___x_4515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4515_, 0, v___x_4514_);
v___x_4516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4516_, 0, v___x_4515_);
v___x_4517_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4511_, v___x_4512_, v___x_4516_, v___f_4508_);
return v___x_4517_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed(lean_object* v___f_4518_, lean_object* v_receiver_4519_, lean_object* v___y_4520_){
_start:
{
lean_object* v_res_4521_; 
v_res_4521_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2(v___f_4518_, v_receiver_4519_);
return v_res_4521_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg(){
_start:
{
lean_object* v___f_4528_; 
v___f_4528_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__2));
return v___f_4528_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___boxed(lean_object* v___dummy_4529_){
_start:
{
lean_object* v_res_4530_; 
v_res_4530_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg();
return v_res_4530_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_4531_; 
v___x_4531_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg();
return v___x_4531_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited(lean_object* v_00_u03b1_4532_, lean_object* v_inst_4533_){
_start:
{
lean_object* v___x_4534_; 
v___x_4534_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0, &l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0_once, _init_l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0);
return v___x_4534_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___boxed(lean_object* v_00_u03b1_4535_, lean_object* v_inst_4536_){
_start:
{
lean_object* v_res_4537_; 
v_res_4537_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited(v_00_u03b1_4535_, v_inst_4536_);
lean_dec(v_inst_4536_);
return v_res_4537_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1(lean_object* v___f_4539_, lean_object* v_x_4540_){
_start:
{
if (lean_ptr_tag(v_x_4540_) == 0)
{
lean_object* v_a_4542_; lean_object* v___x_4544_; uint8_t v_isShared_4545_; uint8_t v_isSharedCheck_4550_; 
lean_dec_ref(v___f_4539_);
v_a_4542_ = lean_ctor_get(v_x_4540_, 0);
v_isSharedCheck_4550_ = !lean_is_exclusive(v_x_4540_);
if (v_isSharedCheck_4550_ == 0)
{
v___x_4544_ = v_x_4540_;
v_isShared_4545_ = v_isSharedCheck_4550_;
goto v_resetjp_4543_;
}
else
{
lean_inc(v_a_4542_);
lean_dec(v_x_4540_);
v___x_4544_ = lean_box(0);
v_isShared_4545_ = v_isSharedCheck_4550_;
goto v_resetjp_4543_;
}
v_resetjp_4543_:
{
lean_object* v___x_4547_; 
if (v_isShared_4545_ == 0)
{
v___x_4547_ = v___x_4544_;
goto v_reusejp_4546_;
}
else
{
lean_object* v_reuseFailAlloc_4549_; 
v_reuseFailAlloc_4549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4549_, 0, v_a_4542_);
v___x_4547_ = v_reuseFailAlloc_4549_;
goto v_reusejp_4546_;
}
v_reusejp_4546_:
{
lean_object* v___x_4548_; 
v___x_4548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4548_, 0, v___x_4547_);
return v___x_4548_;
}
}
}
else
{
lean_object* v_a_4551_; lean_object* v___x_4552_; lean_object* v___x_4553_; lean_object* v___x_4554_; lean_object* v___x_4555_; uint8_t v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; 
v_a_4551_ = lean_ctor_get(v_x_4540_, 0);
lean_inc(v_a_4551_);
lean_dec_ref_known(v_x_4540_, 1);
v___x_4552_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1___closed__0));
v___x_4553_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_4553_, 0, lean_box(0));
lean_closure_set(v___x_4553_, 1, lean_box(0));
lean_closure_set(v___x_4553_, 2, lean_box(0));
lean_closure_set(v___x_4553_, 3, v___x_4552_);
lean_closure_set(v___x_4553_, 4, v___f_4539_);
v___x_4554_ = lean_alloc_closure((void*)(l_Except_mapError___boxed), 5, 4);
lean_closure_set(v___x_4554_, 0, lean_box(0));
lean_closure_set(v___x_4554_, 1, lean_box(0));
lean_closure_set(v___x_4554_, 2, lean_box(0));
lean_closure_set(v___x_4554_, 3, v___x_4553_);
v___x_4555_ = lean_unsigned_to_nat(0u);
v___x_4556_ = 1;
v___x_4557_ = lean_task_map(v___x_4554_, v_a_4551_, v___x_4555_, v___x_4556_);
v___x_4558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4558_, 0, v___x_4557_);
return v___x_4558_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object* v___f_4559_, lean_object* v_x_4560_, lean_object* v___y_4561_){
_start:
{
lean_object* v_res_4562_; 
v_res_4562_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1(v___f_4559_, v_x_4560_);
return v_res_4562_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__0(lean_object* v___f_4563_, lean_object* v_receiver_4564_, lean_object* v_x_4565_){
_start:
{
lean_object* v___x_4567_; uint8_t v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; 
v___x_4567_ = lean_unsigned_to_nat(0u);
v___x_4568_ = 0;
v___x_4569_ = l_Std_CloseableChannel_send___redArg(v_receiver_4564_, v_x_4565_);
v___x_4570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4570_, 0, v___x_4569_);
v___x_4571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4571_, 0, v___x_4570_);
v___x_4572_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4567_, v___x_4568_, v___x_4571_, v___f_4563_);
return v___x_4572_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__0___boxed(lean_object* v___f_4573_, lean_object* v_receiver_4574_, lean_object* v_x_4575_, lean_object* v___y_4576_){
_start:
{
lean_object* v_res_4577_; 
v_res_4577_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__0(v___f_4573_, v_receiver_4574_, v_x_4575_);
return v_res_4577_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__2(lean_object* v_x_4578_){
_start:
{
lean_object* v___x_4580_; 
v___x_4580_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_4580_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object* v_x_4581_, lean_object* v___y_4582_){
_start:
{
lean_object* v_res_4583_; 
v_res_4583_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__2(v_x_4581_);
lean_dec_ref(v_x_4581_);
return v_res_4583_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3(lean_object* v___f_4584_, lean_object* v_socket_4585_, lean_object* v_x_4586_, lean_object* v___y_4587_){
_start:
{
lean_object* v___x_4589_; 
v___x_4589_ = lean_apply_3(v___f_4584_, v_socket_4585_, v___y_4587_, lean_box(0));
return v___x_4589_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3___boxed(lean_object* v___f_4590_, lean_object* v_socket_4591_, lean_object* v_x_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_){
_start:
{
lean_object* v_res_4595_; 
v_res_4595_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3(v___f_4590_, v_socket_4591_, v_x_4592_, v___y_4593_);
return v_res_4595_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4(lean_object* v___f_4596_, lean_object* v___x_4597_, lean_object* v_socket_4598_, lean_object* v_data_4599_){
_start:
{
lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; uint8_t v___x_4604_; 
v___x_4601_ = lean_unsigned_to_nat(0u);
v___x_4602_ = lean_array_get_size(v_data_4599_);
v___x_4603_ = lean_box(0);
v___x_4604_ = lean_nat_dec_lt(v___x_4601_, v___x_4602_);
if (v___x_4604_ == 0)
{
lean_object* v___x_4605_; 
lean_dec_ref(v_data_4599_);
lean_dec_ref(v_socket_4598_);
lean_dec_ref(v___x_4597_);
lean_dec_ref(v___f_4596_);
v___x_4605_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_4605_;
}
else
{
lean_object* v___f_4606_; size_t v___x_4607_; size_t v___x_4608_; lean_object* v___x_346__overap_4609_; lean_object* v___x_4610_; 
v___f_4606_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3___boxed), 5, 2);
lean_closure_set(v___f_4606_, 0, v___f_4596_);
lean_closure_set(v___f_4606_, 1, v_socket_4598_);
v___x_4607_ = ((size_t)0ULL);
v___x_4608_ = lean_usize_of_nat(v___x_4602_);
v___x_346__overap_4609_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4597_, v___f_4606_, v_data_4599_, v___x_4607_, v___x_4608_, v___x_4603_);
v___x_4610_ = lean_apply_1(v___x_346__overap_4609_, lean_box(0));
return v___x_4610_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4___boxed(lean_object* v___f_4611_, lean_object* v___x_4612_, lean_object* v_socket_4613_, lean_object* v_data_4614_, lean_object* v___y_4615_){
_start:
{
lean_object* v_res_4616_; 
v_res_4616_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4(v___f_4611_, v___x_4612_, v_socket_4613_, v_data_4614_);
return v_res_4616_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3(void){
_start:
{
lean_object* v___x_4622_; 
v___x_4622_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_4622_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4(void){
_start:
{
lean_object* v___x_4623_; lean_object* v___f_4624_; lean_object* v___f_4625_; 
v___x_4623_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3);
v___f_4624_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__1));
v___f_4625_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4___boxed), 5, 2);
lean_closure_set(v___f_4625_, 0, v___f_4624_);
lean_closure_set(v___f_4625_, 1, v___x_4623_);
return v___f_4625_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5(void){
_start:
{
lean_object* v___f_4626_; lean_object* v___f_4627_; lean_object* v___f_4628_; lean_object* v___x_4629_; 
v___f_4626_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__2));
v___f_4627_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4);
v___f_4628_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__1));
v___x_4629_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4629_, 0, v___f_4628_);
lean_ctor_set(v___x_4629_, 1, v___f_4627_);
lean_ctor_set(v___x_4629_, 2, v___f_4626_);
return v___x_4629_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg(){
_start:
{
lean_object* v___x_4631_; 
v___x_4631_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5);
return v___x_4631_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___boxed(lean_object* v___dummy_4632_){
_start:
{
lean_object* v_res_4633_; 
v_res_4633_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg();
return v_res_4633_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_4634_; 
v___x_4634_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg();
return v___x_4634_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited(lean_object* v_00_u03b1_4635_, lean_object* v_inst_4636_){
_start:
{
lean_object* v___x_4637_; 
v___x_4637_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0);
return v___x_4637_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___boxed(lean_object* v_00_u03b1_4638_, lean_object* v_inst_4639_){
_start:
{
lean_object* v_res_4640_; 
v_res_4640_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited(v_00_u03b1_4638_, v_inst_4639_);
lean_dec(v_inst_4639_);
return v_res_4640_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync___redArg(lean_object* v_ch_4641_){
_start:
{
lean_inc_ref(v_ch_4641_);
return v_ch_4641_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync___redArg___boxed(lean_object* v_ch_4642_){
_start:
{
lean_object* v_res_4643_; 
v_res_4643_ = l_Std_CloseableChannel_sync___redArg(v_ch_4642_);
lean_dec_ref(v_ch_4642_);
return v_res_4643_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync(lean_object* v_00_u03b1_4644_, lean_object* v_ch_4645_){
_start:
{
lean_inc_ref(v_ch_4645_);
return v_ch_4645_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync___boxed(lean_object* v_00_u03b1_4646_, lean_object* v_ch_4647_){
_start:
{
lean_object* v_res_4648_; 
v_res_4648_ = l_Std_CloseableChannel_sync(v_00_u03b1_4646_, v_ch_4647_);
lean_dec_ref(v_ch_4647_);
return v_res_4648_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new___redArg(lean_object* v_capacity_4649_){
_start:
{
lean_object* v___x_4651_; 
v___x_4651_ = l_Std_CloseableChannel_new___redArg(v_capacity_4649_);
return v___x_4651_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new___redArg___boxed(lean_object* v_capacity_4652_, lean_object* v_a_4653_){
_start:
{
lean_object* v_res_4654_; 
v_res_4654_ = l_Std_CloseableChannel_Sync_new___redArg(v_capacity_4652_);
return v_res_4654_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new(lean_object* v_00_u03b1_4655_, lean_object* v_capacity_4656_){
_start:
{
lean_object* v___x_4658_; 
v___x_4658_ = l_Std_CloseableChannel_new___redArg(v_capacity_4656_);
return v___x_4658_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new___boxed(lean_object* v_00_u03b1_4659_, lean_object* v_capacity_4660_, lean_object* v_a_4661_){
_start:
{
lean_object* v_res_4662_; 
v_res_4662_ = l_Std_CloseableChannel_Sync_new(v_00_u03b1_4659_, v_capacity_4660_);
return v_res_4662_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_trySend___redArg(lean_object* v_ch_4663_, lean_object* v_v_4664_){
_start:
{
uint8_t v___x_4666_; 
v___x_4666_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4663_, v_v_4664_);
return v___x_4666_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_trySend___redArg___boxed(lean_object* v_ch_4667_, lean_object* v_v_4668_, lean_object* v_a_4669_){
_start:
{
uint8_t v_res_4670_; lean_object* v_r_4671_; 
v_res_4670_ = l_Std_CloseableChannel_Sync_trySend___redArg(v_ch_4667_, v_v_4668_);
v_r_4671_ = lean_box(v_res_4670_);
return v_r_4671_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_trySend(lean_object* v_00_u03b1_4672_, lean_object* v_ch_4673_, lean_object* v_v_4674_){
_start:
{
uint8_t v___x_4676_; 
v___x_4676_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4673_, v_v_4674_);
return v___x_4676_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_trySend___boxed(lean_object* v_00_u03b1_4677_, lean_object* v_ch_4678_, lean_object* v_v_4679_, lean_object* v_a_4680_){
_start:
{
uint8_t v_res_4681_; lean_object* v_r_4682_; 
v_res_4681_ = l_Std_CloseableChannel_Sync_trySend(v_00_u03b1_4677_, v_ch_4678_, v_v_4679_);
v_r_4682_ = lean_box(v_res_4681_);
return v_r_4682_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_Sync_send___redArg(lean_object* v_ch_4683_, lean_object* v_v_4684_){
_start:
{
lean_object* v___x_4686_; lean_object* v___x_4687_; 
v___x_4686_ = l_Std_CloseableChannel_send___redArg(v_ch_4683_, v_v_4684_);
v___x_4687_ = lean_io_wait(v___x_4686_);
if (lean_obj_tag(v___x_4687_) == 0)
{
lean_object* v_a_4688_; uint8_t v_tag_4689_; 
v_a_4688_ = lean_ctor_get(v___x_4687_, 0);
lean_inc(v_a_4688_);
lean_dec_ref_known(v___x_4687_, 1);
v_tag_4689_ = 1;
struct lean_results_1 _res = {v_a_4688_, v_tag_4689_};
return _res;
}
else
{
lean_object* v_a_4690_; uint8_t v_tag_4691_; 
v_a_4690_ = lean_ctor_get(v___x_4687_, 0);
lean_inc(v_a_4690_);
lean_dec_ref_known(v___x_4687_, 1);
v_tag_4691_ = 0;
struct lean_results_1 _res = {v_a_4690_, v_tag_4691_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___redArg___boxed(lean_object* v_ch_4692_, lean_object* v_v_4693_, lean_object* v_a_4694_){
_start:
{
lean_object* v_res_4695_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_Sync_send___redArg(v_ch_4692_, v_v_4693_);
v_res_4695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4695_, 0, _res.v0);
}
return v_res_4695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_Sync_send(lean_object* v_00_u03b1_4696_, lean_object* v_ch_4697_, lean_object* v_v_4698_){
_start:
{
return l_Std_CloseableChannel_Sync_send___redArg(v_ch_4697_, v_v_4698_);
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___boxed(lean_object* v_00_u03b1_4702_, lean_object* v_ch_4703_, lean_object* v_v_4704_, lean_object* v_a_4705_){
_start:
{
lean_object* v_res_4706_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_Sync_send(v_00_u03b1_4702_, v_ch_4703_, v_v_4704_);
v_res_4706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4706_, 0, _res.v0);
}
return v_res_4706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_Sync_close___redArg(lean_object* v_ch_4707_){
_start:
{
return l_Std_CloseableChannel_close___redArg(v_ch_4707_);
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close___redArg___boxed(lean_object* v_ch_4711_, lean_object* v_a_4712_){
_start:
{
lean_object* v_res_4713_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_Sync_close___redArg(v_ch_4711_);
v_res_4713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4713_, 0, _res.v0);
}
return v_res_4713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_CloseableChannel_Sync_close(lean_object* v_00_u03b1_4714_, lean_object* v_ch_4715_){
_start:
{
return l_Std_CloseableChannel_close___redArg(v_ch_4715_);
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close___boxed(lean_object* v_00_u03b1_4719_, lean_object* v_ch_4720_, lean_object* v_a_4721_){
_start:
{
lean_object* v_res_4722_; 
{
struct lean_results_1 _res = l_Std_CloseableChannel_Sync_close(v_00_u03b1_4719_, v_ch_4720_);
v_res_4722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4722_, 0, _res.v0);
}
return v_res_4722_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_isClosed___redArg(lean_object* v_ch_4723_){
_start:
{
uint8_t v___x_4725_; 
v___x_4725_ = l_Std_CloseableChannel_isClosed___redArg(v_ch_4723_);
return v___x_4725_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_isClosed___redArg___boxed(lean_object* v_ch_4726_, lean_object* v_a_4727_){
_start:
{
uint8_t v_res_4728_; lean_object* v_r_4729_; 
v_res_4728_ = l_Std_CloseableChannel_Sync_isClosed___redArg(v_ch_4726_);
v_r_4729_ = lean_box(v_res_4728_);
return v_r_4729_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_isClosed(lean_object* v_00_u03b1_4730_, lean_object* v_ch_4731_){
_start:
{
uint8_t v___x_4733_; 
v___x_4733_ = l_Std_CloseableChannel_isClosed___redArg(v_ch_4731_);
return v___x_4733_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_isClosed___boxed(lean_object* v_00_u03b1_4734_, lean_object* v_ch_4735_, lean_object* v_a_4736_){
_start:
{
uint8_t v_res_4737_; lean_object* v_r_4738_; 
v_res_4737_ = l_Std_CloseableChannel_Sync_isClosed(v_00_u03b1_4734_, v_ch_4735_);
v_r_4738_ = lean_box(v_res_4737_);
return v_r_4738_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv___redArg(lean_object* v_ch_4739_){
_start:
{
lean_object* v___x_4741_; 
v___x_4741_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4739_);
return v___x_4741_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv___redArg___boxed(lean_object* v_ch_4742_, lean_object* v_a_4743_){
_start:
{
lean_object* v_res_4744_; 
v_res_4744_ = l_Std_CloseableChannel_Sync_tryRecv___redArg(v_ch_4742_);
return v_res_4744_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv(lean_object* v_00_u03b1_4745_, lean_object* v_ch_4746_){
_start:
{
lean_object* v___x_4748_; 
v___x_4748_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4746_);
return v___x_4748_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv___boxed(lean_object* v_00_u03b1_4749_, lean_object* v_ch_4750_, lean_object* v_a_4751_){
_start:
{
lean_object* v_res_4752_; 
v_res_4752_ = l_Std_CloseableChannel_Sync_tryRecv(v_00_u03b1_4749_, v_ch_4750_);
return v_res_4752_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv___redArg(lean_object* v_ch_4753_){
_start:
{
lean_object* v___x_4755_; lean_object* v___x_4756_; 
v___x_4755_ = l_Std_CloseableChannel_recv___redArg(v_ch_4753_);
v___x_4756_ = lean_io_wait(v___x_4755_);
return v___x_4756_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv___redArg___boxed(lean_object* v_ch_4757_, lean_object* v_a_4758_){
_start:
{
lean_object* v_res_4759_; 
v_res_4759_ = l_Std_CloseableChannel_Sync_recv___redArg(v_ch_4757_);
return v_res_4759_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv(lean_object* v_00_u03b1_4760_, lean_object* v_ch_4761_){
_start:
{
lean_object* v___x_4763_; 
v___x_4763_ = l_Std_CloseableChannel_Sync_recv___redArg(v_ch_4761_);
return v___x_4763_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv___boxed(lean_object* v_00_u03b1_4764_, lean_object* v_ch_4765_, lean_object* v_a_4766_){
_start:
{
lean_object* v_res_4767_; 
v_res_4767_ = l_Std_CloseableChannel_Sync_recv(v_00_u03b1_4764_, v_ch_4765_);
return v_res_4767_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__1(lean_object* v_toPure_4768_, lean_object* v_b_4769_, lean_object* v_f_4770_, lean_object* v_toBind_4771_, lean_object* v___f_4772_, lean_object* v_____do__lift_4773_){
_start:
{
if (!lean_is_scalar(v_____do__lift_4773_))
{
lean_object* v_val_4775_; lean_object* v___x_4776_; lean_object* v___x_4777_; 
lean_dec(v_toPure_4768_);
v_val_4775_ = lean_ctor_get(v_____do__lift_4773_, 0);
lean_inc(v_val_4775_);
lean_dec_ref_known(v_____do__lift_4773_, 1);
v___x_4776_ = lean_apply_2(v_f_4770_, v_val_4775_, v_b_4769_);
v___x_4777_ = lean_apply_4(v_toBind_4771_, lean_box(0), lean_box(0), v___x_4776_, v___f_4772_);
return v___x_4777_;
}
else
{
lean_object* v___x_4774_; 
lean_dec(v___f_4772_);
lean_dec(v_toBind_4771_);
lean_dec(v_f_4770_);
v___x_4774_ = lean_apply_2(v_toPure_4768_, lean_box(0), v_b_4769_);
return v___x_4774_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(lean_object* v_inst_4778_, lean_object* v_inst_4779_, lean_object* v_ch_4780_, lean_object* v_f_4781_, lean_object* v_b_4782_){
_start:
{
lean_object* v_toApplicative_4783_; lean_object* v_toBind_4784_; lean_object* v_toPure_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___f_4788_; lean_object* v___f_4789_; lean_object* v___x_4790_; 
v_toApplicative_4783_ = lean_ctor_get(v_inst_4778_, 0);
v_toBind_4784_ = lean_ctor_get(v_inst_4778_, 1);
lean_inc_n(v_toBind_4784_, 2);
v_toPure_4785_ = lean_ctor_get(v_toApplicative_4783_, 1);
lean_inc_n(v_toPure_4785_, 2);
lean_inc_ref(v_ch_4780_);
v___x_4786_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_Sync_recv___boxed), 3, 2);
lean_closure_set(v___x_4786_, 0, lean_box(0));
lean_closure_set(v___x_4786_, 1, v_ch_4780_);
lean_inc(v_inst_4779_);
v___x_4787_ = lean_apply_2(v_inst_4779_, lean_box(0), v___x_4786_);
lean_inc(v_f_4781_);
v___f_4788_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_4788_, 0, v_toPure_4785_);
lean_closure_set(v___f_4788_, 1, v_inst_4778_);
lean_closure_set(v___f_4788_, 2, v_inst_4779_);
lean_closure_set(v___f_4788_, 3, v_ch_4780_);
lean_closure_set(v___f_4788_, 4, v_f_4781_);
v___f_4789_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__1), 6, 5);
lean_closure_set(v___f_4789_, 0, v_toPure_4785_);
lean_closure_set(v___f_4789_, 1, v_b_4782_);
lean_closure_set(v___f_4789_, 2, v_f_4781_);
lean_closure_set(v___f_4789_, 3, v_toBind_4784_);
lean_closure_set(v___f_4789_, 4, v___f_4788_);
v___x_4790_ = lean_apply_4(v_toBind_4784_, lean_box(0), lean_box(0), v___x_4787_, v___f_4789_);
return v___x_4790_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__0(lean_object* v_toPure_4791_, lean_object* v_inst_4792_, lean_object* v_inst_4793_, lean_object* v_ch_4794_, lean_object* v_f_4795_, lean_object* v_____do__lift_4796_){
_start:
{
if (lean_ptr_tag(v_____do__lift_4796_) == 0)
{
lean_object* v_a_4797_; lean_object* v___x_4798_; 
lean_dec(v_f_4795_);
lean_dec_ref(v_ch_4794_);
lean_dec(v_inst_4793_);
lean_dec_ref(v_inst_4792_);
v_a_4797_ = lean_ctor_get(v_____do__lift_4796_, 0);
lean_inc(v_a_4797_);
lean_dec_ref_known(v_____do__lift_4796_, 1);
v___x_4798_ = lean_apply_2(v_toPure_4791_, lean_box(0), v_a_4797_);
return v___x_4798_;
}
else
{
lean_object* v_a_4799_; lean_object* v___x_4800_; 
lean_dec(v_toPure_4791_);
v_a_4799_ = lean_ctor_get(v_____do__lift_4796_, 0);
lean_inc(v_a_4799_);
lean_dec_ref_known(v_____do__lift_4796_, 1);
v___x_4800_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4792_, v_inst_4793_, v_ch_4794_, v_f_4795_, v_a_4799_);
return v___x_4800_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn(lean_object* v_m_4801_, lean_object* v_00_u03b1_4802_, lean_object* v_00_u03b2_4803_, lean_object* v_inst_4804_, lean_object* v_inst_4805_, lean_object* v_ch_4806_, lean_object* v_f_4807_, lean_object* v_b_4808_){
_start:
{
lean_object* v___x_4809_; 
v___x_4809_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4804_, v_inst_4805_, v_ch_4806_, v_f_4807_, v_b_4808_);
return v___x_4809_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___private__1___redArg(lean_object* v_inst_4810_, lean_object* v_inst_4811_, lean_object* v_ch_4812_, lean_object* v_b_4813_, lean_object* v_f_4814_){
_start:
{
lean_object* v___x_4815_; 
v___x_4815_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4810_, v_inst_4811_, v_ch_4812_, v_f_4814_, v_b_4813_);
return v___x_4815_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___private__1(lean_object* v_m_4816_, lean_object* v_00_u03b1_4817_, lean_object* v_inst_4818_, lean_object* v_inst_4819_, lean_object* v_00_u03b2_4820_, lean_object* v_ch_4821_, lean_object* v_b_4822_, lean_object* v_f_4823_){
_start:
{
lean_object* v___x_4824_; 
v___x_4824_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4818_, v_inst_4819_, v_ch_4821_, v_f_4823_, v_b_4822_);
return v___x_4824_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object* v_inst_4825_, lean_object* v_inst_4826_, lean_object* v_00_u03b2_4827_, lean_object* v_ch_4828_, lean_object* v_b_4829_, lean_object* v_f_4830_){
_start:
{
lean_object* v___x_4831_; 
v___x_4831_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4825_, v_inst_4826_, v_ch_4828_, v_f_4830_, v_b_4829_);
return v___x_4831_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg(lean_object* v_inst_4832_, lean_object* v_inst_4833_){
_start:
{
lean_object* v___f_4834_; 
v___f_4834_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 6, 2);
lean_closure_set(v___f_4834_, 0, v_inst_4832_);
lean_closure_set(v___f_4834_, 1, v_inst_4833_);
return v___f_4834_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO(lean_object* v_m_4835_, lean_object* v_00_u03b1_4836_, lean_object* v_inst_4837_, lean_object* v_inst_4838_){
_start:
{
lean_object* v___f_4839_; 
v___f_4839_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 6, 2);
lean_closure_set(v___f_4839_, 0, v_inst_4837_);
lean_closure_set(v___f_4839_, 1, v_inst_4838_);
return v___f_4839_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_new___redArg(lean_object* v_capacity_4840_){
_start:
{
lean_object* v___x_4842_; 
v___x_4842_ = l_Std_CloseableChannel_new___redArg(v_capacity_4840_);
return v___x_4842_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_new___redArg___boxed(lean_object* v_capacity_4843_, lean_object* v_a_4844_){
_start:
{
lean_object* v_res_4845_; 
v_res_4845_ = l_Std_Channel_new___redArg(v_capacity_4843_);
return v_res_4845_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_new(lean_object* v_00_u03b1_4846_, lean_object* v_capacity_4847_){
_start:
{
lean_object* v___x_4849_; 
v___x_4849_ = l_Std_CloseableChannel_new___redArg(v_capacity_4847_);
return v___x_4849_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_new___boxed(lean_object* v_00_u03b1_4850_, lean_object* v_capacity_4851_, lean_object* v_a_4852_){
_start:
{
lean_object* v_res_4853_; 
v_res_4853_ = l_Std_Channel_new(v_00_u03b1_4850_, v_capacity_4851_);
return v_res_4853_;
}
}
LEAN_EXPORT uint8_t l_Std_Channel_trySend___redArg(lean_object* v_ch_4854_, lean_object* v_v_4855_){
_start:
{
uint8_t v___x_4857_; 
v___x_4857_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4854_, v_v_4855_);
return v___x_4857_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_trySend___redArg___boxed(lean_object* v_ch_4858_, lean_object* v_v_4859_, lean_object* v_a_4860_){
_start:
{
uint8_t v_res_4861_; lean_object* v_r_4862_; 
v_res_4861_ = l_Std_Channel_trySend___redArg(v_ch_4858_, v_v_4859_);
v_r_4862_ = lean_box(v_res_4861_);
return v_r_4862_;
}
}
LEAN_EXPORT uint8_t l_Std_Channel_trySend(lean_object* v_00_u03b1_4863_, lean_object* v_ch_4864_, lean_object* v_v_4865_){
_start:
{
uint8_t v___x_4867_; 
v___x_4867_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4864_, v_v_4865_);
return v___x_4867_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_trySend___boxed(lean_object* v_00_u03b1_4868_, lean_object* v_ch_4869_, lean_object* v_v_4870_, lean_object* v_a_4871_){
_start:
{
uint8_t v_res_4872_; lean_object* v_r_4873_; 
v_res_4872_ = l_Std_Channel_trySend(v_00_u03b1_4868_, v_ch_4869_, v_v_4870_);
v_r_4873_ = lean_box(v_res_4872_);
return v_r_4873_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___lam__0(lean_object* v_ch_4874_, lean_object* v_v_4875_, lean_object* v_x_4876_){
_start:
{
if (lean_ptr_tag(v_x_4876_) == 0)
{
lean_object* v___x_4878_; 
v___x_4878_ = l_Std_Channel_send___redArg(v_ch_4874_, v_v_4875_);
return v___x_4878_;
}
else
{
lean_object* v___x_4879_; 
lean_dec(v_v_4875_);
lean_dec_ref(v_ch_4874_);
v___x_4879_ = lean_obj_once(&l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0, &l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0_once, _init_l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0);
return v___x_4879_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___lam__0___boxed(lean_object* v_ch_4880_, lean_object* v_v_4881_, lean_object* v_x_4882_, lean_object* v___y_4883_){
_start:
{
lean_object* v_res_4884_; 
v_res_4884_ = l_Std_Channel_send___redArg___lam__0(v_ch_4880_, v_v_4881_, v_x_4882_);
lean_dec_ref(v_x_4882_);
return v_res_4884_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg(lean_object* v_ch_4885_, lean_object* v_v_4886_){
_start:
{
lean_object* v___f_4888_; lean_object* v___x_4889_; lean_object* v___x_4890_; uint8_t v___x_4891_; lean_object* v___x_4892_; 
lean_inc(v_v_4886_);
lean_inc_ref(v_ch_4885_);
v___f_4888_ = lean_alloc_closure((void*)(l_Std_Channel_send___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4888_, 0, v_ch_4885_);
lean_closure_set(v___f_4888_, 1, v_v_4886_);
v___x_4889_ = l_Std_CloseableChannel_send___redArg(v_ch_4885_, v_v_4886_);
v___x_4890_ = lean_unsigned_to_nat(0u);
v___x_4891_ = 1;
v___x_4892_ = lean_io_bind_task(v___x_4889_, v___f_4888_, v___x_4890_, v___x_4891_);
return v___x_4892_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___boxed(lean_object* v_ch_4893_, lean_object* v_v_4894_, lean_object* v_a_4895_){
_start:
{
lean_object* v_res_4896_; 
v_res_4896_ = l_Std_Channel_send___redArg(v_ch_4893_, v_v_4894_);
return v_res_4896_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send(lean_object* v_00_u03b1_4897_, lean_object* v_ch_4898_, lean_object* v_v_4899_){
_start:
{
lean_object* v___x_4901_; 
v___x_4901_ = l_Std_Channel_send___redArg(v_ch_4898_, v_v_4899_);
return v___x_4901_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___boxed(lean_object* v_00_u03b1_4902_, lean_object* v_ch_4903_, lean_object* v_v_4904_, lean_object* v_a_4905_){
_start:
{
lean_object* v_res_4906_; 
v_res_4906_ = l_Std_Channel_send(v_00_u03b1_4902_, v_ch_4903_, v_v_4904_);
return v_res_4906_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___redArg(lean_object* v_ch_4907_){
_start:
{
lean_object* v___x_4909_; 
v___x_4909_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4907_);
return v___x_4909_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___redArg___boxed(lean_object* v_ch_4910_, lean_object* v_a_4911_){
_start:
{
lean_object* v_res_4912_; 
v_res_4912_ = l_Std_Channel_tryRecv___redArg(v_ch_4910_);
return v_res_4912_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv(lean_object* v_00_u03b1_4913_, lean_object* v_ch_4914_){
_start:
{
lean_object* v___x_4916_; 
v___x_4916_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4914_);
return v___x_4916_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___boxed(lean_object* v_00_u03b1_4917_, lean_object* v_ch_4918_, lean_object* v_a_4919_){
_start:
{
lean_object* v_res_4920_; 
v_res_4920_ = l_Std_Channel_tryRecv(v_00_u03b1_4917_, v_ch_4918_);
return v_res_4920_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___lam__0___boxed(lean_object* v_ch_4921_, lean_object* v_x_4922_, lean_object* v___y_4923_){
_start:
{
lean_object* v_res_4924_; 
v_res_4924_ = l_Std_Channel_recv___redArg___lam__0(v_ch_4921_, v_x_4922_);
return v_res_4924_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg(lean_object* v_ch_4925_){
_start:
{
lean_object* v___f_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; uint8_t v___x_4930_; lean_object* v___x_4931_; 
lean_inc_ref(v_ch_4925_);
v___f_4927_ = lean_alloc_closure((void*)(l_Std_Channel_recv___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4927_, 0, v_ch_4925_);
v___x_4928_ = l_Std_CloseableChannel_recv___redArg(v_ch_4925_);
v___x_4929_ = lean_unsigned_to_nat(0u);
v___x_4930_ = 1;
v___x_4931_ = lean_io_bind_task(v___x_4928_, v___f_4927_, v___x_4929_, v___x_4930_);
return v___x_4931_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___lam__0(lean_object* v_ch_4932_, lean_object* v_x_4933_){
_start:
{
if (!lean_is_scalar(v_x_4933_))
{
lean_object* v_val_4936_; lean_object* v___x_4937_; 
lean_dec_ref(v_ch_4932_);
v_val_4936_ = lean_ctor_get(v_x_4933_, 0);
lean_inc(v_val_4936_);
lean_dec_ref_known(v_x_4933_, 1);
v___x_4937_ = lean_task_pure(v_val_4936_);
return v___x_4937_;
}
else
{
lean_object* v___x_4935_; 
v___x_4935_ = l_Std_Channel_recv___redArg(v_ch_4932_);
return v___x_4935_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___boxed(lean_object* v_ch_4938_, lean_object* v_a_4939_){
_start:
{
lean_object* v_res_4940_; 
v_res_4940_ = l_Std_Channel_recv___redArg(v_ch_4938_);
return v_res_4940_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv(lean_object* v_00_u03b1_4941_, lean_object* v_inst_4942_, lean_object* v_ch_4943_){
_start:
{
lean_object* v___x_4945_; 
v___x_4945_ = l_Std_Channel_recv___redArg(v_ch_4943_);
return v___x_4945_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___boxed(lean_object* v_00_u03b1_4946_, lean_object* v_inst_4947_, lean_object* v_ch_4948_, lean_object* v_a_4949_){
_start:
{
lean_object* v_res_4950_; 
v_res_4950_ = l_Std_Channel_recv(v_00_u03b1_4946_, v_inst_4947_, v_ch_4948_);
lean_dec(v_inst_4947_);
return v_res_4950_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__0(lean_object* v_ch_4951_){
_start:
{
lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; 
v___x_4953_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4951_);
v___x_4954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4954_, 0, v___x_4953_);
v___x_4955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4955_, 0, v___x_4954_);
return v___x_4955_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__0___boxed(lean_object* v_ch_4956_, lean_object* v___y_4957_){
_start:
{
lean_object* v_res_4958_; 
v_res_4958_ = l_Std_Channel_recvSelector___redArg___lam__0(v_ch_4956_);
return v_res_4958_;
}
}
static lean_object* _init_l_Std_Channel_recvSelector___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; lean_object* v___x_4967_; 
v___x_4962_ = ((lean_object*)(l_Std_Channel_recvSelector___redArg___lam__1___closed__2));
v___x_4963_ = lean_unsigned_to_nat(14u);
v___x_4964_ = lean_unsigned_to_nat(22u);
v___x_4965_ = ((lean_object*)(l_Std_Channel_recvSelector___redArg___lam__1___closed__1));
v___x_4966_ = ((lean_object*)(l_Std_Channel_recvSelector___redArg___lam__1___closed__0));
v___x_4967_ = l_mkPanicMessageWithDecl(v___x_4966_, v___x_4965_, v___x_4964_, v___x_4963_, v___x_4962_);
return v___x_4967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Channel_recvSelector___redArg___lam__1(lean_object* v_promise_4968_, lean_object* v_inst_4969_, lean_object* v_x_4970_){
_start:
{
lean_object* v___y_4973_; lean_object* v___y_4977_; 
if (!lean_is_scalar(v_x_4970_))
{
lean_object* v_val_4981_; 
v_val_4981_ = lean_ctor_get(v_x_4970_, 0);
lean_inc(v_val_4981_);
lean_dec_ref_known(v_x_4970_, 1);
if (lean_obj_tag(v_val_4981_) == 0)
{
lean_object* v_a_4982_; lean_object* v___x_4984_; uint8_t v_isShared_4985_; uint8_t v_isSharedCheck_4989_; 
v_a_4982_ = lean_ctor_get(v_val_4981_, 0);
v_isSharedCheck_4989_ = !lean_is_exclusive(v_val_4981_);
if (v_isSharedCheck_4989_ == 0)
{
v___x_4984_ = v_val_4981_;
v_isShared_4985_ = v_isSharedCheck_4989_;
goto v_resetjp_4983_;
}
else
{
lean_inc(v_a_4982_);
lean_dec(v_val_4981_);
v___x_4984_ = lean_box(0);
v_isShared_4985_ = v_isSharedCheck_4989_;
goto v_resetjp_4983_;
}
v_resetjp_4983_:
{
lean_object* v___x_4987_; 
if (v_isShared_4985_ == 0)
{
v___x_4987_ = v___x_4984_;
goto v_reusejp_4986_;
}
else
{
lean_object* v_reuseFailAlloc_4988_; 
v_reuseFailAlloc_4988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4988_, 0, v_a_4982_);
v___x_4987_ = v_reuseFailAlloc_4988_;
goto v_reusejp_4986_;
}
v_reusejp_4986_:
{
v___y_4973_ = v___x_4987_;
goto v___jp_4972_;
}
}
}
else
{
lean_object* v_a_4990_; 
v_a_4990_ = lean_ctor_get(v_val_4981_, 0);
lean_inc(v_a_4990_);
lean_dec_ref_known(v_val_4981_, 1);
if (!lean_is_scalar(v_a_4990_))
{
lean_object* v_val_4993_; 
v_val_4993_ = lean_ctor_get(v_a_4990_, 0);
lean_inc(v_val_4993_);
lean_dec_ref_known(v_a_4990_, 1);
v___y_4977_ = v_val_4993_;
goto v___jp_4976_;
}
else
{
lean_object* v___x_4991_; lean_object* v___x_4992_; 
v___x_4991_ = lean_obj_once(&l_Std_Channel_recvSelector___redArg___lam__1___closed__3, &l_Std_Channel_recvSelector___redArg___lam__1___closed__3_once, _init_l_Std_Channel_recvSelector___redArg___lam__1___closed__3);
v___x_4992_ = l_panic___redArg(v_inst_4969_, v___x_4991_);
v___y_4977_ = v___x_4992_;
goto v___jp_4976_;
}
}
}
else
{
lean_object* v___x_4979_; uint8_t v_tag_4980_; 
v___x_4979_ = lean_box(0);
v_tag_4980_ = 0;
struct lean_results_1 _res = {v___x_4979_, v_tag_4980_};
return _res;
}
v___jp_4972_:
{
lean_object* v___x_4974_; uint8_t v_tag_4975_; 
v___x_4974_ = lean_io_promise_resolve(v___y_4973_, v_promise_4968_);
v_tag_4975_ = 0;
struct lean_results_1 _res = {v___x_4974_, v_tag_4975_};
return _res;
}
v___jp_4976_:
{
lean_object* v___x_4978_; 
v___x_4978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4978_, 0, v___y_4977_);
v___y_4973_ = v___x_4978_;
goto v___jp_4972_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__1___boxed(lean_object* v_promise_4994_, lean_object* v_inst_4995_, lean_object* v_x_4996_, lean_object* v___y_4997_){
_start:
{
lean_object* v_res_4998_; 
{
struct lean_results_1 _res = l_Std_Channel_recvSelector___redArg___lam__1(v_promise_4994_, v_inst_4995_, v_x_4996_);
v_res_4998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4998_, 0, _res.v0);
}
lean_dec(v_inst_4995_);
lean_dec(v_promise_4994_);
return v_res_4998_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__2(lean_object* v_a_4999_, lean_object* v___f_5000_, lean_object* v_x_5001_){
_start:
{
lean_object* v_val_5004_; 
if (lean_ptr_tag(v_x_5001_) == 0)
{
lean_object* v___x_5006_; 
lean_dec_ref(v___f_5000_);
v___x_5006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5006_, 0, v_x_5001_);
return v___x_5006_;
}
else
{
lean_object* v___x_5008_; uint8_t v_isShared_5009_; uint8_t v_isSharedCheck_5021_; 
v_isSharedCheck_5021_ = !lean_is_exclusive(v_x_5001_);
if (v_isSharedCheck_5021_ == 0)
{
lean_object* v_unused_5022_; 
v_unused_5022_ = lean_ctor_get(v_x_5001_, 0);
lean_dec(v_unused_5022_);
v___x_5008_ = v_x_5001_;
v_isShared_5009_ = v_isSharedCheck_5021_;
goto v_resetjp_5007_;
}
else
{
lean_dec(v_x_5001_);
v___x_5008_ = lean_box(0);
v_isShared_5009_ = v_isSharedCheck_5021_;
goto v_resetjp_5007_;
}
v_resetjp_5007_:
{
lean_object* v___x_5010_; lean_object* v___x_5011_; uint8_t v___x_5012_; lean_object* v___y_5013_; uint8_t v___y_5014_; 
v___x_5010_ = lean_io_promise_result_opt(v_a_4999_);
v___x_5011_ = lean_unsigned_to_nat(0u);
v___x_5012_ = 1;
{
struct lean_results_1 _res = l_EIO_chainTask___redArg(v___x_5010_, v___f_5000_, v___x_5011_, v___x_5012_);
v___y_5013_ = _res.v0;
v___y_5014_ = _res.v1;
}
if (v___y_5014_ == 0)
{
lean_object* v___x_5016_; 
if (v_isShared_5009_ == 0)
{
lean_ctor_set(v___x_5008_, 0, v___y_5013_);
v___x_5016_ = v___x_5008_;
goto v_reusejp_5015_;
}
else
{
lean_object* v_reuseFailAlloc_5017_; 
v_reuseFailAlloc_5017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5017_, 0, v___y_5013_);
v___x_5016_ = v_reuseFailAlloc_5017_;
goto v_reusejp_5015_;
}
v_reusejp_5015_:
{
v_val_5004_ = v___x_5016_;
goto v___jp_5003_;
}
}
else
{
lean_object* v___x_5019_; 
if (v_isShared_5009_ == 0)
{
lean_ctor_set_tag(v___x_5008_, 0);
lean_ctor_set(v___x_5008_, 0, v___y_5013_);
v___x_5019_ = v___x_5008_;
goto v_reusejp_5018_;
}
else
{
lean_object* v_reuseFailAlloc_5020_; 
v_reuseFailAlloc_5020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5020_, 0, v___y_5013_);
v___x_5019_ = v_reuseFailAlloc_5020_;
goto v_reusejp_5018_;
}
v_reusejp_5018_:
{
v_val_5004_ = v___x_5019_;
goto v___jp_5003_;
}
}
}
}
v___jp_5003_:
{
lean_object* v___x_5005_; 
v___x_5005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5005_, 0, v_val_5004_);
return v___x_5005_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__2___boxed(lean_object* v_a_5023_, lean_object* v___f_5024_, lean_object* v_x_5025_, lean_object* v___y_5026_){
_start:
{
lean_object* v_res_5027_; 
v_res_5027_ = l_Std_Channel_recvSelector___redArg___lam__2(v_a_5023_, v___f_5024_, v_x_5025_);
lean_dec(v_a_5023_);
return v_res_5027_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__3(lean_object* v___f_5028_, lean_object* v_finished_5029_, lean_object* v_registerFn_5030_, lean_object* v_x_5031_){
_start:
{
if (lean_ptr_tag(v_x_5031_) == 0)
{
lean_object* v_a_5033_; lean_object* v___x_5035_; uint8_t v_isShared_5036_; uint8_t v_isSharedCheck_5041_; 
lean_dec_ref(v_registerFn_5030_);
lean_dec(v_finished_5029_);
lean_dec_ref(v___f_5028_);
v_a_5033_ = lean_ctor_get(v_x_5031_, 0);
v_isSharedCheck_5041_ = !lean_is_exclusive(v_x_5031_);
if (v_isSharedCheck_5041_ == 0)
{
v___x_5035_ = v_x_5031_;
v_isShared_5036_ = v_isSharedCheck_5041_;
goto v_resetjp_5034_;
}
else
{
lean_inc(v_a_5033_);
lean_dec(v_x_5031_);
v___x_5035_ = lean_box(0);
v_isShared_5036_ = v_isSharedCheck_5041_;
goto v_resetjp_5034_;
}
v_resetjp_5034_:
{
lean_object* v___x_5038_; 
if (v_isShared_5036_ == 0)
{
v___x_5038_ = v___x_5035_;
goto v_reusejp_5037_;
}
else
{
lean_object* v_reuseFailAlloc_5040_; 
v_reuseFailAlloc_5040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5040_, 0, v_a_5033_);
v___x_5038_ = v_reuseFailAlloc_5040_;
goto v_reusejp_5037_;
}
v_reusejp_5037_:
{
lean_object* v___x_5039_; 
v___x_5039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5039_, 0, v___x_5038_);
return v___x_5039_;
}
}
}
else
{
lean_object* v_a_5042_; lean_object* v___f_5043_; lean_object* v___x_5044_; lean_object* v___x_5045_; uint8_t v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; 
v_a_5042_ = lean_ctor_get(v_x_5031_, 0);
lean_inc_n(v_a_5042_, 2);
lean_dec_ref_known(v_x_5031_, 1);
v___f_5043_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_5043_, 0, v_a_5042_);
lean_closure_set(v___f_5043_, 1, v___f_5028_);
v___x_5044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5044_, 0, v_finished_5029_);
lean_ctor_set(v___x_5044_, 1, v_a_5042_);
v___x_5045_ = lean_unsigned_to_nat(0u);
v___x_5046_ = 0;
v___x_5047_ = lean_apply_2(v_registerFn_5030_, v___x_5044_, lean_box(0));
v___x_5048_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5045_, v___x_5046_, v___x_5047_, v___f_5043_);
return v___x_5048_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__3___boxed(lean_object* v___f_5049_, lean_object* v_finished_5050_, lean_object* v_registerFn_5051_, lean_object* v_x_5052_, lean_object* v___y_5053_){
_start:
{
lean_object* v_res_5054_; 
v_res_5054_ = l_Std_Channel_recvSelector___redArg___lam__3(v___f_5049_, v_finished_5050_, v_registerFn_5051_, v_x_5052_);
return v_res_5054_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__4(lean_object* v_inst_5055_, lean_object* v_registerFn_5056_, lean_object* v_waiter_5057_){
_start:
{
lean_object* v_finished_5059_; lean_object* v_promise_5060_; lean_object* v___f_5061_; lean_object* v___f_5062_; lean_object* v___x_5063_; uint8_t v___x_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___x_5068_; 
v_finished_5059_ = lean_ctor_get(v_waiter_5057_, 0);
lean_inc(v_finished_5059_);
v_promise_5060_ = lean_ctor_get(v_waiter_5057_, 1);
lean_inc(v_promise_5060_);
lean_dec_ref(v_waiter_5057_);
v___f_5061_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_5061_, 0, v_promise_5060_);
lean_closure_set(v___f_5061_, 1, v_inst_5055_);
v___f_5062_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_5062_, 0, v___f_5061_);
lean_closure_set(v___f_5062_, 1, v_finished_5059_);
lean_closure_set(v___f_5062_, 2, v_registerFn_5056_);
v___x_5063_ = lean_unsigned_to_nat(0u);
v___x_5064_ = 0;
v___x_5065_ = lean_io_promise_new();
v___x_5066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5066_, 0, v___x_5065_);
v___x_5067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5067_, 0, v___x_5066_);
v___x_5068_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5063_, v___x_5064_, v___x_5067_, v___f_5062_);
return v___x_5068_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__4___boxed(lean_object* v_inst_5069_, lean_object* v_registerFn_5070_, lean_object* v_waiter_5071_, lean_object* v___y_5072_){
_start:
{
lean_object* v_res_5073_; 
v_res_5073_ = l_Std_Channel_recvSelector___redArg___lam__4(v_inst_5069_, v_registerFn_5070_, v_waiter_5071_);
return v_res_5073_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg(lean_object* v_inst_5074_, lean_object* v_ch_5075_){
_start:
{
lean_object* v_sel_5076_; lean_object* v_registerFn_5077_; lean_object* v_unregisterFn_5078_; lean_object* v___x_5080_; uint8_t v_isShared_5081_; uint8_t v_isSharedCheck_5087_; 
lean_inc_ref(v_ch_5075_);
v_sel_5076_ = l_Std_CloseableChannel_recvSelector___redArg(v_ch_5075_);
v_registerFn_5077_ = lean_ctor_get(v_sel_5076_, 1);
v_unregisterFn_5078_ = lean_ctor_get(v_sel_5076_, 2);
v_isSharedCheck_5087_ = !lean_is_exclusive(v_sel_5076_);
if (v_isSharedCheck_5087_ == 0)
{
lean_object* v_unused_5088_; 
v_unused_5088_ = lean_ctor_get(v_sel_5076_, 0);
lean_dec(v_unused_5088_);
v___x_5080_ = v_sel_5076_;
v_isShared_5081_ = v_isSharedCheck_5087_;
goto v_resetjp_5079_;
}
else
{
lean_inc(v_unregisterFn_5078_);
lean_inc(v_registerFn_5077_);
lean_dec(v_sel_5076_);
v___x_5080_ = lean_box(0);
v_isShared_5081_ = v_isSharedCheck_5087_;
goto v_resetjp_5079_;
}
v_resetjp_5079_:
{
lean_object* v___f_5082_; lean_object* v___f_5083_; lean_object* v___x_5085_; 
v___f_5082_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5082_, 0, v_ch_5075_);
v___f_5083_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_5083_, 0, v_inst_5074_);
lean_closure_set(v___f_5083_, 1, v_registerFn_5077_);
if (v_isShared_5081_ == 0)
{
lean_ctor_set(v___x_5080_, 1, v___f_5083_);
lean_ctor_set(v___x_5080_, 0, v___f_5082_);
v___x_5085_ = v___x_5080_;
goto v_reusejp_5084_;
}
else
{
lean_object* v_reuseFailAlloc_5086_; 
v_reuseFailAlloc_5086_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5086_, 0, v___f_5082_);
lean_ctor_set(v_reuseFailAlloc_5086_, 1, v___f_5083_);
lean_ctor_set(v_reuseFailAlloc_5086_, 2, v_unregisterFn_5078_);
v___x_5085_ = v_reuseFailAlloc_5086_;
goto v_reusejp_5084_;
}
v_reusejp_5084_:
{
return v___x_5085_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector(lean_object* v_00_u03b1_5089_, lean_object* v_inst_5090_, lean_object* v_ch_5091_){
_start:
{
lean_object* v___x_5092_; 
v___x_5092_ = l_Std_Channel_recvSelector___redArg(v_inst_5090_, v_ch_5091_);
return v___x_5092_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___lam__0___boxed(lean_object* v_f_5093_, lean_object* v_ch_5094_, lean_object* v_prio_5095_, lean_object* v_v_5096_, lean_object* v___y_5097_){
_start:
{
lean_object* v_res_5098_; 
v_res_5098_ = l_Std_Channel_forAsync___redArg___lam__0(v_f_5093_, v_ch_5094_, v_prio_5095_, v_v_5096_);
return v_res_5098_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg(lean_object* v_f_5099_, lean_object* v_ch_5100_, lean_object* v_prio_5101_){
_start:
{
lean_object* v___f_5103_; lean_object* v___x_5104_; uint8_t v___x_5105_; lean_object* v___x_5106_; 
lean_inc(v_prio_5101_);
lean_inc_ref(v_ch_5100_);
v___f_5103_ = lean_alloc_closure((void*)(l_Std_Channel_forAsync___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_5103_, 0, v_f_5099_);
lean_closure_set(v___f_5103_, 1, v_ch_5100_);
lean_closure_set(v___f_5103_, 2, v_prio_5101_);
v___x_5104_ = l_Std_Channel_recv___redArg(v_ch_5100_);
v___x_5105_ = 0;
v___x_5106_ = lean_io_bind_task(v___x_5104_, v___f_5103_, v_prio_5101_, v___x_5105_);
return v___x_5106_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___lam__0(lean_object* v_f_5107_, lean_object* v_ch_5108_, lean_object* v_prio_5109_, lean_object* v_v_5110_){
_start:
{
lean_object* v___x_5112_; lean_object* v___x_5113_; 
lean_inc_ref(v_f_5107_);
v___x_5112_ = lean_apply_2(v_f_5107_, v_v_5110_, lean_box(0));
v___x_5113_ = l_Std_Channel_forAsync___redArg(v_f_5107_, v_ch_5108_, v_prio_5109_);
return v___x_5113_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___boxed(lean_object* v_f_5114_, lean_object* v_ch_5115_, lean_object* v_prio_5116_, lean_object* v_a_5117_){
_start:
{
lean_object* v_res_5118_; 
v_res_5118_ = l_Std_Channel_forAsync___redArg(v_f_5114_, v_ch_5115_, v_prio_5116_);
return v_res_5118_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync(lean_object* v_00_u03b1_5119_, lean_object* v_inst_5120_, lean_object* v_f_5121_, lean_object* v_ch_5122_, lean_object* v_prio_5123_){
_start:
{
lean_object* v___x_5125_; 
v___x_5125_ = l_Std_Channel_forAsync___redArg(v_f_5121_, v_ch_5122_, v_prio_5123_);
return v___x_5125_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___boxed(lean_object* v_00_u03b1_5126_, lean_object* v_inst_5127_, lean_object* v_f_5128_, lean_object* v_ch_5129_, lean_object* v_prio_5130_, lean_object* v_a_5131_){
_start:
{
lean_object* v_res_5132_; 
v_res_5132_ = l_Std_Channel_forAsync(v_00_u03b1_5126_, v_inst_5127_, v_f_5128_, v_ch_5129_, v_prio_5130_);
lean_dec(v_inst_5127_);
return v_res_5132_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited___redArg___lam__0(lean_object* v_inst_5133_, lean_object* v_channel_5134_){
_start:
{
lean_object* v___x_5135_; 
v___x_5135_ = l_Std_Channel_recvSelector___redArg(v_inst_5133_, v_channel_5134_);
return v___x_5135_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited___redArg(lean_object* v_inst_5136_){
_start:
{
lean_object* v___f_5137_; lean_object* v___f_5138_; lean_object* v___x_5139_; 
v___f_5137_ = lean_alloc_closure((void*)(l_Std_Channel_instAsyncStreamOfInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5137_, 0, v_inst_5136_);
v___f_5138_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__1));
v___x_5139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5139_, 0, v___f_5137_);
lean_ctor_set(v___x_5139_, 1, v___f_5138_);
return v___x_5139_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited(lean_object* v_00_u03b1_5140_, lean_object* v_inst_5141_){
_start:
{
lean_object* v___x_5142_; 
v___x_5142_ = l_Std_Channel_instAsyncStreamOfInhabited___redArg(v_inst_5141_);
return v___x_5142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__0(lean_object* v_a_5143_){
_start:
{
uint8_t v_tag_5144_; 
v_tag_5144_ = 1;
struct lean_results_1 _res = {v_a_5143_, v_tag_5144_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__0___boxed(lean_object* v_a_5145_){
_start:
{
lean_object* v_res_5146_; 
{
struct lean_results_1 _res = l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__0(v_a_5145_);
v_res_5146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5146_, 0, _res.v0);
}
return v_res_5146_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1(lean_object* v___f_5147_, lean_object* v_x_5148_){
_start:
{
if (lean_ptr_tag(v_x_5148_) == 0)
{
lean_object* v_a_5150_; lean_object* v___x_5152_; uint8_t v_isShared_5153_; uint8_t v_isSharedCheck_5158_; 
lean_dec_ref(v___f_5147_);
v_a_5150_ = lean_ctor_get(v_x_5148_, 0);
v_isSharedCheck_5158_ = !lean_is_exclusive(v_x_5148_);
if (v_isSharedCheck_5158_ == 0)
{
v___x_5152_ = v_x_5148_;
v_isShared_5153_ = v_isSharedCheck_5158_;
goto v_resetjp_5151_;
}
else
{
lean_inc(v_a_5150_);
lean_dec(v_x_5148_);
v___x_5152_ = lean_box(0);
v_isShared_5153_ = v_isSharedCheck_5158_;
goto v_resetjp_5151_;
}
v_resetjp_5151_:
{
lean_object* v___x_5155_; 
if (v_isShared_5153_ == 0)
{
v___x_5155_ = v___x_5152_;
goto v_reusejp_5154_;
}
else
{
lean_object* v_reuseFailAlloc_5157_; 
v_reuseFailAlloc_5157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5157_, 0, v_a_5150_);
v___x_5155_ = v_reuseFailAlloc_5157_;
goto v_reusejp_5154_;
}
v_reusejp_5154_:
{
lean_object* v___x_5156_; 
v___x_5156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5156_, 0, v___x_5155_);
return v___x_5156_;
}
}
}
else
{
lean_object* v_a_5159_; 
v_a_5159_ = lean_ctor_get(v_x_5148_, 0);
lean_inc(v_a_5159_);
lean_dec_ref_known(v_x_5148_, 1);
if (lean_obj_tag(v_a_5159_) == 0)
{
lean_object* v_a_5160_; lean_object* v___x_5162_; uint8_t v_isShared_5163_; uint8_t v_isSharedCheck_5168_; 
lean_dec_ref(v___f_5147_);
v_a_5160_ = lean_ctor_get(v_a_5159_, 0);
v_isSharedCheck_5168_ = !lean_is_exclusive(v_a_5159_);
if (v_isSharedCheck_5168_ == 0)
{
v___x_5162_ = v_a_5159_;
v_isShared_5163_ = v_isSharedCheck_5168_;
goto v_resetjp_5161_;
}
else
{
lean_inc(v_a_5160_);
lean_dec(v_a_5159_);
v___x_5162_ = lean_box(0);
v_isShared_5163_ = v_isSharedCheck_5168_;
goto v_resetjp_5161_;
}
v_resetjp_5161_:
{
lean_object* v___x_5165_; 
if (v_isShared_5163_ == 0)
{
v___x_5165_ = v___x_5162_;
goto v_reusejp_5164_;
}
else
{
lean_object* v_reuseFailAlloc_5167_; 
v_reuseFailAlloc_5167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5167_, 0, v_a_5160_);
v___x_5165_ = v_reuseFailAlloc_5167_;
goto v_reusejp_5164_;
}
v_reusejp_5164_:
{
lean_object* v___x_5166_; 
v___x_5166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5166_, 0, v___x_5165_);
return v___x_5166_;
}
}
}
else
{
lean_object* v_a_5169_; lean_object* v___x_5170_; uint8_t v___x_5171_; lean_object* v___x_5172_; lean_object* v___x_5173_; 
v_a_5169_ = lean_ctor_get(v_a_5159_, 0);
lean_inc(v_a_5169_);
lean_dec_ref_known(v_a_5159_, 1);
v___x_5170_ = lean_unsigned_to_nat(0u);
v___x_5171_ = 1;
v___x_5172_ = lean_task_map(v___f_5147_, v_a_5169_, v___x_5170_, v___x_5171_);
v___x_5173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5173_, 0, v___x_5172_);
return v___x_5173_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1___boxed(lean_object* v___f_5174_, lean_object* v_x_5175_, lean_object* v___y_5176_){
_start:
{
lean_object* v_res_5177_; 
v_res_5177_ = l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1(v___f_5174_, v_x_5175_);
return v_res_5177_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2(lean_object* v___f_5178_, lean_object* v_receiver_5179_){
_start:
{
lean_object* v___x_5181_; uint8_t v___x_5182_; lean_object* v___x_5183_; lean_object* v___x_5184_; lean_object* v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5187_; 
v___x_5181_ = lean_unsigned_to_nat(0u);
v___x_5182_ = 0;
v___x_5183_ = l_Std_Channel_recv___redArg(v_receiver_5179_);
v___x_5184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5184_, 0, v___x_5183_);
v___x_5185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5185_, 0, v___x_5184_);
v___x_5186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5186_, 0, v___x_5185_);
v___x_5187_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5181_, v___x_5182_, v___x_5186_, v___f_5178_);
return v___x_5187_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2___boxed(lean_object* v___f_5188_, lean_object* v_receiver_5189_, lean_object* v___y_5190_){
_start:
{
lean_object* v_res_5191_; 
v_res_5191_ = l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2(v___f_5188_, v_receiver_5189_);
return v_res_5191_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg(){
_start:
{
lean_object* v___f_5198_; 
v___f_5198_ = ((lean_object*)(l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__2));
return v___f_5198_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___boxed(lean_object* v___dummy_5199_){
_start:
{
lean_object* v_res_5200_; 
v_res_5200_ = l_Std_Channel_instAsyncReadOfInhabited___redArg();
return v_res_5200_;
}
}
static lean_object* _init_l_Std_Channel_instAsyncReadOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5201_; 
v___x_5201_ = l_Std_Channel_instAsyncReadOfInhabited___redArg();
return v___x_5201_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited(lean_object* v_00_u03b1_5202_, lean_object* v_inst_5203_){
_start:
{
lean_object* v___x_5204_; 
v___x_5204_ = lean_obj_once(&l_Std_Channel_instAsyncReadOfInhabited___closed__0, &l_Std_Channel_instAsyncReadOfInhabited___closed__0_once, _init_l_Std_Channel_instAsyncReadOfInhabited___closed__0);
return v___x_5204_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___boxed(lean_object* v_00_u03b1_5205_, lean_object* v_inst_5206_){
_start:
{
lean_object* v_res_5207_; 
v_res_5207_ = l_Std_Channel_instAsyncReadOfInhabited(v_00_u03b1_5205_, v_inst_5206_);
lean_dec(v_inst_5206_);
return v_res_5207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__0(lean_object* v_a_5208_){
_start:
{
uint8_t v_tag_5209_; 
v_tag_5209_ = 1;
struct lean_results_1 _res = {v_a_5208_, v_tag_5209_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__0___boxed(lean_object* v_a_5210_){
_start:
{
lean_object* v_res_5211_; 
{
struct lean_results_1 _res = l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__0(v_a_5210_);
v_res_5211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5211_, 0, _res.v0);
}
return v_res_5211_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1(lean_object* v___f_5212_, lean_object* v_x_5213_){
_start:
{
if (lean_ptr_tag(v_x_5213_) == 0)
{
lean_object* v_a_5215_; lean_object* v___x_5217_; uint8_t v_isShared_5218_; uint8_t v_isSharedCheck_5223_; 
lean_dec_ref(v___f_5212_);
v_a_5215_ = lean_ctor_get(v_x_5213_, 0);
v_isSharedCheck_5223_ = !lean_is_exclusive(v_x_5213_);
if (v_isSharedCheck_5223_ == 0)
{
v___x_5217_ = v_x_5213_;
v_isShared_5218_ = v_isSharedCheck_5223_;
goto v_resetjp_5216_;
}
else
{
lean_inc(v_a_5215_);
lean_dec(v_x_5213_);
v___x_5217_ = lean_box(0);
v_isShared_5218_ = v_isSharedCheck_5223_;
goto v_resetjp_5216_;
}
v_resetjp_5216_:
{
lean_object* v___x_5220_; 
if (v_isShared_5218_ == 0)
{
v___x_5220_ = v___x_5217_;
goto v_reusejp_5219_;
}
else
{
lean_object* v_reuseFailAlloc_5222_; 
v_reuseFailAlloc_5222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5222_, 0, v_a_5215_);
v___x_5220_ = v_reuseFailAlloc_5222_;
goto v_reusejp_5219_;
}
v_reusejp_5219_:
{
lean_object* v___x_5221_; 
v___x_5221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5221_, 0, v___x_5220_);
return v___x_5221_;
}
}
}
else
{
lean_object* v_a_5224_; lean_object* v___x_5225_; uint8_t v___x_5226_; lean_object* v___x_5227_; lean_object* v___x_5228_; 
v_a_5224_ = lean_ctor_get(v_x_5213_, 0);
lean_inc(v_a_5224_);
lean_dec_ref_known(v_x_5213_, 1);
v___x_5225_ = lean_unsigned_to_nat(0u);
v___x_5226_ = 1;
v___x_5227_ = lean_task_map(v___f_5212_, v_a_5224_, v___x_5225_, v___x_5226_);
v___x_5228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5228_, 0, v___x_5227_);
return v___x_5228_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object* v___f_5229_, lean_object* v_x_5230_, lean_object* v___y_5231_){
_start:
{
lean_object* v_res_5232_; 
v_res_5232_ = l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1(v___f_5229_, v_x_5230_);
return v_res_5232_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2(lean_object* v___f_5233_, lean_object* v_receiver_5234_, lean_object* v_x_5235_){
_start:
{
lean_object* v___x_5237_; uint8_t v___x_5238_; lean_object* v___x_5239_; lean_object* v___x_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; 
v___x_5237_ = lean_unsigned_to_nat(0u);
v___x_5238_ = 0;
v___x_5239_ = l_Std_Channel_send___redArg(v_receiver_5234_, v_x_5235_);
v___x_5240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5240_, 0, v___x_5239_);
v___x_5241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5241_, 0, v___x_5240_);
v___x_5242_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5237_, v___x_5238_, v___x_5241_, v___f_5233_);
return v___x_5242_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object* v___f_5243_, lean_object* v_receiver_5244_, lean_object* v_x_5245_, lean_object* v___y_5246_){
_start:
{
lean_object* v_res_5247_; 
v_res_5247_ = l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2(v___f_5243_, v_receiver_5244_, v_x_5245_);
return v_res_5247_;
}
}
static lean_object* _init_l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3(void){
_start:
{
lean_object* v___x_5253_; lean_object* v___f_5254_; lean_object* v___f_5255_; 
v___x_5253_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3);
v___f_5254_ = ((lean_object*)(l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__2));
v___f_5255_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4___boxed), 5, 2);
lean_closure_set(v___f_5255_, 0, v___f_5254_);
lean_closure_set(v___f_5255_, 1, v___x_5253_);
return v___f_5255_;
}
}
static lean_object* _init_l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4(void){
_start:
{
lean_object* v___f_5256_; lean_object* v___f_5257_; lean_object* v___f_5258_; lean_object* v___x_5259_; 
v___f_5256_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__2));
v___f_5257_ = lean_obj_once(&l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3, &l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3_once, _init_l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3);
v___f_5258_ = ((lean_object*)(l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__2));
v___x_5259_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5259_, 0, v___f_5258_);
lean_ctor_set(v___x_5259_, 1, v___f_5257_);
lean_ctor_set(v___x_5259_, 2, v___f_5256_);
return v___x_5259_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg(){
_start:
{
lean_object* v___x_5261_; 
v___x_5261_ = lean_obj_once(&l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4, &l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4_once, _init_l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4);
return v___x_5261_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___boxed(lean_object* v___dummy_5262_){
_start:
{
lean_object* v_res_5263_; 
v_res_5263_ = l_Std_Channel_instAsyncWriteOfInhabited___redArg();
return v_res_5263_;
}
}
static lean_object* _init_l_Std_Channel_instAsyncWriteOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5264_; 
v___x_5264_ = l_Std_Channel_instAsyncWriteOfInhabited___redArg();
return v___x_5264_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited(lean_object* v_00_u03b1_5265_, lean_object* v_inst_5266_){
_start:
{
lean_object* v___x_5267_; 
v___x_5267_ = lean_obj_once(&l_Std_Channel_instAsyncWriteOfInhabited___closed__0, &l_Std_Channel_instAsyncWriteOfInhabited___closed__0_once, _init_l_Std_Channel_instAsyncWriteOfInhabited___closed__0);
return v___x_5267_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___boxed(lean_object* v_00_u03b1_5268_, lean_object* v_inst_5269_){
_start:
{
lean_object* v_res_5270_; 
v_res_5270_ = l_Std_Channel_instAsyncWriteOfInhabited(v_00_u03b1_5268_, v_inst_5269_);
lean_dec(v_inst_5269_);
return v_res_5270_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_sync___redArg(lean_object* v_ch_5271_){
_start:
{
lean_inc_ref(v_ch_5271_);
return v_ch_5271_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_sync___redArg___boxed(lean_object* v_ch_5272_){
_start:
{
lean_object* v_res_5273_; 
v_res_5273_ = l_Std_Channel_sync___redArg(v_ch_5272_);
lean_dec_ref(v_ch_5272_);
return v_res_5273_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_sync(lean_object* v_00_u03b1_5274_, lean_object* v_ch_5275_){
_start:
{
lean_inc_ref(v_ch_5275_);
return v_ch_5275_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_sync___boxed(lean_object* v_00_u03b1_5276_, lean_object* v_ch_5277_){
_start:
{
lean_object* v_res_5278_; 
v_res_5278_ = l_Std_Channel_sync(v_00_u03b1_5276_, v_ch_5277_);
lean_dec_ref(v_ch_5277_);
return v_res_5278_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new___redArg(lean_object* v_capacity_5279_){
_start:
{
lean_object* v___x_5281_; 
v___x_5281_ = l_Std_CloseableChannel_new___redArg(v_capacity_5279_);
return v___x_5281_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new___redArg___boxed(lean_object* v_capacity_5282_, lean_object* v_a_5283_){
_start:
{
lean_object* v_res_5284_; 
v_res_5284_ = l_Std_Channel_Sync_new___redArg(v_capacity_5282_);
return v_res_5284_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new(lean_object* v_00_u03b1_5285_, lean_object* v_capacity_5286_){
_start:
{
lean_object* v___x_5288_; 
v___x_5288_ = l_Std_CloseableChannel_new___redArg(v_capacity_5286_);
return v___x_5288_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new___boxed(lean_object* v_00_u03b1_5289_, lean_object* v_capacity_5290_, lean_object* v_a_5291_){
_start:
{
lean_object* v_res_5292_; 
v_res_5292_ = l_Std_Channel_Sync_new(v_00_u03b1_5289_, v_capacity_5290_);
return v_res_5292_;
}
}
LEAN_EXPORT uint8_t l_Std_Channel_Sync_trySend___redArg(lean_object* v_ch_5293_, lean_object* v_v_5294_){
_start:
{
uint8_t v___x_5296_; 
v___x_5296_ = l_Std_CloseableChannel_trySend___redArg(v_ch_5293_, v_v_5294_);
return v___x_5296_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_trySend___redArg___boxed(lean_object* v_ch_5297_, lean_object* v_v_5298_, lean_object* v_a_5299_){
_start:
{
uint8_t v_res_5300_; lean_object* v_r_5301_; 
v_res_5300_ = l_Std_Channel_Sync_trySend___redArg(v_ch_5297_, v_v_5298_);
v_r_5301_ = lean_box(v_res_5300_);
return v_r_5301_;
}
}
LEAN_EXPORT uint8_t l_Std_Channel_Sync_trySend(lean_object* v_00_u03b1_5302_, lean_object* v_ch_5303_, lean_object* v_v_5304_){
_start:
{
uint8_t v___x_5306_; 
v___x_5306_ = l_Std_CloseableChannel_trySend___redArg(v_ch_5303_, v_v_5304_);
return v___x_5306_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_trySend___boxed(lean_object* v_00_u03b1_5307_, lean_object* v_ch_5308_, lean_object* v_v_5309_, lean_object* v_a_5310_){
_start:
{
uint8_t v_res_5311_; lean_object* v_r_5312_; 
v_res_5311_ = l_Std_Channel_Sync_trySend(v_00_u03b1_5307_, v_ch_5308_, v_v_5309_);
v_r_5312_ = lean_box(v_res_5311_);
return v_r_5312_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send___redArg(lean_object* v_ch_5313_, lean_object* v_v_5314_){
_start:
{
lean_object* v___x_5316_; lean_object* v___x_5317_; 
v___x_5316_ = l_Std_Channel_send___redArg(v_ch_5313_, v_v_5314_);
v___x_5317_ = lean_io_wait(v___x_5316_);
return v___x_5317_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send___redArg___boxed(lean_object* v_ch_5318_, lean_object* v_v_5319_, lean_object* v_a_5320_){
_start:
{
lean_object* v_res_5321_; 
v_res_5321_ = l_Std_Channel_Sync_send___redArg(v_ch_5318_, v_v_5319_);
return v_res_5321_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send(lean_object* v_00_u03b1_5322_, lean_object* v_ch_5323_, lean_object* v_v_5324_){
_start:
{
lean_object* v___x_5326_; 
v___x_5326_ = l_Std_Channel_Sync_send___redArg(v_ch_5323_, v_v_5324_);
return v___x_5326_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send___boxed(lean_object* v_00_u03b1_5327_, lean_object* v_ch_5328_, lean_object* v_v_5329_, lean_object* v_a_5330_){
_start:
{
lean_object* v_res_5331_; 
v_res_5331_ = l_Std_Channel_Sync_send(v_00_u03b1_5327_, v_ch_5328_, v_v_5329_);
return v_res_5331_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv___redArg(lean_object* v_ch_5332_){
_start:
{
lean_object* v___x_5334_; 
v___x_5334_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_5332_);
return v___x_5334_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv___redArg___boxed(lean_object* v_ch_5335_, lean_object* v_a_5336_){
_start:
{
lean_object* v_res_5337_; 
v_res_5337_ = l_Std_Channel_Sync_tryRecv___redArg(v_ch_5335_);
return v_res_5337_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv(lean_object* v_00_u03b1_5338_, lean_object* v_ch_5339_){
_start:
{
lean_object* v___x_5341_; 
v___x_5341_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_5339_);
return v___x_5341_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv___boxed(lean_object* v_00_u03b1_5342_, lean_object* v_ch_5343_, lean_object* v_a_5344_){
_start:
{
lean_object* v_res_5345_; 
v_res_5345_ = l_Std_Channel_Sync_tryRecv(v_00_u03b1_5342_, v_ch_5343_);
return v_res_5345_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___redArg(lean_object* v_ch_5346_){
_start:
{
lean_object* v___x_5348_; lean_object* v___x_5349_; 
v___x_5348_ = l_Std_Channel_recv___redArg(v_ch_5346_);
v___x_5349_ = lean_io_wait(v___x_5348_);
return v___x_5349_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___redArg___boxed(lean_object* v_ch_5350_, lean_object* v_a_5351_){
_start:
{
lean_object* v_res_5352_; 
v_res_5352_ = l_Std_Channel_Sync_recv___redArg(v_ch_5350_);
return v_res_5352_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv(lean_object* v_00_u03b1_5353_, lean_object* v_inst_5354_, lean_object* v_ch_5355_){
_start:
{
lean_object* v___x_5357_; 
v___x_5357_ = l_Std_Channel_Sync_recv___redArg(v_ch_5355_);
return v___x_5357_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___boxed(lean_object* v_00_u03b1_5358_, lean_object* v_inst_5359_, lean_object* v_ch_5360_, lean_object* v_a_5361_){
_start:
{
lean_object* v_res_5362_; 
v_res_5362_ = l_Std_Channel_Sync_recv(v_00_u03b1_5358_, v_inst_5359_, v_ch_5360_);
lean_dec(v_inst_5359_);
return v_res_5362_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__1(lean_object* v_f_5363_, lean_object* v_b_5364_, lean_object* v_toBind_5365_, lean_object* v___f_5366_, lean_object* v_a_5367_){
_start:
{
lean_object* v___x_5368_; lean_object* v___x_5369_; 
v___x_5368_ = lean_apply_2(v_f_5363_, v_a_5367_, v_b_5364_);
v___x_5369_ = lean_apply_4(v_toBind_5365_, lean_box(0), lean_box(0), v___x_5368_, v___f_5366_);
return v___x_5369_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(lean_object* v_inst_5370_, lean_object* v_inst_5371_, lean_object* v_inst_5372_, lean_object* v_ch_5373_, lean_object* v_f_5374_, lean_object* v_b_5375_){
_start:
{
lean_object* v_toApplicative_5376_; lean_object* v_toBind_5377_; lean_object* v_toPure_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___f_5381_; lean_object* v___f_5382_; lean_object* v___x_5383_; 
v_toApplicative_5376_ = lean_ctor_get(v_inst_5371_, 0);
v_toBind_5377_ = lean_ctor_get(v_inst_5371_, 1);
lean_inc_n(v_toBind_5377_, 2);
v_toPure_5378_ = lean_ctor_get(v_toApplicative_5376_, 1);
lean_inc(v_toPure_5378_);
lean_inc_ref(v_ch_5373_);
lean_inc(v_inst_5370_);
v___x_5379_ = lean_alloc_closure((void*)(l_Std_Channel_Sync_recv___boxed), 4, 3);
lean_closure_set(v___x_5379_, 0, lean_box(0));
lean_closure_set(v___x_5379_, 1, v_inst_5370_);
lean_closure_set(v___x_5379_, 2, v_ch_5373_);
lean_inc(v_inst_5372_);
v___x_5380_ = lean_apply_2(v_inst_5372_, lean_box(0), v___x_5379_);
lean_inc(v_f_5374_);
v___f_5381_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__0), 7, 6);
lean_closure_set(v___f_5381_, 0, v_toPure_5378_);
lean_closure_set(v___f_5381_, 1, v_inst_5370_);
lean_closure_set(v___f_5381_, 2, v_inst_5371_);
lean_closure_set(v___f_5381_, 3, v_inst_5372_);
lean_closure_set(v___f_5381_, 4, v_ch_5373_);
lean_closure_set(v___f_5381_, 5, v_f_5374_);
v___f_5382_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__1), 5, 4);
lean_closure_set(v___f_5382_, 0, v_f_5374_);
lean_closure_set(v___f_5382_, 1, v_b_5375_);
lean_closure_set(v___f_5382_, 2, v_toBind_5377_);
lean_closure_set(v___f_5382_, 3, v___f_5381_);
v___x_5383_ = lean_apply_4(v_toBind_5377_, lean_box(0), lean_box(0), v___x_5380_, v___f_5382_);
return v___x_5383_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__0(lean_object* v_toPure_5384_, lean_object* v_inst_5385_, lean_object* v_inst_5386_, lean_object* v_inst_5387_, lean_object* v_ch_5388_, lean_object* v_f_5389_, lean_object* v_____do__lift_5390_){
_start:
{
if (lean_ptr_tag(v_____do__lift_5390_) == 0)
{
lean_object* v_a_5391_; lean_object* v___x_5392_; 
lean_dec(v_f_5389_);
lean_dec_ref(v_ch_5388_);
lean_dec(v_inst_5387_);
lean_dec_ref(v_inst_5386_);
lean_dec(v_inst_5385_);
v_a_5391_ = lean_ctor_get(v_____do__lift_5390_, 0);
lean_inc(v_a_5391_);
lean_dec_ref_known(v_____do__lift_5390_, 1);
v___x_5392_ = lean_apply_2(v_toPure_5384_, lean_box(0), v_a_5391_);
return v___x_5392_;
}
else
{
lean_object* v_a_5393_; lean_object* v___x_5394_; 
lean_dec(v_toPure_5384_);
v_a_5393_ = lean_ctor_get(v_____do__lift_5390_, 0);
lean_inc(v_a_5393_);
lean_dec_ref_known(v_____do__lift_5390_, 1);
v___x_5394_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5385_, v_inst_5386_, v_inst_5387_, v_ch_5388_, v_f_5389_, v_a_5393_);
return v___x_5394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn(lean_object* v_00_u03b1_5395_, lean_object* v_m_5396_, lean_object* v_00_u03b2_5397_, lean_object* v_inst_5398_, lean_object* v_inst_5399_, lean_object* v_inst_5400_, lean_object* v_ch_5401_, lean_object* v_f_5402_, lean_object* v_b_5403_){
_start:
{
lean_object* v___x_5404_; 
v___x_5404_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5398_, v_inst_5399_, v_inst_5400_, v_ch_5401_, v_f_5402_, v_b_5403_);
return v___x_5404_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___private__1___redArg(lean_object* v_inst_5405_, lean_object* v_inst_5406_, lean_object* v_inst_5407_, lean_object* v_ch_5408_, lean_object* v_b_5409_, lean_object* v_f_5410_){
_start:
{
lean_object* v___x_5411_; 
v___x_5411_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5405_, v_inst_5406_, v_inst_5407_, v_ch_5408_, v_f_5410_, v_b_5409_);
return v___x_5411_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___private__1(lean_object* v_00_u03b1_5412_, lean_object* v_m_5413_, lean_object* v_inst_5414_, lean_object* v_inst_5415_, lean_object* v_inst_5416_, lean_object* v_00_u03b2_5417_, lean_object* v_ch_5418_, lean_object* v_b_5419_, lean_object* v_f_5420_){
_start:
{
lean_object* v___x_5421_; 
v___x_5421_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5414_, v_inst_5415_, v_inst_5416_, v_ch_5418_, v_f_5420_, v_b_5419_);
return v___x_5421_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object* v_inst_5422_, lean_object* v_inst_5423_, lean_object* v_inst_5424_, lean_object* v_00_u03b2_5425_, lean_object* v_ch_5426_, lean_object* v_b_5427_, lean_object* v_f_5428_){
_start:
{
lean_object* v___x_5429_; 
v___x_5429_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5422_, v_inst_5423_, v_inst_5424_, v_ch_5426_, v_f_5428_, v_b_5427_);
return v___x_5429_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg(lean_object* v_inst_5430_, lean_object* v_inst_5431_, lean_object* v_inst_5432_){
_start:
{
lean_object* v___f_5433_; 
v___f_5433_ = lean_alloc_closure((void*)(l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5433_, 0, v_inst_5430_);
lean_closure_set(v___f_5433_, 1, v_inst_5431_);
lean_closure_set(v___f_5433_, 2, v_inst_5432_);
return v___f_5433_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO(lean_object* v_00_u03b1_5434_, lean_object* v_m_5435_, lean_object* v_inst_5436_, lean_object* v_inst_5437_, lean_object* v_inst_5438_){
_start:
{
lean_object* v___f_5439_; 
v___f_5439_ = lean_alloc_closure((void*)(l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5439_, 0, v_inst_5436_);
lean_closure_set(v___f_5439_, 1, v_inst_5437_);
lean_closure_set(v___f_5439_, 2, v_inst_5438_);
return v___f_5439_;
}
}
lean_object* runtime_initialize_Init_Data_Queue(uint8_t builtin);
lean_object* runtime_initialize_Std_Sync_Mutex(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_BasicAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Sync_Channel(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Queue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_Mutex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Sync_Channel(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Queue(uint8_t builtin);
lean_object* initialize_Std_Sync_Mutex(uint8_t builtin);
lean_object* initialize_Std_Async_IO(uint8_t builtin);
lean_object* initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Option_BasicAux(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Sync_Channel(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Queue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Sync_Mutex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_Channel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Sync_Channel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Sync_Channel(builtin);
}
#ifdef __cplusplus
}
#endif
