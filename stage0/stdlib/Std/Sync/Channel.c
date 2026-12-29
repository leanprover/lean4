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
extern lean_object* l_instMonadBaseIO;
lean_object* lean_task_pure(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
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
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_EIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Function_comp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_mapError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0(lean_object*);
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
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close(lean_object*, lean_object*);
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
static lean_once_cell_t l_panic___at___00Std_Channel_send_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Std_Channel_send_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Std_Channel_send_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Channel_send_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Channel_send___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Std.Sync.Channel"};
static const lean_object* l_Std_Channel_send___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Channel_send___redArg___lam__0___closed__0_value;
static const lean_string_object l_Std_Channel_send___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Std.Channel.send"};
static const lean_object* l_Std_Channel_send___redArg___lam__0___closed__1 = (const lean_object*)&l_Std_Channel_send___redArg___lam__0___closed__1_value;
static const lean_string_object l_Std_Channel_send___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Std_Channel_send___redArg___lam__0___closed__2 = (const lean_object*)&l_Std_Channel_send___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Std_Channel_send___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Channel_send___redArg___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Channel_send___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_send___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Channel_send___redArg___closed__0 = (const lean_object*)&l_Std_Channel_send___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Channel_recv___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Std.Channel.recv"};
static const lean_object* l_Std_Channel_recv___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Channel_recv___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Std_Channel_recv___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Channel_recv___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__0 = (const lean_object*)&l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__0_value)} };
static const lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__1 = (const lean_object*)&l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0(lean_object* v_00_u03b1_132_, lean_object* v_x_133_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lean_apply_1(v_x_133_, lean_box(0));
if (lean_ptr_tag(v___x_135_) == 0)
{
lean_object* v_a_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_143_; 
v_a_136_ = lean_ctor_get(v___x_135_, 0);
v_isSharedCheck_143_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_143_ == 0)
{
v___x_138_ = v___x_135_;
v_isShared_139_ = v_isSharedCheck_143_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_a_136_);
lean_dec(v___x_135_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_143_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_141_; 
if (v_isShared_139_ == 0)
{
v___x_141_ = v___x_138_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v_a_136_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
return v___x_141_;
}
}
}
else
{
lean_object* v_a_144_; lean_object* v___x_146_; uint8_t v_isShared_147_; uint8_t v_isSharedCheck_157_; 
v_a_144_ = lean_ctor_get(v___x_135_, 0);
v_isSharedCheck_157_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_157_ == 0)
{
v___x_146_ = v___x_135_;
v_isShared_147_ = v_isSharedCheck_157_;
goto v_resetjp_145_;
}
else
{
lean_inc(v_a_144_);
lean_dec(v___x_135_);
v___x_146_ = lean_box(0);
v_isShared_147_ = v_isSharedCheck_157_;
goto v_resetjp_145_;
}
v_resetjp_145_:
{
uint8_t v___x_148_; 
v___x_148_ = lean_unbox(v_a_144_);
lean_dec(v_a_144_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_151_; 
v___x_149_ = ((lean_object*)(l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__0));
if (v_isShared_147_ == 0)
{
lean_ctor_set(v___x_146_, 0, v___x_149_);
v___x_151_ = v___x_146_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v___x_149_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
return v___x_151_;
}
}
else
{
lean_object* v___x_153_; lean_object* v___x_155_; 
v___x_153_ = ((lean_object*)(l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___closed__1));
if (v_isShared_147_ == 0)
{
lean_ctor_set(v___x_146_, 0, v___x_153_);
v___x_155_ = v___x_146_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v___x_153_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0___boxed(lean_object* v_00_u03b1_158_, lean_object* v_x_159_, lean_object* v___y_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l_Std_CloseableChannel_instMonadLiftEIOErrorIO___lam__0(v_00_u03b1_158_, v_x_159_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___redArg(lean_object* v_x_164_){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = lean_obj_tag_nat(v_x_164_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___redArg___boxed(lean_object* v_x_166_){
_start:
{
lean_object* v_res_167_; 
v_res_167_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___redArg(v_x_166_);
lean_dec_ref(v_x_166_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl(lean_object* v_00_u03b1_168_, lean_object* v_x_169_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = lean_obj_tag_nat(v_x_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl___boxed(lean_object* v_00_u03b1_171_, lean_object* v_x_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorIdx___impl(v_00_u03b1_171_, v_x_172_);
lean_dec_ref(v_x_172_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(lean_object* v_t_174_, lean_object* v_k_175_){
_start:
{
if (lean_ptr_tag(v_t_174_) == 0)
{
lean_object* v_promise_176_; lean_object* v___x_177_; 
v_promise_176_ = lean_ctor_get(v_t_174_, 0);
lean_inc(v_promise_176_);
lean_dec_ref_known(v_t_174_, 1);
v___x_177_ = lean_apply_1(v_k_175_, v_promise_176_);
return v___x_177_;
}
else
{
lean_object* v_finished_178_; lean_object* v___x_179_; 
v_finished_178_ = lean_ctor_get(v_t_174_, 0);
lean_inc_ref(v_finished_178_);
lean_dec_ref_known(v_t_174_, 1);
v___x_179_ = lean_apply_1(v_k_175_, v_finished_178_);
return v___x_179_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim(lean_object* v_00_u03b1_180_, lean_object* v_motive_181_, lean_object* v_ctorIdx_182_, lean_object* v_t_183_, lean_object* v_h_184_, lean_object* v_k_185_){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_183_, v_k_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___boxed(lean_object* v_00_u03b1_187_, lean_object* v_motive_188_, lean_object* v_ctorIdx_189_, lean_object* v_t_190_, lean_object* v_h_191_, lean_object* v_k_192_){
_start:
{
lean_object* v_res_193_; 
v_res_193_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim(v_00_u03b1_187_, v_motive_188_, v_ctorIdx_189_, v_t_190_, v_h_191_, v_k_192_);
lean_dec(v_ctorIdx_189_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_normal_elim___redArg(lean_object* v_t_194_, lean_object* v_normal_195_){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_194_, v_normal_195_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_normal_elim(lean_object* v_00_u03b1_197_, lean_object* v_motive_198_, lean_object* v_t_199_, lean_object* v_h_200_, lean_object* v_normal_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_199_, v_normal_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_select_elim___redArg(lean_object* v_t_203_, lean_object* v_select_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_203_, v_select_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_select_elim(lean_object* v_00_u03b1_206_, lean_object* v_motive_207_, lean_object* v_t_208_, lean_object* v_h_209_, lean_object* v_select_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_ctorElim___redArg(v_t_208_, v_select_210_);
return v___x_211_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg(lean_object* v_x_212_, lean_object* v_w_213_, lean_object* v_lose_214_){
_start:
{
lean_object* v_finished_216_; lean_object* v_promise_217_; lean_object* v___x_218_; uint8_t v___y_220_; uint8_t v___x_228_; 
v_finished_216_ = lean_ctor_get(v_w_213_, 0);
v_promise_217_ = lean_ctor_get(v_w_213_, 1);
v___x_218_ = lean_st_ref_take(v_finished_216_);
v___x_228_ = lean_unbox(v___x_218_);
lean_dec(v___x_218_);
if (v___x_228_ == 0)
{
uint8_t v___x_229_; 
v___x_229_ = 1;
v___y_220_ = v___x_229_;
goto v___jp_219_;
}
else
{
uint8_t v___x_230_; 
v___x_230_ = 0;
v___y_220_ = v___x_230_;
goto v___jp_219_;
}
v___jp_219_:
{
uint8_t v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_221_ = 1;
v___x_222_ = lean_box(v___x_221_);
v___x_223_ = lean_st_ref_put(v_finished_216_, v___x_222_);
if (v___y_220_ == 0)
{
lean_object* v___x_224_; uint8_t v___x_225_; 
lean_dec(v_x_212_);
v___x_224_ = lean_apply_1(v_lose_214_, lean_box(0));
v___x_225_ = lean_unbox(v___x_224_);
return v___x_225_;
}
else
{
lean_object* v___x_226_; lean_object* v___x_227_; 
lean_dec_ref(v_lose_214_);
v___x_226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_226_, 0, v_x_212_);
v___x_227_ = lean_io_promise_resolve(v___x_226_, v_promise_217_);
return v___y_220_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg___boxed(lean_object* v_x_231_, lean_object* v_w_232_, lean_object* v_lose_233_, lean_object* v___y_234_){
_start:
{
uint8_t v_res_235_; lean_object* v_r_236_; 
v_res_235_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg(v_x_231_, v_w_232_, v_lose_233_);
lean_dec_ref(v_w_232_);
v_r_236_ = lean_box(v_res_235_);
return v_r_236_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0(lean_object* v_00_u03b1_237_, lean_object* v_x_238_, lean_object* v_w_239_, lean_object* v_lose_240_){
_start:
{
uint8_t v___x_242_; 
v___x_242_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg(v_x_238_, v_w_239_, v_lose_240_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___boxed(lean_object* v_00_u03b1_243_, lean_object* v_x_244_, lean_object* v_w_245_, lean_object* v_lose_246_, lean_object* v___y_247_){
_start:
{
uint8_t v_res_248_; lean_object* v_r_249_; 
v_res_248_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0(v_00_u03b1_243_, v_x_244_, v_w_245_, v_lose_246_);
lean_dec_ref(v_w_245_);
v_r_249_ = lean_box(v_res_248_);
return v_r_249_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___lam__0(uint8_t v___x_250_){
_start:
{
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___lam__0___boxed(lean_object* v___x_252_, lean_object* v___y_253_){
_start:
{
uint8_t v___x_314__boxed_254_; uint8_t v_res_255_; lean_object* v_r_256_; 
v___x_314__boxed_254_ = lean_unbox(v___x_252_);
v_res_255_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___lam__0(v___x_314__boxed_254_);
v_r_256_ = lean_box(v_res_255_);
return v_r_256_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(lean_object* v_c_260_, lean_object* v_x_261_){
_start:
{
if (lean_ptr_tag(v_c_260_) == 0)
{
lean_object* v_promise_263_; lean_object* v___x_264_; uint8_t v___x_265_; 
v_promise_263_ = lean_ctor_get(v_c_260_, 0);
v___x_264_ = lean_io_promise_resolve(v_x_261_, v_promise_263_);
v___x_265_ = 1;
return v___x_265_;
}
else
{
lean_object* v_finished_266_; lean_object* v_lose_267_; uint8_t v___x_268_; 
v_finished_266_ = lean_ctor_get(v_c_260_, 0);
v_lose_267_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___closed__0));
v___x_268_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve_spec__0___redArg(v_x_261_, v_finished_266_, v_lose_267_);
return v___x_268_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg___boxed(lean_object* v_c_269_, lean_object* v_x_270_, lean_object* v_a_271_){
_start:
{
uint8_t v_res_272_; lean_object* v_r_273_; 
v_res_272_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_c_269_, v_x_270_);
lean_dec_ref(v_c_269_);
v_r_273_ = lean_box(v_res_272_);
return v_r_273_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve(lean_object* v_00_u03b1_274_, lean_object* v_c_275_, lean_object* v_x_276_){
_start:
{
uint8_t v___x_278_; 
v___x_278_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_c_275_, v_x_276_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___boxed(lean_object* v_00_u03b1_279_, lean_object* v_c_280_, lean_object* v_x_281_, lean_object* v_a_282_){
_start:
{
uint8_t v_res_283_; lean_object* v_r_284_; 
v_res_283_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve(v_00_u03b1_279_, v_c_280_, v_x_281_);
lean_dec_ref(v_c_280_);
v_r_284_ = lean_box(v_res_283_);
return v_r_284_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0(void){
_start:
{
lean_object* v___x_285_; 
v___x_285_ = l_Std_Queue_empty___redArg();
return v___x_285_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1(void){
_start:
{
uint8_t v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_286_ = 0;
v___x_287_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_288_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_288_, 0, v___x_287_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
lean_ctor_set_uint8(v___x_288_, sizeof(void*)*2, v___x_286_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg(){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__1);
v___x_291_ = l_Std_Mutex_new___redArg(v___x_290_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___boxed(lean_object* v_a_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg();
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new(lean_object* v_00_u03b1_294_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg();
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___boxed(lean_object* v_00_u03b1_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_res_299_; 
v_res_299_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new(v_00_u03b1_297_);
return v_res_299_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(lean_object* v_mutex_300_, lean_object* v_k_301_){
_start:
{
lean_object* v_ref_303_; lean_object* v_mutex_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v_ref_303_ = lean_ctor_get(v_mutex_300_, 0);
lean_inc(v_ref_303_);
v_mutex_304_ = lean_ctor_get(v_mutex_300_, 1);
lean_inc(v_mutex_304_);
lean_dec_ref(v_mutex_300_);
v___x_305_ = lean_io_basemutex_lock(v_mutex_304_);
v___x_306_ = lean_apply_2(v_k_301_, v_ref_303_, lean_box(0));
v___x_307_ = lean_io_basemutex_unlock(v_mutex_304_);
lean_dec(v_mutex_304_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg___boxed(lean_object* v_mutex_308_, lean_object* v_k_309_, lean_object* v___y_310_){
_start:
{
lean_object* v_res_311_; 
v_res_311_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_mutex_308_, v_k_309_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1(lean_object* v_00_u03b1_312_, lean_object* v_00_u03b2_313_, lean_object* v_mutex_314_, lean_object* v_k_315_){
_start:
{
lean_object* v___x_317_; 
v___x_317_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_mutex_314_, v_k_315_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___boxed(lean_object* v_00_u03b1_318_, lean_object* v_00_u03b2_319_, lean_object* v_mutex_320_, lean_object* v_k_321_, lean_object* v___y_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1(v_00_u03b1_318_, v_00_u03b2_319_, v_mutex_320_, v_k_321_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg(lean_object* v_v_324_, lean_object* v___y_325_){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v_values_329_; lean_object* v_consumers_330_; uint8_t v_closed_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_357_; 
v___x_327_ = lean_box(0);
v___x_328_ = lean_st_ref_get(v___y_325_);
v_values_329_ = lean_ctor_get(v___x_328_, 0);
v_consumers_330_ = lean_ctor_get(v___x_328_, 1);
v_closed_331_ = lean_ctor_get_uint8(v___x_328_, sizeof(void*)*2);
v_isSharedCheck_357_ = !lean_is_exclusive(v___x_328_);
if (v_isSharedCheck_357_ == 0)
{
v___x_333_ = v___x_328_;
v_isShared_334_ = v_isSharedCheck_357_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_consumers_330_);
lean_inc(v_values_329_);
lean_dec(v___x_328_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_357_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_335_; 
lean_inc_ref(v_consumers_330_);
v___x_335_ = l_Std_Queue_dequeue_x3f___redArg(v_consumers_330_);
if (!lean_is_scalar(v___x_335_))
{
lean_object* v_val_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_356_; 
lean_dec_ref(v_consumers_330_);
v_val_341_ = lean_ctor_get(v___x_335_, 0);
v_isSharedCheck_356_ = !lean_is_exclusive(v___x_335_);
if (v_isSharedCheck_356_ == 0)
{
v___x_343_ = v___x_335_;
v_isShared_344_ = v_isSharedCheck_356_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_val_341_);
lean_dec(v___x_335_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_356_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v_fst_345_; lean_object* v_snd_346_; lean_object* v___x_348_; 
v_fst_345_ = lean_ctor_get(v_val_341_, 0);
lean_inc(v_fst_345_);
v_snd_346_ = lean_ctor_get(v_val_341_, 1);
lean_inc(v_snd_346_);
lean_dec(v_val_341_);
lean_inc(v_v_324_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 0, v_v_324_);
v___x_348_ = v___x_343_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_v_324_);
v___x_348_ = v_reuseFailAlloc_355_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
uint8_t v___x_349_; lean_object* v___x_351_; 
v___x_349_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_fst_345_, v___x_348_);
lean_dec(v_fst_345_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 1, v_snd_346_);
v___x_351_ = v___x_333_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_values_329_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_snd_346_);
lean_ctor_set_uint8(v_reuseFailAlloc_354_, sizeof(void*)*2, v_closed_331_);
v___x_351_ = v_reuseFailAlloc_354_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
lean_object* v___x_352_; 
v___x_352_ = lean_st_ref_swap(v___y_325_, v___x_351_);
lean_dec(v___x_352_);
if (v___x_349_ == 0)
{
goto _start;
}
else
{
lean_dec(v_v_324_);
return v___x_327_;
}
}
}
}
}
else
{
lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_336_ = l_Std_Queue_enqueue___redArg(v_v_324_, v_values_329_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 0, v___x_336_);
v___x_338_ = v___x_333_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___x_336_);
lean_ctor_set(v_reuseFailAlloc_340_, 1, v_consumers_330_);
lean_ctor_set_uint8(v_reuseFailAlloc_340_, sizeof(void*)*2, v_closed_331_);
v___x_338_ = v_reuseFailAlloc_340_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_339_; 
v___x_339_ = lean_st_ref_swap(v___y_325_, v___x_338_);
lean_dec(v___x_339_);
return v___x_327_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg___boxed(lean_object* v_v_358_, lean_object* v___y_359_, lean_object* v___y_360_){
_start:
{
lean_object* v_res_361_; 
v_res_361_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg(v_v_358_, v___y_359_);
lean_dec(v___y_359_);
return v_res_361_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0(lean_object* v_v_362_, lean_object* v___y_363_){
_start:
{
lean_object* v___x_365_; uint8_t v_closed_366_; 
v___x_365_ = lean_st_ref_get(v___y_363_);
v_closed_366_ = lean_ctor_get_uint8(v___x_365_, sizeof(void*)*2);
lean_dec(v___x_365_);
if (v_closed_366_ == 0)
{
uint8_t v___x_367_; lean_object* v___x_368_; 
v___x_367_ = 1;
v___x_368_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg(v_v_362_, v___y_363_);
return v___x_367_;
}
else
{
uint8_t v___x_369_; 
lean_dec(v_v_362_);
v___x_369_ = 0;
return v___x_369_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0___boxed(lean_object* v_v_370_, lean_object* v___y_371_, lean_object* v___y_372_){
_start:
{
uint8_t v_res_373_; lean_object* v_r_374_; 
v_res_373_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0(v_v_370_, v___y_371_);
lean_dec(v___y_371_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(lean_object* v_ch_375_, lean_object* v_v_376_){
_start:
{
lean_object* v___f_378_; lean_object* v___x_379_; uint8_t v___x_380_; 
v___f_378_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_378_, 0, v_v_376_);
v___x_379_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_375_, v___f_378_);
v___x_380_ = lean_unbox(v___x_379_);
lean_dec(v___x_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg___boxed(lean_object* v_ch_381_, lean_object* v_v_382_, lean_object* v_a_383_){
_start:
{
uint8_t v_res_384_; lean_object* v_r_385_; 
v_res_384_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(v_ch_381_, v_v_382_);
v_r_385_ = lean_box(v_res_384_);
return v_r_385_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend(lean_object* v_00_u03b1_386_, lean_object* v_ch_387_, lean_object* v_v_388_){
_start:
{
uint8_t v___x_390_; 
v___x_390_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(v_ch_387_, v_v_388_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___boxed(lean_object* v_00_u03b1_391_, lean_object* v_ch_392_, lean_object* v_v_393_, lean_object* v_a_394_){
_start:
{
uint8_t v_res_395_; lean_object* v_r_396_; 
v_res_395_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend(v_00_u03b1_391_, v_ch_392_, v_v_393_);
v_r_396_ = lean_box(v_res_395_);
return v_r_396_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0(lean_object* v_00_u03b1_397_, lean_object* v_v_398_, lean_object* v_inst_399_, lean_object* v_a_400_, lean_object* v___y_401_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___redArg(v_v_398_, v___y_401_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0___boxed(lean_object* v_00_u03b1_404_, lean_object* v_v_405_, lean_object* v_inst_406_, lean_object* v_a_407_, lean_object* v___y_408_, lean_object* v___y_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__0(v_00_u03b1_404_, v_v_405_, v_inst_406_, v_a_407_, v___y_408_);
lean_dec(v___y_408_);
return v_res_410_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__0));
v___x_415_ = lean_task_pure(v___x_414_);
return v___x_415_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3(void){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__2));
v___x_419_ = lean_task_pure(v___x_418_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg(lean_object* v_ch_420_, lean_object* v_v_421_){
_start:
{
uint8_t v___x_423_; 
v___x_423_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(v_ch_420_, v_v_421_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; 
v___x_424_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1);
return v___x_424_;
}
else
{
lean_object* v___x_425_; 
v___x_425_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3);
return v___x_425_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___boxed(lean_object* v_ch_426_, lean_object* v_v_427_, lean_object* v_a_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg(v_ch_426_, v_v_427_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send(lean_object* v_00_u03b1_430_, lean_object* v_ch_431_, lean_object* v_v_432_){
_start:
{
lean_object* v___x_434_; 
v___x_434_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg(v_ch_431_, v_v_432_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___boxed(lean_object* v_00_u03b1_435_, lean_object* v_ch_436_, lean_object* v_v_437_, lean_object* v_a_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send(v_00_u03b1_435_, v_ch_436_, v_v_437_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(lean_object* v_mutex_440_, lean_object* v_k_441_){
_start:
{
lean_object* v_ref_443_; lean_object* v_mutex_444_; lean_object* v___x_445_; lean_object* v_r_446_; 
v_ref_443_ = lean_ctor_get(v_mutex_440_, 0);
lean_inc(v_ref_443_);
v_mutex_444_ = lean_ctor_get(v_mutex_440_, 1);
lean_inc(v_mutex_444_);
lean_dec_ref(v_mutex_440_);
v___x_445_ = lean_io_basemutex_lock(v_mutex_444_);
v_r_446_ = lean_apply_2(v_k_441_, v_ref_443_, lean_box(0));
if (lean_ptr_tag(v_r_446_) == 0)
{
lean_object* v_a_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_455_; 
v_a_447_ = lean_ctor_get(v_r_446_, 0);
v_isSharedCheck_455_ = !lean_is_exclusive(v_r_446_);
if (v_isSharedCheck_455_ == 0)
{
v___x_449_ = v_r_446_;
v_isShared_450_ = v_isSharedCheck_455_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_a_447_);
lean_dec(v_r_446_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_455_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_451_; lean_object* v___x_453_; 
v___x_451_ = lean_io_basemutex_unlock(v_mutex_444_);
lean_dec(v_mutex_444_);
if (v_isShared_450_ == 0)
{
v___x_453_ = v___x_449_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_a_447_);
v___x_453_ = v_reuseFailAlloc_454_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
return v___x_453_;
}
}
}
else
{
lean_object* v_a_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_464_; 
v_a_456_ = lean_ctor_get(v_r_446_, 0);
v_isSharedCheck_464_ = !lean_is_exclusive(v_r_446_);
if (v_isSharedCheck_464_ == 0)
{
v___x_458_ = v_r_446_;
v_isShared_459_ = v_isSharedCheck_464_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_a_456_);
lean_dec(v_r_446_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_464_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_460_; lean_object* v___x_462_; 
v___x_460_ = lean_io_basemutex_unlock(v_mutex_444_);
lean_dec(v_mutex_444_);
if (v_isShared_459_ == 0)
{
v___x_462_ = v___x_458_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_a_456_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg___boxed(lean_object* v_mutex_465_, lean_object* v_k_466_, lean_object* v___y_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_mutex_465_, v_k_466_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1(lean_object* v_00_u03b1_469_, lean_object* v_00_u03b2_470_, lean_object* v_mutex_471_, lean_object* v_k_472_){
_start:
{
lean_object* v___x_474_; 
v___x_474_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_mutex_471_, v_k_472_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___boxed(lean_object* v_00_u03b1_475_, lean_object* v_00_u03b2_476_, lean_object* v_mutex_477_, lean_object* v_k_478_, lean_object* v___y_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1(v_00_u03b1_475_, v_00_u03b2_476_, v_mutex_477_, v_k_478_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(lean_object* v_as_481_, size_t v_sz_482_, size_t v_i_483_, lean_object* v_b_484_){
_start:
{
uint8_t v___x_486_; 
v___x_486_ = lean_usize_dec_lt(v_i_483_, v_sz_482_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; 
v___x_487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_487_, 0, v_b_484_);
return v___x_487_;
}
else
{
lean_object* v___x_488_; lean_object* v_a_489_; lean_object* v___x_490_; uint8_t v___x_491_; size_t v___x_492_; size_t v___x_493_; 
v___x_488_ = lean_box(0);
v_a_489_ = lean_array_uget_borrowed(v_as_481_, v_i_483_);
v___x_490_ = lean_box(0);
v___x_491_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_a_489_, v___x_490_);
v___x_492_ = ((size_t)1ULL);
v___x_493_ = lean_usize_add(v_i_483_, v___x_492_);
v_i_483_ = v___x_493_;
v_b_484_ = v___x_488_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg___boxed(lean_object* v_as_495_, lean_object* v_sz_496_, lean_object* v_i_497_, lean_object* v_b_498_, lean_object* v___y_499_){
_start:
{
size_t v_sz_boxed_500_; size_t v_i_boxed_501_; lean_object* v_res_502_; 
v_sz_boxed_500_ = lean_unbox_usize(v_sz_496_);
lean_dec(v_sz_496_);
v_i_boxed_501_ = lean_unbox_usize(v_i_497_);
lean_dec(v_i_497_);
v_res_502_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(v_as_495_, v_sz_boxed_500_, v_i_boxed_501_, v_b_498_);
lean_dec_ref(v_as_495_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0(lean_object* v___y_503_){
_start:
{
lean_object* v___x_505_; uint8_t v_closed_506_; 
v___x_505_ = lean_st_ref_get(v___y_503_);
v_closed_506_ = lean_ctor_get_uint8(v___x_505_, sizeof(void*)*2);
if (v_closed_506_ == 0)
{
lean_object* v_values_507_; lean_object* v_consumers_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_531_; 
v_values_507_ = lean_ctor_get(v___x_505_, 0);
v_consumers_508_ = lean_ctor_get(v___x_505_, 1);
v_isSharedCheck_531_ = !lean_is_exclusive(v___x_505_);
if (v_isSharedCheck_531_ == 0)
{
v___x_510_ = v___x_505_;
v_isShared_511_ = v_isSharedCheck_531_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_consumers_508_);
lean_inc(v_values_507_);
lean_dec(v___x_505_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_531_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___x_513_; size_t v_sz_514_; size_t v___x_515_; lean_object* v___x_516_; 
v___x_512_ = l_Std_Queue_toArray___redArg(v_consumers_508_);
v___x_513_ = lean_box(0);
v_sz_514_ = lean_array_size(v___x_512_);
v___x_515_ = ((size_t)0ULL);
v___x_516_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(v___x_512_, v_sz_514_, v___x_515_, v___x_513_);
lean_dec_ref(v___x_512_);
if (lean_ptr_tag(v___x_516_) == 0)
{
lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_529_; 
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_516_);
if (v_isSharedCheck_529_ == 0)
{
lean_object* v_unused_530_; 
v_unused_530_ = lean_ctor_get(v___x_516_, 0);
lean_dec(v_unused_530_);
v___x_518_ = v___x_516_;
v_isShared_519_ = v_isSharedCheck_529_;
goto v_resetjp_517_;
}
else
{
lean_dec(v___x_516_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_529_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_520_; uint8_t v___x_521_; lean_object* v___x_523_; 
v___x_520_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_521_ = 1;
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 1, v___x_520_);
v___x_523_ = v___x_510_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v_values_507_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v___x_520_);
v___x_523_ = v_reuseFailAlloc_528_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
lean_object* v___x_524_; lean_object* v___x_526_; 
lean_ctor_set_uint8(v___x_523_, sizeof(void*)*2, v___x_521_);
v___x_524_ = lean_st_ref_swap(v___y_503_, v___x_523_);
lean_dec(v___x_524_);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 0, v___x_513_);
v___x_526_ = v___x_518_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_513_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
else
{
lean_del_object(v___x_510_);
lean_dec_ref(v_values_507_);
return v___x_516_;
}
}
}
else
{
uint8_t v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
lean_dec(v___x_505_);
v___x_532_ = 1;
v___x_533_ = lean_box(v___x_532_);
v___x_534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_534_, 0, v___x_533_);
return v___x_534_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0___boxed(lean_object* v___y_535_, lean_object* v___y_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___lam__0(v___y_535_);
lean_dec(v___y_535_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(lean_object* v_ch_539_){
_start:
{
lean_object* v___f_541_; lean_object* v___x_542_; 
v___f_541_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___closed__0));
v___x_542_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_ch_539_, v___f_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg___boxed(lean_object* v_ch_543_, lean_object* v_a_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(v_ch_543_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close(lean_object* v_00_u03b1_546_, lean_object* v_ch_547_){
_start:
{
lean_object* v___x_549_; 
v___x_549_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(v_ch_547_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___boxed(lean_object* v_00_u03b1_550_, lean_object* v_ch_551_, lean_object* v_a_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close(v_00_u03b1_550_, v_ch_551_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0(lean_object* v_00_u03b1_554_, lean_object* v_as_555_, size_t v_sz_556_, size_t v_i_557_, lean_object* v_b_558_, lean_object* v___y_559_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___redArg(v_as_555_, v_sz_556_, v_i_557_, v_b_558_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0___boxed(lean_object* v_00_u03b1_562_, lean_object* v_as_563_, lean_object* v_sz_564_, lean_object* v_i_565_, lean_object* v_b_566_, lean_object* v___y_567_, lean_object* v___y_568_){
_start:
{
size_t v_sz_boxed_569_; size_t v_i_boxed_570_; lean_object* v_res_571_; 
v_sz_boxed_569_ = lean_unbox_usize(v_sz_564_);
lean_dec(v_sz_564_);
v_i_boxed_570_ = lean_unbox_usize(v_i_565_);
lean_dec(v_i_565_);
v_res_571_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__0(v_00_u03b1_562_, v_as_563_, v_sz_boxed_569_, v_i_boxed_570_, v_b_566_, v___y_567_);
lean_dec(v___y_567_);
lean_dec_ref(v_as_563_);
return v_res_571_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___lam__0(lean_object* v___y_572_){
_start:
{
lean_object* v___x_574_; uint8_t v_closed_575_; 
v___x_574_ = lean_st_ref_get(v___y_572_);
v_closed_575_ = lean_ctor_get_uint8(v___x_574_, sizeof(void*)*2);
lean_dec(v___x_574_);
return v_closed_575_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___lam__0___boxed(lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
uint8_t v_res_578_; lean_object* v_r_579_; 
v_res_578_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___lam__0(v___y_576_);
lean_dec(v___y_576_);
v_r_579_ = lean_box(v_res_578_);
return v_r_579_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg(lean_object* v_ch_581_){
_start:
{
lean_object* v___f_583_; lean_object* v___x_584_; 
v___f_583_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___closed__0));
v___x_584_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_581_, v___f_583_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg___boxed(lean_object* v_ch_585_, lean_object* v_a_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg(v_ch_585_);
return v_res_587_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed(lean_object* v_00_u03b1_588_, lean_object* v_ch_589_){
_start:
{
lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_591_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg(v_ch_589_);
v___x_592_ = lean_unbox(v___x_591_);
lean_dec(v___x_591_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___boxed(lean_object* v_00_u03b1_593_, lean_object* v_ch_594_, lean_object* v_a_595_){
_start:
{
uint8_t v_res_596_; lean_object* v_r_597_; 
v_res_596_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed(v_00_u03b1_593_, v_ch_594_);
v_r_597_ = lean_box(v_res_596_);
return v_r_597_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__0(lean_object* v_toApplicative_598_, lean_object* v_fst_599_, lean_object* v_a_600_){
_start:
{
lean_object* v_toPure_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v_toPure_601_ = lean_ctor_get(v_toApplicative_598_, 1);
lean_inc(v_toPure_601_);
lean_dec_ref(v_toApplicative_598_);
v___x_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_602_, 0, v_fst_599_);
v___x_603_ = lean_apply_2(v_toPure_601_, lean_box(0), v___x_602_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1(lean_object* v_toApplicative_604_, lean_object* v_a_605_, lean_object* v_inst_606_, lean_object* v_toBind_607_, lean_object* v_a_608_){
_start:
{
lean_object* v_values_609_; lean_object* v_consumers_610_; uint8_t v_closed_611_; lean_object* v___x_613_; uint8_t v_isShared_614_; uint8_t v_isSharedCheck_629_; 
v_values_609_ = lean_ctor_get(v_a_608_, 0);
v_consumers_610_ = lean_ctor_get(v_a_608_, 1);
v_closed_611_ = lean_ctor_get_uint8(v_a_608_, sizeof(void*)*2);
v_isSharedCheck_629_ = !lean_is_exclusive(v_a_608_);
if (v_isSharedCheck_629_ == 0)
{
v___x_613_ = v_a_608_;
v_isShared_614_ = v_isSharedCheck_629_;
goto v_resetjp_612_;
}
else
{
lean_inc(v_consumers_610_);
lean_inc(v_values_609_);
lean_dec(v_a_608_);
v___x_613_ = lean_box(0);
v_isShared_614_ = v_isSharedCheck_629_;
goto v_resetjp_612_;
}
v_resetjp_612_:
{
lean_object* v___x_615_; 
v___x_615_ = l_Std_Queue_dequeue_x3f___redArg(v_values_609_);
if (!lean_is_scalar(v___x_615_))
{
lean_object* v_val_619_; lean_object* v_fst_620_; lean_object* v_snd_621_; lean_object* v___f_622_; lean_object* v___x_624_; 
v_val_619_ = lean_ctor_get(v___x_615_, 0);
lean_inc(v_val_619_);
lean_dec_ref_known(v___x_615_, 1);
v_fst_620_ = lean_ctor_get(v_val_619_, 0);
lean_inc(v_fst_620_);
v_snd_621_ = lean_ctor_get(v_val_619_, 1);
lean_inc(v_snd_621_);
lean_dec(v_val_619_);
v___f_622_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__0), 3, 2);
lean_closure_set(v___f_622_, 0, v_toApplicative_604_);
lean_closure_set(v___f_622_, 1, v_fst_620_);
if (v_isShared_614_ == 0)
{
lean_ctor_set(v___x_613_, 0, v_snd_621_);
v___x_624_ = v___x_613_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v_snd_621_);
lean_ctor_set(v_reuseFailAlloc_628_, 1, v_consumers_610_);
lean_ctor_set_uint8(v_reuseFailAlloc_628_, sizeof(void*)*2, v_closed_611_);
v___x_624_ = v_reuseFailAlloc_628_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
lean_inc(v_a_605_);
v___x_625_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_625_, 0, lean_box(0));
lean_closure_set(v___x_625_, 1, lean_box(0));
lean_closure_set(v___x_625_, 2, v_a_605_);
lean_closure_set(v___x_625_, 3, v___x_624_);
v___x_626_ = lean_apply_2(v_inst_606_, lean_box(0), v___x_625_);
v___x_627_ = lean_apply_4(v_toBind_607_, lean_box(0), lean_box(0), v___x_626_, v___f_622_);
return v___x_627_;
}
}
else
{
lean_object* v_toPure_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
lean_del_object(v___x_613_);
lean_dec_ref(v_consumers_610_);
lean_dec(v_toBind_607_);
lean_dec(v_inst_606_);
v_toPure_616_ = lean_ctor_get(v_toApplicative_604_, 1);
lean_inc(v_toPure_616_);
lean_dec_ref(v_toApplicative_604_);
v___x_617_ = lean_box(0);
v___x_618_ = lean_apply_2(v_toPure_616_, lean_box(0), v___x_617_);
return v___x_618_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1___boxed(lean_object* v_toApplicative_630_, lean_object* v_a_631_, lean_object* v_inst_632_, lean_object* v_toBind_633_, lean_object* v_a_634_){
_start:
{
lean_object* v_res_635_; 
v_res_635_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1(v_toApplicative_630_, v_a_631_, v_inst_632_, v_toBind_633_, v_a_634_);
lean_dec(v_a_631_);
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg(lean_object* v_inst_636_, lean_object* v_inst_637_, lean_object* v_a_638_){
_start:
{
lean_object* v_toApplicative_639_; lean_object* v_toBind_640_; lean_object* v___f_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; 
v_toApplicative_639_ = lean_ctor_get(v_inst_636_, 0);
lean_inc_ref(v_toApplicative_639_);
v_toBind_640_ = lean_ctor_get(v_inst_636_, 1);
lean_inc_n(v_toBind_640_, 2);
lean_dec_ref(v_inst_636_);
lean_inc(v_inst_637_);
lean_inc_n(v_a_638_, 2);
v___f_641_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_641_, 0, v_toApplicative_639_);
lean_closure_set(v___f_641_, 1, v_a_638_);
lean_closure_set(v___f_641_, 2, v_inst_637_);
lean_closure_set(v___f_641_, 3, v_toBind_640_);
v___x_642_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_642_, 0, lean_box(0));
lean_closure_set(v___x_642_, 1, lean_box(0));
lean_closure_set(v___x_642_, 2, v_a_638_);
v___x_643_ = lean_apply_2(v_inst_637_, lean_box(0), v___x_642_);
v___x_644_ = lean_apply_4(v_toBind_640_, lean_box(0), lean_box(0), v___x_643_, v___f_641_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___boxed(lean_object* v_inst_645_, lean_object* v_inst_646_, lean_object* v_a_647_){
_start:
{
lean_object* v_res_648_; 
v_res_648_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg(v_inst_645_, v_inst_646_, v_a_647_);
lean_dec(v_a_647_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27(lean_object* v_m_649_, lean_object* v_00_u03b1_650_, lean_object* v_inst_651_, lean_object* v_inst_652_, lean_object* v_a_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg(v_inst_651_, v_inst_652_, v_a_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___boxed(lean_object* v_m_655_, lean_object* v_00_u03b1_656_, lean_object* v_inst_657_, lean_object* v_inst_658_, lean_object* v_a_659_){
_start:
{
lean_object* v_res_660_; 
v_res_660_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27(v_m_655_, v_00_u03b1_656_, v_inst_657_, v_inst_658_, v_a_659_);
lean_dec(v_a_659_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg(lean_object* v_a_661_){
_start:
{
lean_object* v___x_663_; lean_object* v_values_664_; lean_object* v_consumers_665_; uint8_t v_closed_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_686_; 
v___x_663_ = lean_st_ref_get(v_a_661_);
v_values_664_ = lean_ctor_get(v___x_663_, 0);
v_consumers_665_ = lean_ctor_get(v___x_663_, 1);
v_closed_666_ = lean_ctor_get_uint8(v___x_663_, sizeof(void*)*2);
v_isSharedCheck_686_ = !lean_is_exclusive(v___x_663_);
if (v_isSharedCheck_686_ == 0)
{
v___x_668_ = v___x_663_;
v_isShared_669_ = v_isSharedCheck_686_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_consumers_665_);
lean_inc(v_values_664_);
lean_dec(v___x_663_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_686_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_670_; 
v___x_670_ = l_Std_Queue_dequeue_x3f___redArg(v_values_664_);
if (!lean_is_scalar(v___x_670_))
{
lean_object* v_val_672_; lean_object* v___x_674_; uint8_t v_isShared_675_; uint8_t v_isSharedCheck_685_; 
v_val_672_ = lean_ctor_get(v___x_670_, 0);
v_isSharedCheck_685_ = !lean_is_exclusive(v___x_670_);
if (v_isSharedCheck_685_ == 0)
{
v___x_674_ = v___x_670_;
v_isShared_675_ = v_isSharedCheck_685_;
goto v_resetjp_673_;
}
else
{
lean_inc(v_val_672_);
lean_dec(v___x_670_);
v___x_674_ = lean_box(0);
v_isShared_675_ = v_isSharedCheck_685_;
goto v_resetjp_673_;
}
v_resetjp_673_:
{
lean_object* v_fst_676_; lean_object* v_snd_677_; lean_object* v___x_679_; 
v_fst_676_ = lean_ctor_get(v_val_672_, 0);
lean_inc(v_fst_676_);
v_snd_677_ = lean_ctor_get(v_val_672_, 1);
lean_inc(v_snd_677_);
lean_dec(v_val_672_);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 0, v_snd_677_);
v___x_679_ = v___x_668_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_snd_677_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v_consumers_665_);
lean_ctor_set_uint8(v_reuseFailAlloc_684_, sizeof(void*)*2, v_closed_666_);
v___x_679_ = v_reuseFailAlloc_684_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
lean_object* v___x_680_; lean_object* v___x_682_; 
v___x_680_ = lean_st_ref_swap(v_a_661_, v___x_679_);
lean_dec(v___x_680_);
if (v_isShared_675_ == 0)
{
lean_ctor_set(v___x_674_, 0, v_fst_676_);
v___x_682_ = v___x_674_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_fst_676_);
v___x_682_ = v_reuseFailAlloc_683_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
return v___x_682_;
}
}
}
}
else
{
lean_object* v___x_671_; 
lean_del_object(v___x_668_);
lean_dec_ref(v_consumers_665_);
v___x_671_ = lean_box(0);
return v___x_671_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg___boxed(lean_object* v_a_687_, lean_object* v___y_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg(v_a_687_);
lean_dec(v_a_687_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0(lean_object* v_00_u03b1_690_, lean_object* v_a_691_){
_start:
{
lean_object* v___x_693_; 
v___x_693_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg(v_a_691_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___boxed(lean_object* v_00_u03b1_694_, lean_object* v_a_695_, lean_object* v___y_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0(v_00_u03b1_694_, v_a_695_);
lean_dec(v_a_695_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg(lean_object* v_ch_699_){
_start:
{
lean_object* v___f_701_; lean_object* v___x_702_; 
v___f_701_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg___closed__0));
v___x_702_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_699_, v___f_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg___boxed(lean_object* v_ch_703_, lean_object* v_a_704_){
_start:
{
lean_object* v_res_705_; 
v_res_705_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg(v_ch_703_);
return v_res_705_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv(lean_object* v_00_u03b1_706_, lean_object* v_ch_707_){
_start:
{
lean_object* v___x_709_; 
v___x_709_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg(v_ch_707_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___boxed(lean_object* v_00_u03b1_710_, lean_object* v_ch_711_, lean_object* v_a_712_){
_start:
{
lean_object* v_res_713_; 
v_res_713_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv(v_00_u03b1_710_, v_ch_711_);
return v_res_713_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0(lean_object* v_val_714_, lean_object* v_x_715_){
_start:
{
if (!lean_is_scalar(v_x_715_))
{
lean_object* v_val_716_; 
v_val_716_ = lean_ctor_get(v_x_715_, 0);
lean_inc(v_val_716_);
return v_val_716_;
}
else
{
lean_inc(v_val_714_);
return v_val_714_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0___boxed(lean_object* v_val_717_, lean_object* v_x_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0(v_val_717_, v_x_718_);
lean_dec(v_x_718_);
lean_dec(v_val_717_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__1(lean_object* v___y_720_){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_spec__0___redArg(v___y_720_);
if (!lean_is_scalar(v___x_722_))
{
lean_object* v___x_746_; 
v___x_746_ = lean_task_pure(v___x_722_);
return v___x_746_;
}
else
{
lean_object* v___f_723_; lean_object* v___x_724_; uint8_t v_closed_725_; 
v___f_723_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_723_, 0, v___x_722_);
v___x_724_ = lean_st_ref_get(v___y_720_);
v_closed_725_ = lean_ctor_get_uint8(v___x_724_, sizeof(void*)*2);
lean_dec(v___x_724_);
if (v_closed_725_ == 0)
{
uint8_t v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v_values_729_; lean_object* v_consumers_730_; uint8_t v_closed_731_; lean_object* v___x_733_; uint8_t v_isShared_734_; uint8_t v_isSharedCheck_744_; 
v___x_726_ = 1;
v___x_727_ = lean_io_promise_new();
v___x_728_ = lean_st_ref_take(v___y_720_);
v_values_729_ = lean_ctor_get(v___x_728_, 0);
v_consumers_730_ = lean_ctor_get(v___x_728_, 1);
v_closed_731_ = lean_ctor_get_uint8(v___x_728_, sizeof(void*)*2);
v_isSharedCheck_744_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_744_ == 0)
{
v___x_733_ = v___x_728_;
v_isShared_734_ = v_isSharedCheck_744_;
goto v_resetjp_732_;
}
else
{
lean_inc(v_consumers_730_);
lean_inc(v_values_729_);
lean_dec(v___x_728_);
v___x_733_ = lean_box(0);
v_isShared_734_ = v_isSharedCheck_744_;
goto v_resetjp_732_;
}
v_resetjp_732_:
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_738_; 
lean_inc(v___x_727_);
v___x_735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_735_, 0, v___x_727_);
v___x_736_ = l_Std_Queue_enqueue___redArg(v___x_735_, v_consumers_730_);
if (v_isShared_734_ == 0)
{
lean_ctor_set(v___x_733_, 1, v___x_736_);
v___x_738_ = v___x_733_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v_values_729_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v___x_736_);
lean_ctor_set_uint8(v_reuseFailAlloc_743_, sizeof(void*)*2, v_closed_731_);
v___x_738_ = v_reuseFailAlloc_743_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_739_ = lean_st_ref_put(v___y_720_, v___x_738_);
v___x_740_ = lean_io_promise_result_opt(v___x_727_);
lean_dec(v___x_727_);
v___x_741_ = lean_unsigned_to_nat(0u);
v___x_742_ = lean_task_map(v___f_723_, v___x_740_, v___x_741_, v___x_726_);
return v___x_742_;
}
}
}
else
{
lean_object* v___x_745_; 
lean_dec_ref(v___f_723_);
v___x_745_ = lean_task_pure(v___x_722_);
return v___x_745_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__1___boxed(lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v_res_749_; 
v_res_749_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__1(v___y_747_);
lean_dec(v___y_747_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg(lean_object* v_ch_751_){
_start:
{
lean_object* v___f_753_; lean_object* v___x_754_; 
v___f_753_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___closed__0));
v___x_754_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_751_, v___f_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___boxed(lean_object* v_ch_755_, lean_object* v_a_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg(v_ch_755_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv(lean_object* v_00_u03b1_758_, lean_object* v_ch_759_){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg(v_ch_759_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___boxed(lean_object* v_00_u03b1_762_, lean_object* v_ch_763_, lean_object* v_a_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv(v_00_u03b1_762_, v_ch_763_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0(lean_object* v_toApplicative_766_, lean_object* v_a_767_){
_start:
{
uint8_t v___y_769_; lean_object* v_values_773_; uint8_t v_closed_774_; uint8_t v___x_775_; 
v_values_773_ = lean_ctor_get(v_a_767_, 0);
v_closed_774_ = lean_ctor_get_uint8(v_a_767_, sizeof(void*)*2);
v___x_775_ = l_Std_Queue_isEmpty___redArg(v_values_773_);
if (v___x_775_ == 0)
{
uint8_t v___x_776_; 
v___x_776_ = 1;
v___y_769_ = v___x_776_;
goto v___jp_768_;
}
else
{
v___y_769_ = v_closed_774_;
goto v___jp_768_;
}
v___jp_768_:
{
lean_object* v_toPure_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
v_toPure_770_ = lean_ctor_get(v_toApplicative_766_, 1);
lean_inc(v_toPure_770_);
lean_dec_ref(v_toApplicative_766_);
v___x_771_ = lean_box(v___y_769_);
v___x_772_ = lean_apply_2(v_toPure_770_, lean_box(0), v___x_771_);
return v___x_772_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_777_, lean_object* v_a_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0(v_toApplicative_777_, v_a_778_);
lean_dec_ref(v_a_778_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg(lean_object* v_inst_780_, lean_object* v_inst_781_, lean_object* v_a_782_){
_start:
{
lean_object* v_toApplicative_783_; lean_object* v_toBind_784_; lean_object* v___f_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; 
v_toApplicative_783_ = lean_ctor_get(v_inst_780_, 0);
lean_inc_ref(v_toApplicative_783_);
v_toBind_784_ = lean_ctor_get(v_inst_780_, 1);
lean_inc(v_toBind_784_);
lean_dec_ref(v_inst_780_);
v___f_785_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_785_, 0, v_toApplicative_783_);
lean_inc(v_a_782_);
v___x_786_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_786_, 0, lean_box(0));
lean_closure_set(v___x_786_, 1, lean_box(0));
lean_closure_set(v___x_786_, 2, v_a_782_);
v___x_787_ = lean_apply_2(v_inst_781_, lean_box(0), v___x_786_);
v___x_788_ = lean_apply_4(v_toBind_784_, lean_box(0), lean_box(0), v___x_787_, v___f_785_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___boxed(lean_object* v_inst_789_, lean_object* v_inst_790_, lean_object* v_a_791_){
_start:
{
lean_object* v_res_792_; 
v_res_792_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg(v_inst_789_, v_inst_790_, v_a_791_);
lean_dec(v_a_791_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27(lean_object* v_m_793_, lean_object* v_00_u03b1_794_, lean_object* v_inst_795_, lean_object* v_inst_796_, lean_object* v_a_797_){
_start:
{
lean_object* v_toApplicative_798_; lean_object* v_toBind_799_; lean_object* v___f_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v_toApplicative_798_ = lean_ctor_get(v_inst_795_, 0);
lean_inc_ref(v_toApplicative_798_);
v_toBind_799_ = lean_ctor_get(v_inst_795_, 1);
lean_inc(v_toBind_799_);
lean_dec_ref(v_inst_795_);
v___f_800_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_800_, 0, v_toApplicative_798_);
lean_inc(v_a_797_);
v___x_801_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_801_, 0, lean_box(0));
lean_closure_set(v___x_801_, 1, lean_box(0));
lean_closure_set(v___x_801_, 2, v_a_797_);
v___x_802_ = lean_apply_2(v_inst_796_, lean_box(0), v___x_801_);
v___x_803_ = lean_apply_4(v_toBind_799_, lean_box(0), lean_box(0), v___x_802_, v___f_800_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27___boxed(lean_object* v_m_804_, lean_object* v_00_u03b1_805_, lean_object* v_inst_806_, lean_object* v_inst_807_, lean_object* v_a_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvReady_x27(v_m_804_, v_00_u03b1_805_, v_inst_806_, v_inst_807_, v_a_808_);
lean_dec(v_a_808_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0(lean_object* v_fst_810_, lean_object* v_x_811_){
_start:
{
if (lean_ptr_tag(v_x_811_) == 0)
{
lean_object* v_a_813_; lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_821_; 
lean_dec(v_fst_810_);
v_a_813_ = lean_ctor_get(v_x_811_, 0);
v_isSharedCheck_821_ = !lean_is_exclusive(v_x_811_);
if (v_isSharedCheck_821_ == 0)
{
v___x_815_ = v_x_811_;
v_isShared_816_ = v_isSharedCheck_821_;
goto v_resetjp_814_;
}
else
{
lean_inc(v_a_813_);
lean_dec(v_x_811_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_821_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v___x_818_; 
if (v_isShared_816_ == 0)
{
v___x_818_ = v___x_815_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_a_813_);
v___x_818_ = v_reuseFailAlloc_820_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
lean_object* v___x_819_; 
v___x_819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
return v___x_819_;
}
}
}
else
{
lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_830_; 
v_isSharedCheck_830_ = !lean_is_exclusive(v_x_811_);
if (v_isSharedCheck_830_ == 0)
{
lean_object* v_unused_831_; 
v_unused_831_ = lean_ctor_get(v_x_811_, 0);
lean_dec(v_unused_831_);
v___x_823_ = v_x_811_;
v_isShared_824_ = v_isSharedCheck_830_;
goto v_resetjp_822_;
}
else
{
lean_dec(v_x_811_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_830_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_825_; lean_object* v___x_827_; 
v___x_825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_825_, 0, v_fst_810_);
if (v_isShared_824_ == 0)
{
lean_ctor_set(v___x_823_, 0, v___x_825_);
v___x_827_ = v___x_823_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_825_);
v___x_827_ = v_reuseFailAlloc_829_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
lean_object* v___x_828_; 
v___x_828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_828_, 0, v___x_827_);
return v___x_828_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0___boxed(lean_object* v_fst_832_, lean_object* v_x_833_, lean_object* v___y_834_){
_start:
{
lean_object* v_res_835_; 
v_res_835_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0(v_fst_832_, v_x_833_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1(lean_object* v_a_844_, lean_object* v_x_845_){
_start:
{
if (lean_ptr_tag(v_x_845_) == 0)
{
lean_object* v_a_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_855_; 
v_a_847_ = lean_ctor_get(v_x_845_, 0);
v_isSharedCheck_855_ = !lean_is_exclusive(v_x_845_);
if (v_isSharedCheck_855_ == 0)
{
v___x_849_ = v_x_845_;
v_isShared_850_ = v_isSharedCheck_855_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_a_847_);
lean_dec(v_x_845_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_855_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___x_852_; 
if (v_isShared_850_ == 0)
{
v___x_852_ = v___x_849_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_a_847_);
v___x_852_ = v_reuseFailAlloc_854_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
lean_object* v___x_853_; 
v___x_853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
return v___x_853_;
}
}
}
else
{
lean_object* v_a_856_; lean_object* v_values_857_; lean_object* v_consumers_858_; uint8_t v_closed_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_877_; 
v_a_856_ = lean_ctor_get(v_x_845_, 0);
lean_inc(v_a_856_);
lean_dec_ref_known(v_x_845_, 1);
v_values_857_ = lean_ctor_get(v_a_856_, 0);
v_consumers_858_ = lean_ctor_get(v_a_856_, 1);
v_closed_859_ = lean_ctor_get_uint8(v_a_856_, sizeof(void*)*2);
v_isSharedCheck_877_ = !lean_is_exclusive(v_a_856_);
if (v_isSharedCheck_877_ == 0)
{
v___x_861_ = v_a_856_;
v_isShared_862_ = v_isSharedCheck_877_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_consumers_858_);
lean_inc(v_values_857_);
lean_dec(v_a_856_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_877_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_863_; 
v___x_863_ = l_Std_Queue_dequeue_x3f___redArg(v_values_857_);
if (!lean_is_scalar(v___x_863_))
{
lean_object* v_val_865_; lean_object* v_fst_866_; lean_object* v_snd_867_; lean_object* v___f_868_; lean_object* v___x_870_; 
v_val_865_ = lean_ctor_get(v___x_863_, 0);
lean_inc(v_val_865_);
lean_dec_ref_known(v___x_863_, 1);
v_fst_866_ = lean_ctor_get(v_val_865_, 0);
lean_inc(v_fst_866_);
v_snd_867_ = lean_ctor_get(v_val_865_, 1);
lean_inc(v_snd_867_);
lean_dec(v_val_865_);
v___f_868_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_868_, 0, v_fst_866_);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 0, v_snd_867_);
v___x_870_ = v___x_861_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_snd_867_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v_consumers_858_);
lean_ctor_set_uint8(v_reuseFailAlloc_876_, sizeof(void*)*2, v_closed_859_);
v___x_870_ = v_reuseFailAlloc_876_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
lean_object* v___x_871_; uint8_t v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_871_ = lean_unsigned_to_nat(0u);
v___x_872_ = 0;
v___x_873_ = lean_st_ref_swap(v_a_844_, v___x_870_);
lean_dec(v___x_873_);
v___x_874_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
v___x_875_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_871_, v___x_872_, v___x_874_, v___f_868_);
return v___x_875_;
}
}
else
{
lean_object* v___x_864_; 
lean_del_object(v___x_861_);
lean_dec_ref(v_consumers_858_);
v___x_864_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__1));
return v___x_864_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___boxed(lean_object* v_a_878_, lean_object* v_x_879_, lean_object* v___y_880_){
_start:
{
lean_object* v_res_881_; 
v_res_881_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1(v_a_878_, v_x_879_);
lean_dec(v_a_878_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(lean_object* v_a_882_){
_start:
{
lean_object* v___f_884_; lean_object* v___x_885_; uint8_t v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
lean_inc(v_a_882_);
v___f_884_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_884_, 0, v_a_882_);
v___x_885_ = lean_unsigned_to_nat(0u);
v___x_886_ = 0;
v___x_887_ = lean_st_ref_get(v_a_882_);
v___x_888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
v___x_889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
v___x_890_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_885_, v___x_886_, v___x_889_, v___f_884_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___boxed(lean_object* v_a_891_, lean_object* v___y_892_){
_start:
{
lean_object* v_res_893_; 
v_res_893_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(v_a_891_);
lean_dec(v_a_891_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0(lean_object* v_00_u03b1_894_, lean_object* v_a_895_){
_start:
{
lean_object* v___x_897_; 
v___x_897_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(v_a_895_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_898_, lean_object* v_a_899_, lean_object* v___y_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0(v_00_u03b1_898_, v_a_899_);
lean_dec(v_a_899_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0(lean_object* v_promise_902_, lean_object* v_x_903_){
_start:
{
if (lean_ptr_tag(v_x_903_) == 0)
{
lean_object* v_a_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_913_; 
v_a_905_ = lean_ctor_get(v_x_903_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v_x_903_);
if (v_isSharedCheck_913_ == 0)
{
v___x_907_ = v_x_903_;
v_isShared_908_ = v_isSharedCheck_913_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_a_905_);
lean_dec(v_x_903_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_913_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___x_910_; 
if (v_isShared_908_ == 0)
{
v___x_910_ = v___x_907_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_a_905_);
v___x_910_ = v_reuseFailAlloc_912_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
lean_object* v___x_911_; 
v___x_911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_911_, 0, v___x_910_);
return v___x_911_;
}
}
}
else
{
lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_914_ = lean_io_promise_resolve(v_x_903_, v_promise_902_);
v___x_915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
v___x_916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_916_, 0, v___x_915_);
return v___x_916_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0___boxed(lean_object* v_promise_917_, lean_object* v_x_918_, lean_object* v___y_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0(v_promise_917_, v_x_918_);
lean_dec(v_promise_917_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1(lean_object* v_lose_921_, lean_object* v___y_922_, lean_object* v___f_923_, lean_object* v_x_924_){
_start:
{
if (lean_ptr_tag(v_x_924_) == 0)
{
lean_object* v_a_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_934_; 
lean_dec_ref(v___f_923_);
lean_dec_ref(v_lose_921_);
v_a_926_ = lean_ctor_get(v_x_924_, 0);
v_isSharedCheck_934_ = !lean_is_exclusive(v_x_924_);
if (v_isSharedCheck_934_ == 0)
{
v___x_928_ = v_x_924_;
v_isShared_929_ = v_isSharedCheck_934_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_a_926_);
lean_dec(v_x_924_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_934_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_931_; 
if (v_isShared_929_ == 0)
{
v___x_931_ = v___x_928_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_a_926_);
v___x_931_ = v_reuseFailAlloc_933_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
lean_object* v___x_932_; 
v___x_932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
return v___x_932_;
}
}
}
else
{
lean_object* v_a_935_; uint8_t v___x_936_; 
v_a_935_ = lean_ctor_get(v_x_924_, 0);
lean_inc(v_a_935_);
lean_dec_ref_known(v_x_924_, 1);
v___x_936_ = lean_unbox(v_a_935_);
lean_dec(v_a_935_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; 
lean_dec_ref(v___f_923_);
lean_inc(v___y_922_);
v___x_937_ = lean_apply_2(v_lose_921_, v___y_922_, lean_box(0));
return v___x_937_;
}
else
{
lean_object* v___x_938_; uint8_t v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; 
lean_dec_ref(v_lose_921_);
v___x_938_ = lean_unsigned_to_nat(0u);
v___x_939_ = 0;
v___x_940_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(v___y_922_);
v___x_941_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_938_, v___x_939_, v___x_940_, v___f_923_);
return v___x_941_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1___boxed(lean_object* v_lose_942_, lean_object* v___y_943_, lean_object* v___f_944_, lean_object* v_x_945_, lean_object* v___y_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1(v_lose_942_, v___y_943_, v___f_944_, v_x_945_);
lean_dec(v___y_943_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg(lean_object* v_w_948_, lean_object* v_lose_949_, lean_object* v___y_950_){
_start:
{
lean_object* v_finished_952_; lean_object* v_promise_953_; lean_object* v___f_954_; lean_object* v___f_955_; lean_object* v___x_956_; uint8_t v___x_957_; lean_object* v___x_958_; uint8_t v___y_960_; uint8_t v___x_968_; 
v_finished_952_ = lean_ctor_get(v_w_948_, 0);
lean_inc(v_finished_952_);
v_promise_953_ = lean_ctor_get(v_w_948_, 1);
lean_inc(v_promise_953_);
lean_dec_ref(v_w_948_);
v___f_954_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_954_, 0, v_promise_953_);
lean_inc(v___y_950_);
v___f_955_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_955_, 0, v_lose_949_);
lean_closure_set(v___f_955_, 1, v___y_950_);
lean_closure_set(v___f_955_, 2, v___f_954_);
v___x_956_ = lean_unsigned_to_nat(0u);
v___x_957_ = 0;
v___x_958_ = lean_st_ref_take(v_finished_952_);
v___x_968_ = lean_unbox(v___x_958_);
lean_dec(v___x_958_);
if (v___x_968_ == 0)
{
uint8_t v___x_969_; 
v___x_969_ = 1;
v___y_960_ = v___x_969_;
goto v___jp_959_;
}
else
{
v___y_960_ = v___x_957_;
goto v___jp_959_;
}
v___jp_959_:
{
uint8_t v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_961_ = 1;
v___x_962_ = lean_box(v___x_961_);
v___x_963_ = lean_st_ref_put(v_finished_952_, v___x_962_);
lean_dec(v_finished_952_);
v___x_964_ = lean_box(v___y_960_);
v___x_965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_965_, 0, v___x_964_);
v___x_966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
v___x_967_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_956_, v___x_957_, v___x_966_, v___f_955_);
return v___x_967_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___boxed(lean_object* v_w_970_, lean_object* v_lose_971_, lean_object* v___y_972_, lean_object* v___y_973_){
_start:
{
lean_object* v_res_974_; 
v_res_974_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg(v_w_970_, v_lose_971_, v___y_972_);
lean_dec(v___y_972_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1(lean_object* v_00_u03b1_975_, lean_object* v_w_976_, lean_object* v_lose_977_, lean_object* v___y_978_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg(v_w_976_, v_lose_977_, v___y_978_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___boxed(lean_object* v_00_u03b1_981_, lean_object* v_w_982_, lean_object* v_lose_983_, lean_object* v___y_984_, lean_object* v___y_985_){
_start:
{
lean_object* v_res_986_; 
v_res_986_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1(v_00_u03b1_981_, v_w_982_, v_lose_983_, v___y_984_);
lean_dec(v___y_984_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__0(lean_object* v___y_987_){
_start:
{
if (lean_ptr_tag(v___y_987_) == 0)
{
lean_object* v_a_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_995_; 
v_a_988_ = lean_ctor_get(v___y_987_, 0);
v_isSharedCheck_995_ = !lean_is_exclusive(v___y_987_);
if (v_isSharedCheck_995_ == 0)
{
v___x_990_ = v___y_987_;
v_isShared_991_ = v_isSharedCheck_995_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_a_988_);
lean_dec(v___y_987_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_995_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_993_; 
if (v_isShared_991_ == 0)
{
v___x_993_ = v___x_990_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_994_; 
v_reuseFailAlloc_994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_994_, 0, v_a_988_);
v___x_993_ = v_reuseFailAlloc_994_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
return v___x_993_;
}
}
}
else
{
lean_object* v_a_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1004_; 
v_a_996_ = lean_ctor_get(v___y_987_, 0);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___y_987_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_998_ = v___y_987_;
v_isShared_999_ = v_isSharedCheck_1004_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_a_996_);
lean_dec(v___y_987_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1004_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v_fst_1000_; lean_object* v___x_1002_; 
v_fst_1000_ = lean_ctor_get(v_a_996_, 0);
lean_inc(v_fst_1000_);
lean_dec(v_a_996_);
if (v_isShared_999_ == 0)
{
lean_ctor_set(v___x_998_, 0, v_fst_1000_);
v___x_1002_ = v___x_998_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_fst_1000_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1(lean_object* v_mutex_1005_, lean_object* v_x_1006_){
_start:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1008_ = lean_io_basemutex_unlock(v_mutex_1005_);
v___x_1009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1008_);
v___x_1010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1___boxed(lean_object* v_mutex_1011_, lean_object* v_x_1012_, lean_object* v___y_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1(v_mutex_1011_, v_x_1012_);
lean_dec(v_x_1012_);
lean_dec(v_mutex_1011_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2(lean_object* v_k_1015_, lean_object* v_ref_1016_, lean_object* v_x_1017_){
_start:
{
if (lean_ptr_tag(v_x_1017_) == 0)
{
lean_object* v_a_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1027_; 
lean_dec(v_ref_1016_);
lean_dec_ref(v_k_1015_);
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
lean_object* v___x_1028_; 
lean_dec_ref_known(v_x_1017_, 1);
v___x_1028_ = lean_apply_2(v_k_1015_, v_ref_1016_, lean_box(0));
return v___x_1028_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2___boxed(lean_object* v_k_1029_, lean_object* v_ref_1030_, lean_object* v_x_1031_, lean_object* v___y_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2(v_k_1029_, v_ref_1030_, v_x_1031_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3(lean_object* v_mutex_1034_, lean_object* v___f_1035_){
_start:
{
lean_object* v___x_1037_; uint8_t v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1037_ = lean_unsigned_to_nat(0u);
v___x_1038_ = 0;
v___x_1039_ = lean_io_basemutex_lock(v_mutex_1034_);
v___x_1040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1039_);
v___x_1041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1040_);
v___x_1042_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1037_, v___x_1038_, v___x_1041_, v___f_1035_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3___boxed(lean_object* v_mutex_1043_, lean_object* v___f_1044_, lean_object* v___y_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3(v_mutex_1043_, v___f_1044_);
lean_dec(v_mutex_1043_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(lean_object* v_mutex_1048_, lean_object* v_k_1049_){
_start:
{
lean_object* v_ref_1051_; lean_object* v_mutex_1052_; lean_object* v___f_1053_; lean_object* v___f_1054_; lean_object* v___f_1055_; lean_object* v___f_1056_; lean_object* v___x_1057_; uint8_t v___x_1058_; lean_object* v___x_1059_; lean_object* v___y_1061_; 
v_ref_1051_ = lean_ctor_get(v_mutex_1048_, 0);
lean_inc(v_ref_1051_);
v_mutex_1052_ = lean_ctor_get(v_mutex_1048_, 1);
lean_inc_n(v_mutex_1052_, 2);
lean_dec_ref(v_mutex_1048_);
v___f_1053_ = ((lean_object*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___closed__0));
v___f_1054_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1054_, 0, v_mutex_1052_);
v___f_1055_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1055_, 0, v_k_1049_);
lean_closure_set(v___f_1055_, 1, v_ref_1051_);
v___f_1056_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_1056_, 0, v_mutex_1052_);
lean_closure_set(v___f_1056_, 1, v___f_1055_);
v___x_1057_ = lean_unsigned_to_nat(0u);
v___x_1058_ = 0;
v___x_1059_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_1056_, v___f_1054_, v___x_1057_, v___x_1058_);
if (lean_ptr_tag(v___x_1059_) == 0)
{
lean_object* v_a_1063_; 
v_a_1063_ = lean_ctor_get(v___x_1059_, 0);
lean_inc(v_a_1063_);
lean_dec_ref_known(v___x_1059_, 1);
if (lean_obj_tag(v_a_1063_) == 0)
{
lean_object* v_a_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1071_; 
v_a_1064_ = lean_ctor_get(v_a_1063_, 0);
v_isSharedCheck_1071_ = !lean_is_exclusive(v_a_1063_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1066_ = v_a_1063_;
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_a_1064_);
lean_dec(v_a_1063_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1069_; 
if (v_isShared_1067_ == 0)
{
v___x_1069_ = v___x_1066_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_a_1064_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
v___y_1061_ = v___x_1069_;
goto v___jp_1060_;
}
}
}
else
{
lean_object* v_a_1072_; lean_object* v___x_1074_; uint8_t v_isShared_1075_; uint8_t v_isSharedCheck_1080_; 
v_a_1072_ = lean_ctor_get(v_a_1063_, 0);
v_isSharedCheck_1080_ = !lean_is_exclusive(v_a_1063_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1074_ = v_a_1063_;
v_isShared_1075_ = v_isSharedCheck_1080_;
goto v_resetjp_1073_;
}
else
{
lean_inc(v_a_1072_);
lean_dec(v_a_1063_);
v___x_1074_ = lean_box(0);
v_isShared_1075_ = v_isSharedCheck_1080_;
goto v_resetjp_1073_;
}
v_resetjp_1073_:
{
lean_object* v_fst_1076_; lean_object* v___x_1078_; 
v_fst_1076_ = lean_ctor_get(v_a_1072_, 0);
lean_inc(v_fst_1076_);
lean_dec(v_a_1072_);
if (v_isShared_1075_ == 0)
{
lean_ctor_set(v___x_1074_, 0, v_fst_1076_);
v___x_1078_ = v___x_1074_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_fst_1076_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
v___y_1061_ = v___x_1078_;
goto v___jp_1060_;
}
}
}
}
else
{
lean_object* v_a_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1089_; 
v_a_1081_ = lean_ctor_get(v___x_1059_, 0);
v_isSharedCheck_1089_ = !lean_is_exclusive(v___x_1059_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_1083_ = v___x_1059_;
v_isShared_1084_ = v_isSharedCheck_1089_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_a_1081_);
lean_dec(v___x_1059_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1089_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1085_; lean_object* v___x_1087_; 
v___x_1085_ = lean_task_map(v___f_1053_, v_a_1081_, v___x_1057_, v___x_1058_);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 0, v___x_1085_);
v___x_1087_ = v___x_1083_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v___x_1085_);
v___x_1087_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
return v___x_1087_;
}
}
}
v___jp_1060_:
{
lean_object* v___x_1062_; 
v___x_1062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1062_, 0, v___y_1061_);
return v___x_1062_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg___boxed(lean_object* v_mutex_1090_, lean_object* v_k_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v_res_1093_; 
v_res_1093_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(v_mutex_1090_, v_k_1091_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2(lean_object* v_00_u03b1_1094_, lean_object* v_00_u03b2_1095_, lean_object* v_mutex_1096_, lean_object* v_k_1097_){
_start:
{
lean_object* v___x_1099_; 
v___x_1099_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(v_mutex_1096_, v_k_1097_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed(lean_object* v_00_u03b1_1100_, lean_object* v_00_u03b2_1101_, lean_object* v_mutex_1102_, lean_object* v_k_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2(v_00_u03b1_1100_, v_00_u03b2_1101_, v_mutex_1102_, v_k_1103_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__0(lean_object* v_x_1106_){
_start:
{
if (lean_ptr_tag(v_x_1106_) == 0)
{
lean_object* v_a_1108_; lean_object* v___x_1110_; uint8_t v_isShared_1111_; uint8_t v_isSharedCheck_1116_; 
v_a_1108_ = lean_ctor_get(v_x_1106_, 0);
v_isSharedCheck_1116_ = !lean_is_exclusive(v_x_1106_);
if (v_isSharedCheck_1116_ == 0)
{
v___x_1110_ = v_x_1106_;
v_isShared_1111_ = v_isSharedCheck_1116_;
goto v_resetjp_1109_;
}
else
{
lean_inc(v_a_1108_);
lean_dec(v_x_1106_);
v___x_1110_ = lean_box(0);
v_isShared_1111_ = v_isSharedCheck_1116_;
goto v_resetjp_1109_;
}
v_resetjp_1109_:
{
lean_object* v___x_1113_; 
if (v_isShared_1111_ == 0)
{
v___x_1113_ = v___x_1110_;
goto v_reusejp_1112_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_a_1108_);
v___x_1113_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1112_;
}
v_reusejp_1112_:
{
lean_object* v___x_1114_; 
v___x_1114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1114_, 0, v___x_1113_);
return v___x_1114_;
}
}
}
else
{
lean_object* v_a_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1126_; 
v_a_1117_ = lean_ctor_get(v_x_1106_, 0);
v_isSharedCheck_1126_ = !lean_is_exclusive(v_x_1106_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1119_ = v_x_1106_;
v_isShared_1120_ = v_isSharedCheck_1126_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_a_1117_);
lean_dec(v_x_1106_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1126_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___x_1121_; lean_object* v___x_1123_; 
v___x_1121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1121_, 0, v_a_1117_);
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 0, v___x_1121_);
v___x_1123_ = v___x_1119_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v___x_1121_);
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
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__0___boxed(lean_object* v_x_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v_res_1129_; 
v_res_1129_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__0(v_x_1127_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__1(lean_object* v_x_1130_){
_start:
{
uint8_t v___y_1133_; 
if (lean_ptr_tag(v_x_1130_) == 0)
{
lean_object* v_a_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1145_; 
v_a_1137_ = lean_ctor_get(v_x_1130_, 0);
v_isSharedCheck_1145_ = !lean_is_exclusive(v_x_1130_);
if (v_isSharedCheck_1145_ == 0)
{
v___x_1139_ = v_x_1130_;
v_isShared_1140_ = v_isSharedCheck_1145_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_a_1137_);
lean_dec(v_x_1130_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1145_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
lean_object* v___x_1142_; 
if (v_isShared_1140_ == 0)
{
v___x_1142_ = v___x_1139_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v_a_1137_);
v___x_1142_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
lean_object* v___x_1143_; 
v___x_1143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1142_);
return v___x_1143_;
}
}
}
else
{
lean_object* v_a_1146_; lean_object* v_values_1147_; uint8_t v_closed_1148_; uint8_t v___x_1149_; 
v_a_1146_ = lean_ctor_get(v_x_1130_, 0);
lean_inc(v_a_1146_);
lean_dec_ref_known(v_x_1130_, 1);
v_values_1147_ = lean_ctor_get(v_a_1146_, 0);
lean_inc_ref(v_values_1147_);
v_closed_1148_ = lean_ctor_get_uint8(v_a_1146_, sizeof(void*)*2);
lean_dec(v_a_1146_);
v___x_1149_ = l_Std_Queue_isEmpty___redArg(v_values_1147_);
lean_dec_ref(v_values_1147_);
if (v___x_1149_ == 0)
{
uint8_t v___x_1150_; 
v___x_1150_ = 1;
v___y_1133_ = v___x_1150_;
goto v___jp_1132_;
}
else
{
v___y_1133_ = v_closed_1148_;
goto v___jp_1132_;
}
}
v___jp_1132_:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1134_ = lean_box(v___y_1133_);
v___x_1135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1134_);
v___x_1136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1136_, 0, v___x_1135_);
return v___x_1136_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__1___boxed(lean_object* v_x_1151_, lean_object* v___y_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__1(v_x_1151_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__2(lean_object* v___x_1154_, lean_object* v___y_1155_){
_start:
{
lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1154_);
v___x_1158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__2___boxed(lean_object* v___x_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
lean_object* v_res_1162_; 
v_res_1162_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__2(v___x_1159_, v___y_1160_);
lean_dec(v___y_1160_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3(lean_object* v___y_1165_, lean_object* v_waiter_1166_, lean_object* v_x_1167_){
_start:
{
if (lean_ptr_tag(v_x_1167_) == 0)
{
lean_object* v_a_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1177_; 
lean_dec_ref(v_waiter_1166_);
v_a_1169_ = lean_ctor_get(v_x_1167_, 0);
v_isSharedCheck_1177_ = !lean_is_exclusive(v_x_1167_);
if (v_isSharedCheck_1177_ == 0)
{
v___x_1171_ = v_x_1167_;
v_isShared_1172_ = v_isSharedCheck_1177_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_a_1169_);
lean_dec(v_x_1167_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1177_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1174_; 
if (v_isShared_1172_ == 0)
{
v___x_1174_ = v___x_1171_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v_a_1169_);
v___x_1174_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
lean_object* v___x_1175_; 
v___x_1175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
return v___x_1175_;
}
}
}
else
{
lean_object* v_a_1178_; uint8_t v___x_1179_; 
v_a_1178_ = lean_ctor_get(v_x_1167_, 0);
lean_inc(v_a_1178_);
lean_dec_ref_known(v_x_1167_, 1);
v___x_1179_ = lean_unbox(v_a_1178_);
lean_dec(v_a_1178_);
if (v___x_1179_ == 0)
{
lean_object* v___x_1180_; lean_object* v_values_1181_; lean_object* v_consumers_1182_; uint8_t v_closed_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1194_; 
v___x_1180_ = lean_st_ref_take(v___y_1165_);
v_values_1181_ = lean_ctor_get(v___x_1180_, 0);
v_consumers_1182_ = lean_ctor_get(v___x_1180_, 1);
v_closed_1183_ = lean_ctor_get_uint8(v___x_1180_, sizeof(void*)*2);
v_isSharedCheck_1194_ = !lean_is_exclusive(v___x_1180_);
if (v_isSharedCheck_1194_ == 0)
{
v___x_1185_ = v___x_1180_;
v_isShared_1186_ = v_isSharedCheck_1194_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_consumers_1182_);
lean_inc(v_values_1181_);
lean_dec(v___x_1180_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1194_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1190_; 
v___x_1187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1187_, 0, v_waiter_1166_);
v___x_1188_ = l_Std_Queue_enqueue___redArg(v___x_1187_, v_consumers_1182_);
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 1, v___x_1188_);
v___x_1190_ = v___x_1185_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1193_; 
v_reuseFailAlloc_1193_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1193_, 0, v_values_1181_);
lean_ctor_set(v_reuseFailAlloc_1193_, 1, v___x_1188_);
lean_ctor_set_uint8(v_reuseFailAlloc_1193_, sizeof(void*)*2, v_closed_1183_);
v___x_1190_ = v_reuseFailAlloc_1193_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = lean_st_ref_put(v___y_1165_, v___x_1190_);
v___x_1192_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_1192_;
}
}
}
else
{
lean_object* v_lose_1195_; lean_object* v___x_1196_; 
v_lose_1195_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___closed__0));
v___x_1196_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg(v_waiter_1166_, v_lose_1195_, v___y_1165_);
return v___x_1196_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___boxed(lean_object* v___y_1197_, lean_object* v_waiter_1198_, lean_object* v_x_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v_res_1201_; 
v_res_1201_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3(v___y_1197_, v_waiter_1198_, v_x_1199_);
lean_dec(v___y_1197_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4(lean_object* v_waiter_1202_, lean_object* v___f_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v___f_1206_; lean_object* v___x_1207_; uint8_t v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; 
lean_inc(v___y_1204_);
v___f_1206_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_1206_, 0, v___y_1204_);
lean_closure_set(v___f_1206_, 1, v_waiter_1202_);
v___x_1207_ = lean_unsigned_to_nat(0u);
v___x_1208_ = 0;
v___x_1209_ = lean_st_ref_get(v___y_1204_);
v___x_1210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
v___x_1211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1210_);
v___x_1212_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1207_, v___x_1208_, v___x_1211_, v___f_1203_);
v___x_1213_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1207_, v___x_1208_, v___x_1212_, v___f_1206_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4___boxed(lean_object* v_waiter_1214_, lean_object* v___f_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v_res_1218_; 
v_res_1218_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4(v_waiter_1214_, v___f_1215_, v___y_1216_);
lean_dec(v___y_1216_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5(lean_object* v___f_1219_, lean_object* v_ch_1220_, lean_object* v_waiter_1221_){
_start:
{
lean_object* v___f_1223_; lean_object* v___x_1224_; 
v___f_1223_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_1223_, 0, v_waiter_1221_);
lean_closure_set(v___f_1223_, 1, v___f_1219_);
v___x_1224_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(v_ch_1220_, v___f_1223_);
return v___x_1224_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5___boxed(lean_object* v___f_1225_, lean_object* v_ch_1226_, lean_object* v_waiter_1227_, lean_object* v___y_1228_){
_start:
{
lean_object* v_res_1229_; 
v_res_1229_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5(v___f_1225_, v_ch_1226_, v_waiter_1227_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7(lean_object* v___y_1234_, lean_object* v___f_1235_, lean_object* v_x_1236_){
_start:
{
if (lean_ptr_tag(v_x_1236_) == 0)
{
lean_object* v_a_1238_; lean_object* v___x_1240_; uint8_t v_isShared_1241_; uint8_t v_isSharedCheck_1246_; 
lean_dec_ref(v___f_1235_);
v_a_1238_ = lean_ctor_get(v_x_1236_, 0);
v_isSharedCheck_1246_ = !lean_is_exclusive(v_x_1236_);
if (v_isSharedCheck_1246_ == 0)
{
v___x_1240_ = v_x_1236_;
v_isShared_1241_ = v_isSharedCheck_1246_;
goto v_resetjp_1239_;
}
else
{
lean_inc(v_a_1238_);
lean_dec(v_x_1236_);
v___x_1240_ = lean_box(0);
v_isShared_1241_ = v_isSharedCheck_1246_;
goto v_resetjp_1239_;
}
v_resetjp_1239_:
{
lean_object* v___x_1243_; 
if (v_isShared_1241_ == 0)
{
v___x_1243_ = v___x_1240_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v_a_1238_);
v___x_1243_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
lean_object* v___x_1244_; 
v___x_1244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1244_, 0, v___x_1243_);
return v___x_1244_;
}
}
}
else
{
lean_object* v_a_1247_; uint8_t v___x_1248_; 
v_a_1247_ = lean_ctor_get(v_x_1236_, 0);
lean_inc(v_a_1247_);
lean_dec_ref_known(v_x_1236_, 1);
v___x_1248_ = lean_unbox(v_a_1247_);
lean_dec(v_a_1247_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; 
lean_dec_ref(v___f_1235_);
v___x_1249_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__1));
return v___x_1249_;
}
else
{
lean_object* v___x_1250_; uint8_t v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1250_ = lean_unsigned_to_nat(0u);
v___x_1251_ = 0;
v___x_1252_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg(v___y_1234_);
v___x_1253_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1250_, v___x_1251_, v___x_1252_, v___f_1235_);
return v___x_1253_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___boxed(lean_object* v___y_1254_, lean_object* v___f_1255_, lean_object* v_x_1256_, lean_object* v___y_1257_){
_start:
{
lean_object* v_res_1258_; 
v_res_1258_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7(v___y_1254_, v___f_1255_, v_x_1256_);
lean_dec(v___y_1254_);
return v_res_1258_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__6(lean_object* v___f_1259_, lean_object* v___f_1260_, lean_object* v___y_1261_){
_start:
{
lean_object* v___f_1263_; lean_object* v___x_1264_; uint8_t v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; 
lean_inc(v___y_1261_);
v___f_1263_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___boxed), 4, 2);
lean_closure_set(v___f_1263_, 0, v___y_1261_);
lean_closure_set(v___f_1263_, 1, v___f_1259_);
v___x_1264_ = lean_unsigned_to_nat(0u);
v___x_1265_ = 0;
v___x_1266_ = lean_st_ref_get(v___y_1261_);
v___x_1267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1267_, 0, v___x_1266_);
v___x_1268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1267_);
v___x_1269_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1264_, v___x_1265_, v___x_1268_, v___f_1260_);
v___x_1270_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1264_, v___x_1265_, v___x_1269_, v___f_1263_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__6___boxed(lean_object* v___f_1271_, lean_object* v___f_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v_res_1275_; 
v_res_1275_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__6(v___f_1271_, v___f_1272_, v___y_1273_);
lean_dec(v___y_1273_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8(lean_object* v_values_1276_, uint8_t v_closed_1277_, lean_object* v___y_1278_, lean_object* v_x_1279_){
_start:
{
if (lean_ptr_tag(v_x_1279_) == 0)
{
lean_object* v_a_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1289_; 
lean_dec_ref(v_values_1276_);
v_a_1281_ = lean_ctor_get(v_x_1279_, 0);
v_isSharedCheck_1289_ = !lean_is_exclusive(v_x_1279_);
if (v_isSharedCheck_1289_ == 0)
{
v___x_1283_ = v_x_1279_;
v_isShared_1284_ = v_isSharedCheck_1289_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_a_1281_);
lean_dec(v_x_1279_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1289_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v___x_1286_; 
if (v_isShared_1284_ == 0)
{
v___x_1286_ = v___x_1283_;
goto v_reusejp_1285_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v_a_1281_);
v___x_1286_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1285_;
}
v_reusejp_1285_:
{
lean_object* v___x_1287_; 
v___x_1287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
return v___x_1287_;
}
}
}
else
{
lean_object* v_a_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
v_a_1290_ = lean_ctor_get(v_x_1279_, 0);
lean_inc(v_a_1290_);
lean_dec_ref_known(v_x_1279_, 1);
v___x_1291_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1291_, 0, v_values_1276_);
lean_ctor_set(v___x_1291_, 1, v_a_1290_);
lean_ctor_set_uint8(v___x_1291_, sizeof(void*)*2, v_closed_1277_);
v___x_1292_ = lean_st_ref_swap(v___y_1278_, v___x_1291_);
lean_dec(v___x_1292_);
v___x_1293_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_1293_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8___boxed(lean_object* v_values_1294_, lean_object* v_closed_1295_, lean_object* v___y_1296_, lean_object* v_x_1297_, lean_object* v___y_1298_){
_start:
{
uint8_t v_closed_boxed_1299_; lean_object* v_res_1300_; 
v_closed_boxed_1299_ = lean_unbox(v_closed_1295_);
v_res_1300_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8(v_values_1294_, v_closed_boxed_1299_, v___y_1296_, v_x_1297_);
lean_dec(v___y_1296_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__0(lean_object* v_x_1301_){
_start:
{
if (lean_ptr_tag(v_x_1301_) == 0)
{
lean_object* v___x_1303_; 
v___x_1303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1303_, 0, v_x_1301_);
return v___x_1303_;
}
else
{
lean_object* v_a_1304_; lean_object* v___x_1306_; uint8_t v_isShared_1307_; uint8_t v_isSharedCheck_1313_; 
v_a_1304_ = lean_ctor_get(v_x_1301_, 0);
v_isSharedCheck_1313_ = !lean_is_exclusive(v_x_1301_);
if (v_isSharedCheck_1313_ == 0)
{
v___x_1306_ = v_x_1301_;
v_isShared_1307_ = v_isSharedCheck_1313_;
goto v_resetjp_1305_;
}
else
{
lean_inc(v_a_1304_);
lean_dec(v_x_1301_);
v___x_1306_ = lean_box(0);
v_isShared_1307_ = v_isSharedCheck_1313_;
goto v_resetjp_1305_;
}
v_resetjp_1305_:
{
lean_object* v___x_1308_; lean_object* v___x_1310_; 
v___x_1308_ = l_List_reverse___redArg(v_a_1304_);
if (v_isShared_1307_ == 0)
{
lean_ctor_set(v___x_1306_, 0, v___x_1308_);
v___x_1310_ = v___x_1306_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v___x_1308_);
v___x_1310_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
lean_object* v___x_1311_; 
v___x_1311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1311_, 0, v___x_1310_);
return v___x_1311_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__0___boxed(lean_object* v_x_1314_, lean_object* v___y_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__0(v_x_1314_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2(lean_object* v_a_1317_, lean_object* v___x_1318_, lean_object* v_x_1319_){
_start:
{
if (lean_ptr_tag(v_x_1319_) == 0)
{
lean_object* v_a_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1329_; 
lean_dec(v___x_1318_);
lean_dec(v_a_1317_);
v_a_1321_ = lean_ctor_get(v_x_1319_, 0);
v_isSharedCheck_1329_ = !lean_is_exclusive(v_x_1319_);
if (v_isSharedCheck_1329_ == 0)
{
v___x_1323_ = v_x_1319_;
v_isShared_1324_ = v_isSharedCheck_1329_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_a_1321_);
lean_dec(v_x_1319_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1329_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
lean_object* v___x_1326_; 
if (v_isShared_1324_ == 0)
{
v___x_1326_ = v___x_1323_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v_a_1321_);
v___x_1326_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
lean_object* v___x_1327_; 
v___x_1327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
return v___x_1327_;
}
}
}
else
{
lean_object* v_a_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1346_; 
v_a_1330_ = lean_ctor_get(v_x_1319_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v_x_1319_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1332_ = v_x_1319_;
v_isShared_1333_ = v_isSharedCheck_1346_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_a_1330_);
lean_dec(v_x_1319_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1346_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
uint8_t v___x_1334_; 
v___x_1334_ = l_List_isEmpty___redArg(v_a_1317_);
if (v___x_1334_ == 0)
{
lean_object* v___x_1335_; lean_object* v___x_1337_; 
lean_dec(v___x_1318_);
v___x_1335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1335_, 0, v_a_1330_);
lean_ctor_set(v___x_1335_, 1, v_a_1317_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 0, v___x_1335_);
v___x_1337_ = v___x_1332_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1335_);
v___x_1337_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
lean_object* v___x_1338_; 
v___x_1338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1337_);
return v___x_1338_;
}
}
else
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1343_; 
lean_dec(v_a_1317_);
v___x_1340_ = l_List_reverse___redArg(v_a_1330_);
v___x_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1341_, 0, v___x_1318_);
lean_ctor_set(v___x_1341_, 1, v___x_1340_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 0, v___x_1341_);
v___x_1343_ = v___x_1332_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1341_);
v___x_1343_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
lean_object* v___x_1344_; 
v___x_1344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1343_);
return v___x_1344_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2___boxed(lean_object* v_a_1347_, lean_object* v___x_1348_, lean_object* v_x_1349_, lean_object* v___y_1350_){
_start:
{
lean_object* v_res_1351_; 
v_res_1351_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2(v_a_1347_, v___x_1348_, v_x_1349_);
return v_res_1351_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__1(lean_object* v_x_1352_){
_start:
{
uint8_t v___y_1355_; 
if (lean_ptr_tag(v_x_1352_) == 0)
{
lean_object* v___x_1359_; 
v___x_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1359_, 0, v_x_1352_);
return v___x_1359_;
}
else
{
lean_object* v_a_1360_; uint8_t v___x_1361_; 
v_a_1360_ = lean_ctor_get(v_x_1352_, 0);
lean_inc(v_a_1360_);
lean_dec_ref_known(v_x_1352_, 1);
v___x_1361_ = lean_unbox(v_a_1360_);
lean_dec(v_a_1360_);
if (v___x_1361_ == 0)
{
uint8_t v___x_1362_; 
v___x_1362_ = 1;
v___y_1355_ = v___x_1362_;
goto v___jp_1354_;
}
else
{
uint8_t v___x_1363_; 
v___x_1363_ = 0;
v___y_1355_ = v___x_1363_;
goto v___jp_1354_;
}
}
v___jp_1354_:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1356_ = lean_box(v___y_1355_);
v___x_1357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1356_);
v___x_1358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1357_);
return v___x_1358_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__1___boxed(lean_object* v_x_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
v_res_1366_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__1(v_x_1364_);
return v_res_1366_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0___boxed(lean_object* v_tail_1367_, lean_object* v_x_1368_, lean_object* v_head_1369_, lean_object* v_x_1370_, lean_object* v___y_1371_){
_start:
{
lean_object* v_res_1372_; 
v_res_1372_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0(v_tail_1367_, v_x_1368_, v_head_1369_, v_x_1370_);
return v_res_1372_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(lean_object* v_x_1379_, lean_object* v_x_1380_){
_start:
{
if (!lean_is_scalar(v_x_1379_))
{
lean_object* v_head_1384_; lean_object* v_tail_1385_; lean_object* v___f_1386_; lean_object* v___x_1387_; uint8_t v___x_1388_; 
v_head_1384_ = lean_ctor_get(v_x_1379_, 0);
lean_inc_n(v_head_1384_, 2);
v_tail_1385_ = lean_ctor_get(v_x_1379_, 1);
lean_inc(v_tail_1385_);
lean_dec_ref_known(v_x_1379_, 2);
v___f_1386_ = lean_alloc_closure((void*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_1386_, 0, v_tail_1385_);
lean_closure_set(v___f_1386_, 1, v_x_1380_);
lean_closure_set(v___f_1386_, 2, v_head_1384_);
v___x_1387_ = lean_unsigned_to_nat(0u);
v___x_1388_ = 0;
if (lean_obj_tag(v_head_1384_) == 0)
{
lean_object* v___x_1389_; lean_object* v___x_1390_; 
lean_dec_ref_known(v_head_1384_, 1);
v___x_1389_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__1));
v___x_1390_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1387_, v___x_1388_, v___x_1389_, v___f_1386_);
return v___x_1390_;
}
else
{
lean_object* v_finished_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1404_; 
v_finished_1391_ = lean_ctor_get(v_head_1384_, 0);
v_isSharedCheck_1404_ = !lean_is_exclusive(v_head_1384_);
if (v_isSharedCheck_1404_ == 0)
{
v___x_1393_ = v_head_1384_;
v_isShared_1394_ = v_isSharedCheck_1404_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_finished_1391_);
lean_dec(v_head_1384_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1404_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v_finished_1395_; lean_object* v___f_1396_; lean_object* v___x_1397_; lean_object* v___x_1399_; 
v_finished_1395_ = lean_ctor_get(v_finished_1391_, 0);
lean_inc(v_finished_1395_);
lean_dec_ref(v_finished_1391_);
v___f_1396_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__2));
v___x_1397_ = lean_st_ref_get(v_finished_1395_);
lean_dec(v_finished_1395_);
if (v_isShared_1394_ == 0)
{
lean_ctor_set(v___x_1393_, 0, v___x_1397_);
v___x_1399_ = v___x_1393_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1403_; 
v_reuseFailAlloc_1403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1403_, 0, v___x_1397_);
v___x_1399_ = v_reuseFailAlloc_1403_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; 
v___x_1400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
v___x_1401_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1387_, v___x_1388_, v___x_1400_, v___f_1396_);
v___x_1402_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1387_, v___x_1388_, v___x_1401_, v___f_1386_);
return v___x_1402_;
}
}
}
}
else
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1382_, 0, v_x_1380_);
v___x_1383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1382_);
return v___x_1383_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___lam__0(lean_object* v_tail_1405_, lean_object* v_x_1406_, lean_object* v_head_1407_, lean_object* v_x_1408_){
_start:
{
if (lean_ptr_tag(v_x_1408_) == 0)
{
lean_object* v_a_1410_; lean_object* v___x_1412_; uint8_t v_isShared_1413_; uint8_t v_isSharedCheck_1418_; 
lean_dec_ref(v_head_1407_);
lean_dec(v_x_1406_);
lean_dec(v_tail_1405_);
v_a_1410_ = lean_ctor_get(v_x_1408_, 0);
v_isSharedCheck_1418_ = !lean_is_exclusive(v_x_1408_);
if (v_isSharedCheck_1418_ == 0)
{
v___x_1412_ = v_x_1408_;
v_isShared_1413_ = v_isSharedCheck_1418_;
goto v_resetjp_1411_;
}
else
{
lean_inc(v_a_1410_);
lean_dec(v_x_1408_);
v___x_1412_ = lean_box(0);
v_isShared_1413_ = v_isSharedCheck_1418_;
goto v_resetjp_1411_;
}
v_resetjp_1411_:
{
lean_object* v___x_1415_; 
if (v_isShared_1413_ == 0)
{
v___x_1415_ = v___x_1412_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v_a_1410_);
v___x_1415_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
lean_object* v___x_1416_; 
v___x_1416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
return v___x_1416_;
}
}
}
else
{
lean_object* v_a_1419_; uint8_t v___x_1420_; 
v_a_1419_ = lean_ctor_get(v_x_1408_, 0);
lean_inc(v_a_1419_);
lean_dec_ref_known(v_x_1408_, 1);
v___x_1420_ = lean_unbox(v_a_1419_);
lean_dec(v_a_1419_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; 
lean_dec_ref(v_head_1407_);
v___x_1421_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_tail_1405_, v_x_1406_);
return v___x_1421_;
}
else
{
lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_1422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1422_, 0, v_head_1407_);
lean_ctor_set(v___x_1422_, 1, v_x_1406_);
v___x_1423_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_tail_1405_, v___x_1422_);
return v___x_1423_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___boxed(lean_object* v_x_1424_, lean_object* v_x_1425_, lean_object* v___y_1426_){
_start:
{
lean_object* v_res_1427_; 
v_res_1427_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_x_1424_, v_x_1425_);
return v_res_1427_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1(lean_object* v___x_1428_, lean_object* v_eList_1429_, lean_object* v___f_1430_, lean_object* v_x_1431_){
_start:
{
if (lean_ptr_tag(v_x_1431_) == 0)
{
lean_object* v_a_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1441_; 
lean_dec_ref(v___f_1430_);
lean_dec(v_eList_1429_);
lean_dec(v___x_1428_);
v_a_1433_ = lean_ctor_get(v_x_1431_, 0);
v_isSharedCheck_1441_ = !lean_is_exclusive(v_x_1431_);
if (v_isSharedCheck_1441_ == 0)
{
v___x_1435_ = v_x_1431_;
v_isShared_1436_ = v_isSharedCheck_1441_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_a_1433_);
lean_dec(v_x_1431_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1441_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v___x_1438_; 
if (v_isShared_1436_ == 0)
{
v___x_1438_ = v___x_1435_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v_a_1433_);
v___x_1438_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1439_; 
v___x_1439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1438_);
return v___x_1439_;
}
}
}
else
{
lean_object* v_a_1442_; lean_object* v___f_1443_; lean_object* v___x_1444_; uint8_t v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; 
v_a_1442_ = lean_ctor_get(v_x_1431_, 0);
lean_inc(v_a_1442_);
lean_dec_ref_known(v_x_1431_, 1);
lean_inc(v___x_1428_);
v___f_1443_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1443_, 0, v_a_1442_);
lean_closure_set(v___f_1443_, 1, v___x_1428_);
v___x_1444_ = lean_unsigned_to_nat(0u);
v___x_1445_ = 0;
v___x_1446_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_eList_1429_, v___x_1428_);
v___x_1447_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1444_, v___x_1445_, v___x_1446_, v___f_1430_);
v___x_1448_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1444_, v___x_1445_, v___x_1447_, v___f_1443_);
return v___x_1448_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1___boxed(lean_object* v___x_1449_, lean_object* v_eList_1450_, lean_object* v___f_1451_, lean_object* v_x_1452_, lean_object* v___y_1453_){
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1(v___x_1449_, v_eList_1450_, v___f_1451_, v_x_1452_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg(lean_object* v_q_1456_, lean_object* v___y_1457_){
_start:
{
lean_object* v_eList_1459_; lean_object* v_dList_1460_; lean_object* v___f_1461_; lean_object* v___x_1462_; lean_object* v___f_1463_; lean_object* v___x_1464_; uint8_t v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; 
v_eList_1459_ = lean_ctor_get(v_q_1456_, 0);
lean_inc(v_eList_1459_);
v_dList_1460_ = lean_ctor_get(v_q_1456_, 1);
lean_inc(v_dList_1460_);
lean_dec_ref(v_q_1456_);
v___f_1461_ = ((lean_object*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___closed__0));
v___x_1462_ = lean_box(0);
v___f_1463_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_1463_, 0, v___x_1462_);
lean_closure_set(v___f_1463_, 1, v_eList_1459_);
lean_closure_set(v___f_1463_, 2, v___f_1461_);
v___x_1464_ = lean_unsigned_to_nat(0u);
v___x_1465_ = 0;
v___x_1466_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_dList_1460_, v___x_1462_);
v___x_1467_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1464_, v___x_1465_, v___x_1466_, v___f_1461_);
v___x_1468_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1464_, v___x_1465_, v___x_1467_, v___f_1463_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___boxed(lean_object* v_q_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_){
_start:
{
lean_object* v_res_1472_; 
v_res_1472_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg(v_q_1469_, v___y_1470_);
lean_dec(v___y_1470_);
return v_res_1472_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9(lean_object* v___y_1473_, lean_object* v_x_1474_){
_start:
{
if (lean_ptr_tag(v_x_1474_) == 0)
{
lean_object* v_a_1476_; lean_object* v___x_1478_; uint8_t v_isShared_1479_; uint8_t v_isSharedCheck_1484_; 
v_a_1476_ = lean_ctor_get(v_x_1474_, 0);
v_isSharedCheck_1484_ = !lean_is_exclusive(v_x_1474_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1478_ = v_x_1474_;
v_isShared_1479_ = v_isSharedCheck_1484_;
goto v_resetjp_1477_;
}
else
{
lean_inc(v_a_1476_);
lean_dec(v_x_1474_);
v___x_1478_ = lean_box(0);
v_isShared_1479_ = v_isSharedCheck_1484_;
goto v_resetjp_1477_;
}
v_resetjp_1477_:
{
lean_object* v___x_1481_; 
if (v_isShared_1479_ == 0)
{
v___x_1481_ = v___x_1478_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v_a_1476_);
v___x_1481_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
lean_object* v___x_1482_; 
v___x_1482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
return v___x_1482_;
}
}
}
else
{
lean_object* v_a_1485_; lean_object* v_values_1486_; lean_object* v_consumers_1487_; uint8_t v_closed_1488_; lean_object* v___x_1489_; lean_object* v___f_1490_; lean_object* v___x_1491_; uint8_t v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; 
v_a_1485_ = lean_ctor_get(v_x_1474_, 0);
lean_inc(v_a_1485_);
lean_dec_ref_known(v_x_1474_, 1);
v_values_1486_ = lean_ctor_get(v_a_1485_, 0);
lean_inc_ref(v_values_1486_);
v_consumers_1487_ = lean_ctor_get(v_a_1485_, 1);
lean_inc_ref(v_consumers_1487_);
v_closed_1488_ = lean_ctor_get_uint8(v_a_1485_, sizeof(void*)*2);
lean_dec(v_a_1485_);
v___x_1489_ = lean_box(v_closed_1488_);
lean_inc(v___y_1473_);
v___f_1490_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_1490_, 0, v_values_1486_);
lean_closure_set(v___f_1490_, 1, v___x_1489_);
lean_closure_set(v___f_1490_, 2, v___y_1473_);
v___x_1491_ = lean_unsigned_to_nat(0u);
v___x_1492_ = 0;
v___x_1493_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg(v_consumers_1487_, v___y_1473_);
v___x_1494_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1491_, v___x_1492_, v___x_1493_, v___f_1490_);
return v___x_1494_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9___boxed(lean_object* v___y_1495_, lean_object* v_x_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v_res_1498_; 
v_res_1498_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9(v___y_1495_, v_x_1496_);
lean_dec(v___y_1495_);
return v_res_1498_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__10(lean_object* v___y_1499_){
_start:
{
lean_object* v___f_1501_; lean_object* v___x_1502_; uint8_t v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
lean_inc(v___y_1499_);
v___f_1501_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__9___boxed), 3, 1);
lean_closure_set(v___f_1501_, 0, v___y_1499_);
v___x_1502_ = lean_unsigned_to_nat(0u);
v___x_1503_ = 0;
v___x_1504_ = lean_st_ref_get(v___y_1499_);
v___x_1505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1505_, 0, v___x_1504_);
v___x_1506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1506_, 0, v___x_1505_);
v___x_1507_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_1502_, v___x_1503_, v___x_1506_, v___f_1501_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__10___boxed(lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__10(v___y_1508_);
lean_dec(v___y_1508_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg(lean_object* v_ch_1517_){
_start:
{
lean_object* v___f_1518_; lean_object* v___f_1519_; lean_object* v___f_1520_; lean_object* v___f_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___f_1518_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__1));
lean_inc_ref_n(v_ch_1517_, 2);
v___f_1519_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__5___boxed), 4, 2);
lean_closure_set(v___f_1519_, 0, v___f_1518_);
lean_closure_set(v___f_1519_, 1, v_ch_1517_);
v___f_1520_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__2));
v___f_1521_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___closed__3));
v___x_1522_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_1522_, 0, lean_box(0));
lean_closure_set(v___x_1522_, 1, lean_box(0));
lean_closure_set(v___x_1522_, 2, v_ch_1517_);
lean_closure_set(v___x_1522_, 3, v___f_1520_);
v___x_1523_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_1523_, 0, lean_box(0));
lean_closure_set(v___x_1523_, 1, lean_box(0));
lean_closure_set(v___x_1523_, 2, v_ch_1517_);
lean_closure_set(v___x_1523_, 3, v___f_1521_);
v___x_1524_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1522_);
lean_ctor_set(v___x_1524_, 1, v___f_1519_);
lean_ctor_set(v___x_1524_, 2, v___x_1523_);
return v___x_1524_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector(lean_object* v_00_u03b1_1525_, lean_object* v_ch_1526_){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg(v_ch_1526_);
return v___x_1527_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3(lean_object* v_00_u03b1_1528_, lean_object* v_q_1529_, lean_object* v___y_1530_){
_start:
{
lean_object* v___x_1532_; 
v___x_1532_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg(v_q_1529_, v___y_1530_);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___boxed(lean_object* v_00_u03b1_1533_, lean_object* v_q_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
lean_object* v_res_1537_; 
v_res_1537_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3(v_00_u03b1_1533_, v_q_1534_, v___y_1535_);
lean_dec(v___y_1535_);
return v_res_1537_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3(lean_object* v_00_u03b1_1538_, lean_object* v_x_1539_, lean_object* v_x_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v___x_1543_; 
v___x_1543_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg(v_x_1539_, v_x_1540_);
return v___x_1543_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___boxed(lean_object* v_00_u03b1_1544_, lean_object* v_x_1545_, lean_object* v_x_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_){
_start:
{
lean_object* v_res_1549_; 
v_res_1549_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3(v_00_u03b1_1544_, v_x_1545_, v_x_1546_, v___y_1547_);
lean_dec(v___y_1547_);
return v_res_1549_;
}
}
static lean_object* _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0(void){
_start:
{
uint8_t v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v___x_1550_ = 0;
v___x_1551_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_1552_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1552_, 0, v___x_1551_);
lean_ctor_set(v___x_1552_, 1, v___x_1551_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*2, v___x_1550_);
return v___x_1552_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg(){
_start:
{
lean_object* v___x_1554_; lean_object* v___x_1555_; 
v___x_1554_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___closed__0);
v___x_1555_ = l_Std_Mutex_new___redArg(v___x_1554_);
return v___x_1555_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg___boxed(lean_object* v_a_1556_){
_start:
{
lean_object* v_res_1557_; 
v_res_1557_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg();
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new(lean_object* v_00_u03b1_1558_){
_start:
{
lean_object* v___x_1560_; 
v___x_1560_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg();
return v___x_1560_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___boxed(lean_object* v_00_u03b1_1561_, lean_object* v_a_1562_){
_start:
{
lean_object* v_res_1563_; 
v_res_1563_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new(v_00_u03b1_1561_);
return v_res_1563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg(lean_object* v_v_1573_, lean_object* v___y_1574_){
_start:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v_producers_1578_; lean_object* v_consumers_1579_; uint8_t v_closed_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1602_; 
v___x_1576_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__0));
v___x_1577_ = lean_st_ref_get(v___y_1574_);
v_producers_1578_ = lean_ctor_get(v___x_1577_, 0);
v_consumers_1579_ = lean_ctor_get(v___x_1577_, 1);
v_closed_1580_ = lean_ctor_get_uint8(v___x_1577_, sizeof(void*)*2);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1582_ = v___x_1577_;
v_isShared_1583_ = v_isSharedCheck_1602_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_consumers_1579_);
lean_inc(v_producers_1578_);
lean_dec(v___x_1577_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1602_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1584_; 
v___x_1584_ = l_Std_Queue_dequeue_x3f___redArg(v_consumers_1579_);
if (!lean_is_scalar(v___x_1584_))
{
lean_object* v_val_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1601_; 
v_val_1586_ = lean_ctor_get(v___x_1584_, 0);
v_isSharedCheck_1601_ = !lean_is_exclusive(v___x_1584_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1588_ = v___x_1584_;
v_isShared_1589_ = v_isSharedCheck_1601_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_val_1586_);
lean_dec(v___x_1584_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1601_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
lean_object* v_fst_1590_; lean_object* v_snd_1591_; lean_object* v___x_1593_; 
v_fst_1590_ = lean_ctor_get(v_val_1586_, 0);
lean_inc(v_fst_1590_);
v_snd_1591_ = lean_ctor_get(v_val_1586_, 1);
lean_inc(v_snd_1591_);
lean_dec(v_val_1586_);
lean_inc(v_v_1573_);
if (v_isShared_1589_ == 0)
{
lean_ctor_set(v___x_1588_, 0, v_v_1573_);
v___x_1593_ = v___x_1588_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_v_1573_);
v___x_1593_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
uint8_t v___x_1594_; lean_object* v___x_1596_; 
v___x_1594_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_fst_1590_, v___x_1593_);
lean_dec(v_fst_1590_);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 1, v_snd_1591_);
v___x_1596_ = v___x_1582_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v_producers_1578_);
lean_ctor_set(v_reuseFailAlloc_1599_, 1, v_snd_1591_);
lean_ctor_set_uint8(v_reuseFailAlloc_1599_, sizeof(void*)*2, v_closed_1580_);
v___x_1596_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
lean_object* v___x_1597_; 
v___x_1597_ = lean_st_ref_swap(v___y_1574_, v___x_1596_);
lean_dec(v___x_1597_);
if (v___x_1594_ == 0)
{
goto _start;
}
else
{
lean_dec(v_v_1573_);
return v___x_1576_;
}
}
}
}
}
else
{
lean_object* v___x_1585_; 
lean_del_object(v___x_1582_);
lean_dec_ref(v_producers_1578_);
lean_dec(v_v_1573_);
v___x_1585_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___closed__2));
return v___x_1585_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg___boxed(lean_object* v_v_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg(v_v_1603_, v___y_1604_);
lean_dec(v___y_1604_);
return v_res_1606_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(lean_object* v_v_1607_, lean_object* v_a_1608_){
_start:
{
lean_object* v___x_1610_; lean_object* v_fst_1611_; 
v___x_1610_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg(v_v_1607_, v_a_1608_);
v_fst_1611_ = lean_ctor_get(v___x_1610_, 0);
lean_inc(v_fst_1611_);
lean_dec_ref(v___x_1610_);
if (!lean_is_scalar(v_fst_1611_))
{
lean_object* v_val_1613_; uint8_t v___x_1614_; 
v_val_1613_ = lean_ctor_get(v_fst_1611_, 0);
lean_inc(v_val_1613_);
lean_dec_ref_known(v_fst_1611_, 1);
v___x_1614_ = lean_unbox(v_val_1613_);
lean_dec(v_val_1613_);
return v___x_1614_;
}
else
{
uint8_t v___x_1612_; 
v___x_1612_ = 1;
return v___x_1612_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg___boxed(lean_object* v_v_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_){
_start:
{
uint8_t v_res_1618_; lean_object* v_r_1619_; 
v_res_1618_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(v_v_1615_, v_a_1616_);
lean_dec(v_a_1616_);
v_r_1619_ = lean_box(v_res_1618_);
return v_r_1619_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27(lean_object* v_00_u03b1_1620_, lean_object* v_v_1621_, lean_object* v_a_1622_){
_start:
{
uint8_t v___x_1624_; 
v___x_1624_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(v_v_1621_, v_a_1622_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___boxed(lean_object* v_00_u03b1_1625_, lean_object* v_v_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_){
_start:
{
uint8_t v_res_1629_; lean_object* v_r_1630_; 
v_res_1629_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27(v_00_u03b1_1625_, v_v_1626_, v_a_1627_);
lean_dec(v_a_1627_);
v_r_1630_ = lean_box(v_res_1629_);
return v_r_1630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0(lean_object* v_00_u03b1_1631_, lean_object* v_v_1632_, lean_object* v_inst_1633_, lean_object* v_a_1634_, lean_object* v___y_1635_){
_start:
{
lean_object* v___x_1637_; 
v___x_1637_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___redArg(v_v_1632_, v___y_1635_);
return v___x_1637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0___boxed(lean_object* v_00_u03b1_1638_, lean_object* v_v_1639_, lean_object* v_inst_1640_, lean_object* v_a_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27_spec__0(v_00_u03b1_1638_, v_v_1639_, v_inst_1640_, v_a_1641_, v___y_1642_);
lean_dec(v___y_1642_);
lean_dec_ref(v_a_1641_);
return v_res_1644_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0(lean_object* v_v_1645_, lean_object* v___y_1646_){
_start:
{
lean_object* v___x_1648_; uint8_t v_closed_1649_; 
v___x_1648_ = lean_st_ref_get(v___y_1646_);
v_closed_1649_ = lean_ctor_get_uint8(v___x_1648_, sizeof(void*)*2);
lean_dec(v___x_1648_);
if (v_closed_1649_ == 0)
{
uint8_t v___x_1650_; 
v___x_1650_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(v_v_1645_, v___y_1646_);
return v___x_1650_;
}
else
{
uint8_t v___x_1651_; 
lean_dec(v_v_1645_);
v___x_1651_ = 0;
return v___x_1651_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0___boxed(lean_object* v_v_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_){
_start:
{
uint8_t v_res_1655_; lean_object* v_r_1656_; 
v_res_1655_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0(v_v_1652_, v___y_1653_);
lean_dec(v___y_1653_);
v_r_1656_ = lean_box(v_res_1655_);
return v_r_1656_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg(lean_object* v_ch_1657_, lean_object* v_v_1658_){
_start:
{
lean_object* v___f_1660_; lean_object* v___x_1661_; 
v___f_1660_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1660_, 0, v_v_1658_);
v___x_1661_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_1657_, v___f_1660_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg___boxed(lean_object* v_ch_1662_, lean_object* v_v_1663_, lean_object* v_a_1664_){
_start:
{
lean_object* v_res_1665_; 
v_res_1665_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg(v_ch_1662_, v_v_1663_);
return v_res_1665_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend(lean_object* v_00_u03b1_1666_, lean_object* v_ch_1667_, lean_object* v_v_1668_){
_start:
{
lean_object* v___x_1670_; uint8_t v___x_1671_; 
v___x_1670_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg(v_ch_1667_, v_v_1668_);
v___x_1671_ = lean_unbox(v___x_1670_);
lean_dec(v___x_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___boxed(lean_object* v_00_u03b1_1672_, lean_object* v_ch_1673_, lean_object* v_v_1674_, lean_object* v_a_1675_){
_start:
{
uint8_t v_res_1676_; lean_object* v_r_1677_; 
v_res_1676_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend(v_00_u03b1_1672_, v_ch_1673_, v_v_1674_);
v_r_1677_ = lean_box(v_res_1676_);
return v_r_1677_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0(lean_object* v_x_1678_){
_start:
{
if (!lean_is_scalar(v_x_1678_))
{
lean_object* v_val_1681_; uint8_t v___x_1682_; 
v_val_1681_ = lean_ctor_get(v_x_1678_, 0);
v___x_1682_ = lean_unbox(v_val_1681_);
if (v___x_1682_ == 0)
{
goto v___jp_1679_;
}
else
{
lean_object* v___x_1683_; 
v___x_1683_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__2));
return v___x_1683_;
}
}
else
{
goto v___jp_1679_;
}
v___jp_1679_:
{
lean_object* v___x_1680_; 
v___x_1680_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__0));
return v___x_1680_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0___boxed(lean_object* v_x_1684_){
_start:
{
lean_object* v_res_1685_; 
v_res_1685_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__0(v_x_1684_);
lean_dec(v_x_1684_);
return v_res_1685_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1(lean_object* v_v_1686_, lean_object* v___f_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v___x_1690_; uint8_t v_closed_1691_; 
v___x_1690_ = lean_st_ref_get(v___y_1688_);
v_closed_1691_ = lean_ctor_get_uint8(v___x_1690_, sizeof(void*)*2);
lean_dec(v___x_1690_);
if (v_closed_1691_ == 0)
{
uint8_t v___x_1692_; uint8_t v___x_1693_; 
v___x_1692_ = 1;
lean_inc(v_v_1686_);
v___x_1693_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend_x27___redArg(v_v_1686_, v___y_1688_);
if (v___x_1693_ == 0)
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v_producers_1696_; lean_object* v_consumers_1697_; uint8_t v_closed_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1711_; 
v___x_1694_ = lean_io_promise_new();
v___x_1695_ = lean_st_ref_take(v___y_1688_);
v_producers_1696_ = lean_ctor_get(v___x_1695_, 0);
v_consumers_1697_ = lean_ctor_get(v___x_1695_, 1);
v_closed_1698_ = lean_ctor_get_uint8(v___x_1695_, sizeof(void*)*2);
v_isSharedCheck_1711_ = !lean_is_exclusive(v___x_1695_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1700_ = v___x_1695_;
v_isShared_1701_ = v_isSharedCheck_1711_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_consumers_1697_);
lean_inc(v_producers_1696_);
lean_dec(v___x_1695_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1711_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1705_; 
lean_inc(v___x_1694_);
v___x_1702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1702_, 0, v_v_1686_);
lean_ctor_set(v___x_1702_, 1, v___x_1694_);
v___x_1703_ = l_Std_Queue_enqueue___redArg(v___x_1702_, v_producers_1696_);
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 0, v___x_1703_);
v___x_1705_ = v___x_1700_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v___x_1703_);
lean_ctor_set(v_reuseFailAlloc_1710_, 1, v_consumers_1697_);
lean_ctor_set_uint8(v_reuseFailAlloc_1710_, sizeof(void*)*2, v_closed_1698_);
v___x_1705_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1706_ = lean_st_ref_put(v___y_1688_, v___x_1705_);
v___x_1707_ = lean_io_promise_result_opt(v___x_1694_);
lean_dec(v___x_1694_);
v___x_1708_ = lean_unsigned_to_nat(0u);
v___x_1709_ = lean_task_map(v___f_1687_, v___x_1707_, v___x_1708_, v___x_1692_);
return v___x_1709_;
}
}
}
else
{
lean_object* v___x_1712_; 
lean_dec_ref(v___f_1687_);
lean_dec(v_v_1686_);
v___x_1712_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3);
return v___x_1712_;
}
}
else
{
lean_object* v___x_1713_; 
lean_dec_ref(v___f_1687_);
lean_dec(v_v_1686_);
v___x_1713_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1);
return v___x_1713_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1___boxed(lean_object* v_v_1714_, lean_object* v___f_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1(v_v_1714_, v___f_1715_, v___y_1716_);
lean_dec(v___y_1716_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(lean_object* v_ch_1720_, lean_object* v_v_1721_){
_start:
{
lean_object* v___f_1723_; lean_object* v___f_1724_; lean_object* v___x_1725_; 
v___f_1723_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___closed__0));
v___f_1724_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1724_, 0, v_v_1721_);
lean_closure_set(v___f_1724_, 1, v___f_1723_);
v___x_1725_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_1720_, v___f_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg___boxed(lean_object* v_ch_1726_, lean_object* v_v_1727_, lean_object* v_a_1728_){
_start:
{
lean_object* v_res_1729_; 
v_res_1729_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(v_ch_1726_, v_v_1727_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send(lean_object* v_00_u03b1_1730_, lean_object* v_ch_1731_, lean_object* v_v_1732_){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(v_ch_1731_, v_v_1732_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___boxed(lean_object* v_00_u03b1_1735_, lean_object* v_ch_1736_, lean_object* v_v_1737_, lean_object* v_a_1738_){
_start:
{
lean_object* v_res_1739_; 
v_res_1739_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send(v_00_u03b1_1735_, v_ch_1736_, v_v_1737_);
return v_res_1739_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(lean_object* v_as_1740_, size_t v_sz_1741_, size_t v_i_1742_, lean_object* v_b_1743_){
_start:
{
uint8_t v___x_1745_; 
v___x_1745_ = lean_usize_dec_lt(v_i_1742_, v_sz_1741_);
if (v___x_1745_ == 0)
{
lean_object* v___x_1746_; 
v___x_1746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1746_, 0, v_b_1743_);
return v___x_1746_;
}
else
{
lean_object* v___x_1747_; lean_object* v_a_1748_; lean_object* v___x_1749_; uint8_t v___x_1750_; size_t v___x_1751_; size_t v___x_1752_; 
v___x_1747_ = lean_box(0);
v_a_1748_ = lean_array_uget_borrowed(v_as_1740_, v_i_1742_);
v___x_1749_ = lean_box(0);
v___x_1750_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Consumer_resolve___redArg(v_a_1748_, v___x_1749_);
v___x_1751_ = ((size_t)1ULL);
v___x_1752_ = lean_usize_add(v_i_1742_, v___x_1751_);
v_i_1742_ = v___x_1752_;
v_b_1743_ = v___x_1747_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg___boxed(lean_object* v_as_1754_, lean_object* v_sz_1755_, lean_object* v_i_1756_, lean_object* v_b_1757_, lean_object* v___y_1758_){
_start:
{
size_t v_sz_boxed_1759_; size_t v_i_boxed_1760_; lean_object* v_res_1761_; 
v_sz_boxed_1759_ = lean_unbox_usize(v_sz_1755_);
lean_dec(v_sz_1755_);
v_i_boxed_1760_ = lean_unbox_usize(v_i_1756_);
lean_dec(v_i_1756_);
v_res_1761_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(v_as_1754_, v_sz_boxed_1759_, v_i_boxed_1760_, v_b_1757_);
lean_dec_ref(v_as_1754_);
return v_res_1761_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0(lean_object* v___y_1762_){
_start:
{
lean_object* v___x_1764_; uint8_t v_closed_1765_; 
v___x_1764_ = lean_st_ref_get(v___y_1762_);
v_closed_1765_ = lean_ctor_get_uint8(v___x_1764_, sizeof(void*)*2);
if (v_closed_1765_ == 0)
{
lean_object* v_producers_1766_; lean_object* v_consumers_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1790_; 
v_producers_1766_ = lean_ctor_get(v___x_1764_, 0);
v_consumers_1767_ = lean_ctor_get(v___x_1764_, 1);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1764_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1769_ = v___x_1764_;
v_isShared_1770_ = v_isSharedCheck_1790_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_consumers_1767_);
lean_inc(v_producers_1766_);
lean_dec(v___x_1764_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1790_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; size_t v_sz_1773_; size_t v___x_1774_; lean_object* v___x_1775_; 
v___x_1771_ = l_Std_Queue_toArray___redArg(v_consumers_1767_);
v___x_1772_ = lean_box(0);
v_sz_1773_ = lean_array_size(v___x_1771_);
v___x_1774_ = ((size_t)0ULL);
v___x_1775_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(v___x_1771_, v_sz_1773_, v___x_1774_, v___x_1772_);
lean_dec_ref(v___x_1771_);
if (lean_ptr_tag(v___x_1775_) == 0)
{
lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1788_; 
v_isSharedCheck_1788_ = !lean_is_exclusive(v___x_1775_);
if (v_isSharedCheck_1788_ == 0)
{
lean_object* v_unused_1789_; 
v_unused_1789_ = lean_ctor_get(v___x_1775_, 0);
lean_dec(v_unused_1789_);
v___x_1777_ = v___x_1775_;
v_isShared_1778_ = v_isSharedCheck_1788_;
goto v_resetjp_1776_;
}
else
{
lean_dec(v___x_1775_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1788_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v___x_1779_; uint8_t v___x_1780_; lean_object* v___x_1782_; 
v___x_1779_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_1780_ = 1;
if (v_isShared_1770_ == 0)
{
lean_ctor_set(v___x_1769_, 1, v___x_1779_);
v___x_1782_ = v___x_1769_;
goto v_reusejp_1781_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_producers_1766_);
lean_ctor_set(v_reuseFailAlloc_1787_, 1, v___x_1779_);
v___x_1782_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1781_;
}
v_reusejp_1781_:
{
lean_object* v___x_1783_; lean_object* v___x_1785_; 
lean_ctor_set_uint8(v___x_1782_, sizeof(void*)*2, v___x_1780_);
v___x_1783_ = lean_st_ref_swap(v___y_1762_, v___x_1782_);
lean_dec(v___x_1783_);
if (v_isShared_1778_ == 0)
{
lean_ctor_set(v___x_1777_, 0, v___x_1772_);
v___x_1785_ = v___x_1777_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v___x_1772_);
v___x_1785_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
return v___x_1785_;
}
}
}
}
else
{
lean_del_object(v___x_1769_);
lean_dec_ref(v_producers_1766_);
return v___x_1775_;
}
}
}
else
{
uint8_t v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
lean_dec(v___x_1764_);
v___x_1791_ = 1;
v___x_1792_ = lean_box(v___x_1791_);
v___x_1793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1792_);
return v___x_1793_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0___boxed(lean_object* v___y_1794_, lean_object* v___y_1795_){
_start:
{
lean_object* v_res_1796_; 
v_res_1796_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___lam__0(v___y_1794_);
lean_dec(v___y_1794_);
return v_res_1796_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(lean_object* v_ch_1798_){
_start:
{
lean_object* v___f_1800_; lean_object* v___x_1801_; 
v___f_1800_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___closed__0));
v___x_1801_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_ch_1798_, v___f_1800_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg___boxed(lean_object* v_ch_1802_, lean_object* v_a_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(v_ch_1802_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close(lean_object* v_00_u03b1_1805_, lean_object* v_ch_1806_){
_start:
{
lean_object* v___x_1808_; 
v___x_1808_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(v_ch_1806_);
return v___x_1808_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___boxed(lean_object* v_00_u03b1_1809_, lean_object* v_ch_1810_, lean_object* v_a_1811_){
_start:
{
lean_object* v_res_1812_; 
v_res_1812_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close(v_00_u03b1_1809_, v_ch_1810_);
return v_res_1812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0(lean_object* v_00_u03b1_1813_, lean_object* v_as_1814_, size_t v_sz_1815_, size_t v_i_1816_, lean_object* v_b_1817_, lean_object* v___y_1818_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___redArg(v_as_1814_, v_sz_1815_, v_i_1816_, v_b_1817_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0___boxed(lean_object* v_00_u03b1_1821_, lean_object* v_as_1822_, lean_object* v_sz_1823_, lean_object* v_i_1824_, lean_object* v_b_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_){
_start:
{
size_t v_sz_boxed_1828_; size_t v_i_boxed_1829_; lean_object* v_res_1830_; 
v_sz_boxed_1828_ = lean_unbox_usize(v_sz_1823_);
lean_dec(v_sz_1823_);
v_i_boxed_1829_ = lean_unbox_usize(v_i_1824_);
lean_dec(v_i_1824_);
v_res_1830_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close_spec__0(v_00_u03b1_1821_, v_as_1822_, v_sz_boxed_1828_, v_i_boxed_1829_, v_b_1825_, v___y_1826_);
lean_dec(v___y_1826_);
lean_dec_ref(v_as_1822_);
return v_res_1830_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___lam__0(lean_object* v___y_1831_){
_start:
{
lean_object* v___x_1833_; uint8_t v_closed_1834_; 
v___x_1833_ = lean_st_ref_get(v___y_1831_);
v_closed_1834_ = lean_ctor_get_uint8(v___x_1833_, sizeof(void*)*2);
lean_dec(v___x_1833_);
return v_closed_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___lam__0___boxed(lean_object* v___y_1835_, lean_object* v___y_1836_){
_start:
{
uint8_t v_res_1837_; lean_object* v_r_1838_; 
v_res_1837_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___lam__0(v___y_1835_);
lean_dec(v___y_1835_);
v_r_1838_ = lean_box(v_res_1837_);
return v_r_1838_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg(lean_object* v_ch_1840_){
_start:
{
lean_object* v___f_1842_; lean_object* v___x_1843_; 
v___f_1842_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___closed__0));
v___x_1843_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_1840_, v___f_1842_);
return v___x_1843_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg___boxed(lean_object* v_ch_1844_, lean_object* v_a_1845_){
_start:
{
lean_object* v_res_1846_; 
v_res_1846_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg(v_ch_1844_);
return v_res_1846_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed(lean_object* v_00_u03b1_1847_, lean_object* v_ch_1848_){
_start:
{
lean_object* v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg(v_ch_1848_);
v___x_1851_ = lean_unbox(v___x_1850_);
lean_dec(v___x_1850_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___boxed(lean_object* v_00_u03b1_1852_, lean_object* v_ch_1853_, lean_object* v_a_1854_){
_start:
{
uint8_t v_res_1855_; lean_object* v_r_1856_; 
v_res_1855_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed(v_00_u03b1_1852_, v_ch_1853_);
v_r_1856_ = lean_box(v_res_1855_);
return v_r_1856_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__1(lean_object* v_snd_1857_, lean_object* v_inst_1858_, lean_object* v_toBind_1859_, lean_object* v___f_1860_, lean_object* v_a_1861_){
_start:
{
uint8_t v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v___x_1862_ = 1;
v___x_1863_ = lean_box(v___x_1862_);
v___x_1864_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_1864_, 0, lean_box(0));
lean_closure_set(v___x_1864_, 1, v___x_1863_);
lean_closure_set(v___x_1864_, 2, v_snd_1857_);
v___x_1865_ = lean_apply_2(v_inst_1858_, lean_box(0), v___x_1864_);
v___x_1866_ = lean_apply_4(v_toBind_1859_, lean_box(0), lean_box(0), v___x_1865_, v___f_1860_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0(lean_object* v_toApplicative_1867_, lean_object* v_inst_1868_, lean_object* v_toBind_1869_, lean_object* v_a_1870_, lean_object* v_inst_1871_, lean_object* v_a_1872_){
_start:
{
lean_object* v_producers_1873_; lean_object* v_consumers_1874_; uint8_t v_closed_1875_; lean_object* v___x_1877_; uint8_t v_isShared_1878_; uint8_t v_isSharedCheck_1896_; 
v_producers_1873_ = lean_ctor_get(v_a_1872_, 0);
v_consumers_1874_ = lean_ctor_get(v_a_1872_, 1);
v_closed_1875_ = lean_ctor_get_uint8(v_a_1872_, sizeof(void*)*2);
v_isSharedCheck_1896_ = !lean_is_exclusive(v_a_1872_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1877_ = v_a_1872_;
v_isShared_1878_ = v_isSharedCheck_1896_;
goto v_resetjp_1876_;
}
else
{
lean_inc(v_consumers_1874_);
lean_inc(v_producers_1873_);
lean_dec(v_a_1872_);
v___x_1877_ = lean_box(0);
v_isShared_1878_ = v_isSharedCheck_1896_;
goto v_resetjp_1876_;
}
v_resetjp_1876_:
{
lean_object* v___x_1879_; 
v___x_1879_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1873_);
if (!lean_is_scalar(v___x_1879_))
{
lean_object* v_val_1883_; lean_object* v_fst_1884_; lean_object* v_snd_1885_; lean_object* v_fst_1886_; lean_object* v_snd_1887_; lean_object* v___f_1888_; lean_object* v___f_1889_; lean_object* v___x_1891_; 
v_val_1883_ = lean_ctor_get(v___x_1879_, 0);
lean_inc(v_val_1883_);
lean_dec_ref_known(v___x_1879_, 1);
v_fst_1884_ = lean_ctor_get(v_val_1883_, 0);
lean_inc(v_fst_1884_);
v_snd_1885_ = lean_ctor_get(v_val_1883_, 1);
lean_inc(v_snd_1885_);
lean_dec(v_val_1883_);
v_fst_1886_ = lean_ctor_get(v_fst_1884_, 0);
lean_inc(v_fst_1886_);
v_snd_1887_ = lean_ctor_get(v_fst_1884_, 1);
lean_inc(v_snd_1887_);
lean_dec(v_fst_1884_);
v___f_1888_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1888_, 0, v_toApplicative_1867_);
lean_closure_set(v___f_1888_, 1, v_fst_1886_);
lean_inc(v_toBind_1869_);
v___f_1889_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__1), 5, 4);
lean_closure_set(v___f_1889_, 0, v_snd_1887_);
lean_closure_set(v___f_1889_, 1, v_inst_1868_);
lean_closure_set(v___f_1889_, 2, v_toBind_1869_);
lean_closure_set(v___f_1889_, 3, v___f_1888_);
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 0, v_snd_1885_);
v___x_1891_ = v___x_1877_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v_snd_1885_);
lean_ctor_set(v_reuseFailAlloc_1895_, 1, v_consumers_1874_);
lean_ctor_set_uint8(v_reuseFailAlloc_1895_, sizeof(void*)*2, v_closed_1875_);
v___x_1891_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; 
lean_inc(v_a_1870_);
v___x_1892_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_1892_, 0, lean_box(0));
lean_closure_set(v___x_1892_, 1, lean_box(0));
lean_closure_set(v___x_1892_, 2, v_a_1870_);
lean_closure_set(v___x_1892_, 3, v___x_1891_);
v___x_1893_ = lean_apply_2(v_inst_1871_, lean_box(0), v___x_1892_);
v___x_1894_ = lean_apply_4(v_toBind_1869_, lean_box(0), lean_box(0), v___x_1893_, v___f_1889_);
return v___x_1894_;
}
}
else
{
lean_object* v_toPure_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; 
lean_del_object(v___x_1877_);
lean_dec_ref(v_consumers_1874_);
lean_dec(v_inst_1871_);
lean_dec(v_toBind_1869_);
lean_dec(v_inst_1868_);
v_toPure_1880_ = lean_ctor_get(v_toApplicative_1867_, 1);
lean_inc(v_toPure_1880_);
lean_dec_ref(v_toApplicative_1867_);
v___x_1881_ = lean_box(0);
v___x_1882_ = lean_apply_2(v_toPure_1880_, lean_box(0), v___x_1881_);
return v___x_1882_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_1897_, lean_object* v_inst_1898_, lean_object* v_toBind_1899_, lean_object* v_a_1900_, lean_object* v_inst_1901_, lean_object* v_a_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0(v_toApplicative_1897_, v_inst_1898_, v_toBind_1899_, v_a_1900_, v_inst_1901_, v_a_1902_);
lean_dec(v_a_1900_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg(lean_object* v_inst_1904_, lean_object* v_inst_1905_, lean_object* v_inst_1906_, lean_object* v_a_1907_){
_start:
{
lean_object* v_toApplicative_1908_; lean_object* v_toBind_1909_; lean_object* v___f_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v_toApplicative_1908_ = lean_ctor_get(v_inst_1904_, 0);
lean_inc_ref(v_toApplicative_1908_);
v_toBind_1909_ = lean_ctor_get(v_inst_1904_, 1);
lean_inc_n(v_toBind_1909_, 2);
lean_dec_ref(v_inst_1904_);
lean_inc(v_inst_1905_);
lean_inc_n(v_a_1907_, 2);
v___f_1910_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1910_, 0, v_toApplicative_1908_);
lean_closure_set(v___f_1910_, 1, v_inst_1906_);
lean_closure_set(v___f_1910_, 2, v_toBind_1909_);
lean_closure_set(v___f_1910_, 3, v_a_1907_);
lean_closure_set(v___f_1910_, 4, v_inst_1905_);
v___x_1911_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1911_, 0, lean_box(0));
lean_closure_set(v___x_1911_, 1, lean_box(0));
lean_closure_set(v___x_1911_, 2, v_a_1907_);
v___x_1912_ = lean_apply_2(v_inst_1905_, lean_box(0), v___x_1911_);
v___x_1913_ = lean_apply_4(v_toBind_1909_, lean_box(0), lean_box(0), v___x_1912_, v___f_1910_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg___boxed(lean_object* v_inst_1914_, lean_object* v_inst_1915_, lean_object* v_inst_1916_, lean_object* v_a_1917_){
_start:
{
lean_object* v_res_1918_; 
v_res_1918_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg(v_inst_1914_, v_inst_1915_, v_inst_1916_, v_a_1917_);
lean_dec(v_a_1917_);
return v_res_1918_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27(lean_object* v_m_1919_, lean_object* v_00_u03b1_1920_, lean_object* v_inst_1921_, lean_object* v_inst_1922_, lean_object* v_inst_1923_, lean_object* v_a_1924_){
_start:
{
lean_object* v___x_1925_; 
v___x_1925_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___redArg(v_inst_1921_, v_inst_1922_, v_inst_1923_, v_a_1924_);
return v___x_1925_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___boxed(lean_object* v_m_1926_, lean_object* v_00_u03b1_1927_, lean_object* v_inst_1928_, lean_object* v_inst_1929_, lean_object* v_inst_1930_, lean_object* v_a_1931_){
_start:
{
lean_object* v_res_1932_; 
v_res_1932_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27(v_m_1926_, v_00_u03b1_1927_, v_inst_1928_, v_inst_1929_, v_inst_1930_, v_a_1931_);
lean_dec(v_a_1931_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg(lean_object* v_a_1933_){
_start:
{
lean_object* v___x_1935_; lean_object* v_producers_1936_; lean_object* v_consumers_1937_; uint8_t v_closed_1938_; lean_object* v___x_1940_; uint8_t v_isShared_1941_; uint8_t v_isSharedCheck_1963_; 
v___x_1935_ = lean_st_ref_get(v_a_1933_);
v_producers_1936_ = lean_ctor_get(v___x_1935_, 0);
v_consumers_1937_ = lean_ctor_get(v___x_1935_, 1);
v_closed_1938_ = lean_ctor_get_uint8(v___x_1935_, sizeof(void*)*2);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1940_ = v___x_1935_;
v_isShared_1941_ = v_isSharedCheck_1963_;
goto v_resetjp_1939_;
}
else
{
lean_inc(v_consumers_1937_);
lean_inc(v_producers_1936_);
lean_dec(v___x_1935_);
v___x_1940_ = lean_box(0);
v_isShared_1941_ = v_isSharedCheck_1963_;
goto v_resetjp_1939_;
}
v_resetjp_1939_:
{
lean_object* v___x_1942_; 
v___x_1942_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1936_);
if (!lean_is_scalar(v___x_1942_))
{
lean_object* v_val_1944_; lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1962_; 
v_val_1944_ = lean_ctor_get(v___x_1942_, 0);
v_isSharedCheck_1962_ = !lean_is_exclusive(v___x_1942_);
if (v_isSharedCheck_1962_ == 0)
{
v___x_1946_ = v___x_1942_;
v_isShared_1947_ = v_isSharedCheck_1962_;
goto v_resetjp_1945_;
}
else
{
lean_inc(v_val_1944_);
lean_dec(v___x_1942_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1962_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v_fst_1948_; lean_object* v_snd_1949_; lean_object* v_fst_1950_; lean_object* v_snd_1951_; lean_object* v___x_1953_; 
v_fst_1948_ = lean_ctor_get(v_val_1944_, 0);
lean_inc(v_fst_1948_);
v_snd_1949_ = lean_ctor_get(v_val_1944_, 1);
lean_inc(v_snd_1949_);
lean_dec(v_val_1944_);
v_fst_1950_ = lean_ctor_get(v_fst_1948_, 0);
lean_inc(v_fst_1950_);
v_snd_1951_ = lean_ctor_get(v_fst_1948_, 1);
lean_inc(v_snd_1951_);
lean_dec(v_fst_1948_);
if (v_isShared_1941_ == 0)
{
lean_ctor_set(v___x_1940_, 0, v_snd_1949_);
v___x_1953_ = v___x_1940_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1961_; 
v_reuseFailAlloc_1961_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1961_, 0, v_snd_1949_);
lean_ctor_set(v_reuseFailAlloc_1961_, 1, v_consumers_1937_);
lean_ctor_set_uint8(v_reuseFailAlloc_1961_, sizeof(void*)*2, v_closed_1938_);
v___x_1953_ = v_reuseFailAlloc_1961_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
lean_object* v___x_1954_; uint8_t v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1959_; 
v___x_1954_ = lean_st_ref_swap(v_a_1933_, v___x_1953_);
lean_dec(v___x_1954_);
v___x_1955_ = 1;
v___x_1956_ = lean_box(v___x_1955_);
v___x_1957_ = lean_io_promise_resolve(v___x_1956_, v_snd_1951_);
lean_dec(v_snd_1951_);
if (v_isShared_1947_ == 0)
{
lean_ctor_set(v___x_1946_, 0, v_fst_1950_);
v___x_1959_ = v___x_1946_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1960_; 
v_reuseFailAlloc_1960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1960_, 0, v_fst_1950_);
v___x_1959_ = v_reuseFailAlloc_1960_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
return v___x_1959_;
}
}
}
}
else
{
lean_object* v___x_1943_; 
lean_del_object(v___x_1940_);
lean_dec_ref(v_consumers_1937_);
v___x_1943_ = lean_box(0);
return v___x_1943_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg___boxed(lean_object* v_a_1964_, lean_object* v___y_1965_){
_start:
{
lean_object* v_res_1966_; 
v_res_1966_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg(v_a_1964_);
lean_dec(v_a_1964_);
return v_res_1966_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0(lean_object* v_00_u03b1_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v___x_1970_; 
v___x_1970_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg(v_a_1968_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___boxed(lean_object* v_00_u03b1_1971_, lean_object* v_a_1972_, lean_object* v___y_1973_){
_start:
{
lean_object* v_res_1974_; 
v_res_1974_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0(v_00_u03b1_1971_, v_a_1972_);
lean_dec(v_a_1972_);
return v_res_1974_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg(lean_object* v_ch_1976_){
_start:
{
lean_object* v___f_1978_; lean_object* v___x_1979_; 
v___f_1978_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg___closed__0));
v___x_1979_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_1976_, v___f_1978_);
return v___x_1979_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg___boxed(lean_object* v_ch_1980_, lean_object* v_a_1981_){
_start:
{
lean_object* v_res_1982_; 
v_res_1982_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg(v_ch_1980_);
return v_res_1982_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv(lean_object* v_00_u03b1_1983_, lean_object* v_ch_1984_){
_start:
{
lean_object* v___x_1986_; 
v___x_1986_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg(v_ch_1984_);
return v___x_1986_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___boxed(lean_object* v_00_u03b1_1987_, lean_object* v_ch_1988_, lean_object* v_a_1989_){
_start:
{
lean_object* v_res_1990_; 
v_res_1990_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv(v_00_u03b1_1987_, v_ch_1988_);
return v_res_1990_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___lam__1(lean_object* v___y_1991_){
_start:
{
lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1993_ = lean_st_ref_get(v___y_1991_);
v___x_1994_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_spec__0___redArg(v___y_1991_);
if (!lean_is_scalar(v___x_1994_))
{
lean_object* v___x_2015_; 
lean_dec(v___x_1993_);
v___x_2015_ = lean_task_pure(v___x_1994_);
return v___x_2015_;
}
else
{
uint8_t v_closed_1995_; 
v_closed_1995_ = lean_ctor_get_uint8(v___x_1993_, sizeof(void*)*2);
if (v_closed_1995_ == 0)
{
lean_object* v_producers_1996_; lean_object* v_consumers_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2013_; 
v_producers_1996_ = lean_ctor_get(v___x_1993_, 0);
v_consumers_1997_ = lean_ctor_get(v___x_1993_, 1);
v_isSharedCheck_2013_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2013_ == 0)
{
v___x_1999_ = v___x_1993_;
v_isShared_2000_ = v_isSharedCheck_2013_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_consumers_1997_);
lean_inc(v_producers_1996_);
lean_dec(v___x_1993_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2013_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v___f_2001_; uint8_t v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___f_2001_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2001_, 0, v___x_1994_);
v___x_2002_ = 1;
v___x_2003_ = lean_io_promise_new();
lean_inc(v___x_2003_);
v___x_2004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2004_, 0, v___x_2003_);
v___x_2005_ = l_Std_Queue_enqueue___redArg(v___x_2004_, v_consumers_1997_);
if (v_isShared_2000_ == 0)
{
lean_ctor_set(v___x_1999_, 1, v___x_2005_);
v___x_2007_ = v___x_1999_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_producers_1996_);
lean_ctor_set(v_reuseFailAlloc_2012_, 1, v___x_2005_);
lean_ctor_set_uint8(v_reuseFailAlloc_2012_, sizeof(void*)*2, v_closed_1995_);
v___x_2007_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___x_2008_ = lean_st_ref_swap(v___y_1991_, v___x_2007_);
lean_dec(v___x_2008_);
v___x_2009_ = lean_io_promise_result_opt(v___x_2003_);
lean_dec(v___x_2003_);
v___x_2010_ = lean_unsigned_to_nat(0u);
v___x_2011_ = lean_task_map(v___f_2001_, v___x_2009_, v___x_2010_, v___x_2002_);
return v___x_2011_;
}
}
}
else
{
lean_object* v___x_2014_; 
lean_dec(v___x_1993_);
v___x_2014_ = lean_task_pure(v___x_1994_);
return v___x_2014_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___lam__1___boxed(lean_object* v___y_2016_, lean_object* v___y_2017_){
_start:
{
lean_object* v_res_2018_; 
v_res_2018_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___lam__1(v___y_2016_);
lean_dec(v___y_2016_);
return v_res_2018_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg(lean_object* v_ch_2020_){
_start:
{
lean_object* v___f_2022_; lean_object* v___x_2023_; 
v___f_2022_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___closed__0));
v___x_2023_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_2020_, v___f_2022_);
return v___x_2023_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg___boxed(lean_object* v_ch_2024_, lean_object* v_a_2025_){
_start:
{
lean_object* v_res_2026_; 
v_res_2026_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg(v_ch_2024_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv(lean_object* v_00_u03b1_2027_, lean_object* v_ch_2028_){
_start:
{
lean_object* v___x_2030_; 
v___x_2030_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg(v_ch_2028_);
return v___x_2030_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___boxed(lean_object* v_00_u03b1_2031_, lean_object* v_ch_2032_, lean_object* v_a_2033_){
_start:
{
lean_object* v_res_2034_; 
v_res_2034_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv(v_00_u03b1_2031_, v_ch_2032_);
return v_res_2034_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0(lean_object* v_toApplicative_2035_, lean_object* v_a_2036_){
_start:
{
uint8_t v___y_2038_; lean_object* v_producers_2042_; uint8_t v_closed_2043_; uint8_t v___x_2044_; 
v_producers_2042_ = lean_ctor_get(v_a_2036_, 0);
v_closed_2043_ = lean_ctor_get_uint8(v_a_2036_, sizeof(void*)*2);
v___x_2044_ = l_Std_Queue_isEmpty___redArg(v_producers_2042_);
if (v___x_2044_ == 0)
{
uint8_t v___x_2045_; 
v___x_2045_ = 1;
v___y_2038_ = v___x_2045_;
goto v___jp_2037_;
}
else
{
v___y_2038_ = v_closed_2043_;
goto v___jp_2037_;
}
v___jp_2037_:
{
lean_object* v_toPure_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; 
v_toPure_2039_ = lean_ctor_get(v_toApplicative_2035_, 1);
lean_inc(v_toPure_2039_);
lean_dec_ref(v_toApplicative_2035_);
v___x_2040_ = lean_box(v___y_2038_);
v___x_2041_ = lean_apply_2(v_toPure_2039_, lean_box(0), v___x_2040_);
return v___x_2041_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_2046_, lean_object* v_a_2047_){
_start:
{
lean_object* v_res_2048_; 
v_res_2048_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0(v_toApplicative_2046_, v_a_2047_);
lean_dec_ref(v_a_2047_);
return v_res_2048_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg(lean_object* v_inst_2049_, lean_object* v_inst_2050_, lean_object* v_a_2051_){
_start:
{
lean_object* v_toApplicative_2052_; lean_object* v_toBind_2053_; lean_object* v___f_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; 
v_toApplicative_2052_ = lean_ctor_get(v_inst_2049_, 0);
lean_inc_ref(v_toApplicative_2052_);
v_toBind_2053_ = lean_ctor_get(v_inst_2049_, 1);
lean_inc(v_toBind_2053_);
lean_dec_ref(v_inst_2049_);
v___f_2054_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2054_, 0, v_toApplicative_2052_);
lean_inc(v_a_2051_);
v___x_2055_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2055_, 0, lean_box(0));
lean_closure_set(v___x_2055_, 1, lean_box(0));
lean_closure_set(v___x_2055_, 2, v_a_2051_);
v___x_2056_ = lean_apply_2(v_inst_2050_, lean_box(0), v___x_2055_);
v___x_2057_ = lean_apply_4(v_toBind_2053_, lean_box(0), lean_box(0), v___x_2056_, v___f_2054_);
return v___x_2057_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___boxed(lean_object* v_inst_2058_, lean_object* v_inst_2059_, lean_object* v_a_2060_){
_start:
{
lean_object* v_res_2061_; 
v_res_2061_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg(v_inst_2058_, v_inst_2059_, v_a_2060_);
lean_dec(v_a_2060_);
return v_res_2061_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27(lean_object* v_m_2062_, lean_object* v_00_u03b1_2063_, lean_object* v_inst_2064_, lean_object* v_inst_2065_, lean_object* v_a_2066_){
_start:
{
lean_object* v_toApplicative_2067_; lean_object* v_toBind_2068_; lean_object* v___f_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; 
v_toApplicative_2067_ = lean_ctor_get(v_inst_2064_, 0);
lean_inc_ref(v_toApplicative_2067_);
v_toBind_2068_ = lean_ctor_get(v_inst_2064_, 1);
lean_inc(v_toBind_2068_);
lean_dec_ref(v_inst_2064_);
v___f_2069_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2069_, 0, v_toApplicative_2067_);
lean_inc(v_a_2066_);
v___x_2070_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2070_, 0, lean_box(0));
lean_closure_set(v___x_2070_, 1, lean_box(0));
lean_closure_set(v___x_2070_, 2, v_a_2066_);
v___x_2071_ = lean_apply_2(v_inst_2065_, lean_box(0), v___x_2070_);
v___x_2072_ = lean_apply_4(v_toBind_2068_, lean_box(0), lean_box(0), v___x_2071_, v___f_2069_);
return v___x_2072_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27___boxed(lean_object* v_m_2073_, lean_object* v_00_u03b1_2074_, lean_object* v_inst_2075_, lean_object* v_inst_2076_, lean_object* v_a_2077_){
_start:
{
lean_object* v_res_2078_; 
v_res_2078_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvReady_x27(v_m_2073_, v_00_u03b1_2074_, v_inst_2075_, v_inst_2076_, v_a_2077_);
lean_dec(v_a_2077_);
return v_res_2078_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1(lean_object* v_snd_2079_, lean_object* v___f_2080_, lean_object* v_x_2081_){
_start:
{
if (lean_ptr_tag(v_x_2081_) == 0)
{
lean_object* v_a_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2091_; 
lean_dec_ref(v___f_2080_);
v_a_2083_ = lean_ctor_get(v_x_2081_, 0);
v_isSharedCheck_2091_ = !lean_is_exclusive(v_x_2081_);
if (v_isSharedCheck_2091_ == 0)
{
v___x_2085_ = v_x_2081_;
v_isShared_2086_ = v_isSharedCheck_2091_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_a_2083_);
lean_dec(v_x_2081_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2091_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v___x_2088_; 
if (v_isShared_2086_ == 0)
{
v___x_2088_ = v___x_2085_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v_a_2083_);
v___x_2088_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
lean_object* v___x_2089_; 
v___x_2089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2089_, 0, v___x_2088_);
return v___x_2089_;
}
}
}
else
{
lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2105_; 
v_isSharedCheck_2105_ = !lean_is_exclusive(v_x_2081_);
if (v_isSharedCheck_2105_ == 0)
{
lean_object* v_unused_2106_; 
v_unused_2106_ = lean_ctor_get(v_x_2081_, 0);
lean_dec(v_unused_2106_);
v___x_2093_ = v_x_2081_;
v_isShared_2094_ = v_isSharedCheck_2105_;
goto v_resetjp_2092_;
}
else
{
lean_dec(v_x_2081_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2105_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
uint8_t v___x_2095_; lean_object* v___x_2096_; uint8_t v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2101_; 
v___x_2095_ = 1;
v___x_2096_ = lean_unsigned_to_nat(0u);
v___x_2097_ = 0;
v___x_2098_ = lean_box(v___x_2095_);
v___x_2099_ = lean_io_promise_resolve(v___x_2098_, v_snd_2079_);
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 0, v___x_2099_);
v___x_2101_ = v___x_2093_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v___x_2099_);
v___x_2101_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2102_, 0, v___x_2101_);
v___x_2103_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2096_, v___x_2097_, v___x_2102_, v___f_2080_);
return v___x_2103_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1___boxed(lean_object* v_snd_2107_, lean_object* v___f_2108_, lean_object* v_x_2109_, lean_object* v___y_2110_){
_start:
{
lean_object* v_res_2111_; 
v_res_2111_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1(v_snd_2107_, v___f_2108_, v_x_2109_);
lean_dec(v_snd_2107_);
return v_res_2111_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0(lean_object* v_a_2112_, lean_object* v_x_2113_){
_start:
{
if (lean_ptr_tag(v_x_2113_) == 0)
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2123_; 
v_a_2115_ = lean_ctor_get(v_x_2113_, 0);
v_isSharedCheck_2123_ = !lean_is_exclusive(v_x_2113_);
if (v_isSharedCheck_2123_ == 0)
{
v___x_2117_ = v_x_2113_;
v_isShared_2118_ = v_isSharedCheck_2123_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v_x_2113_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2123_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2120_; 
if (v_isShared_2118_ == 0)
{
v___x_2120_ = v___x_2117_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_a_2115_);
v___x_2120_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
lean_object* v___x_2121_; 
v___x_2121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2120_);
return v___x_2121_;
}
}
}
else
{
lean_object* v_a_2124_; lean_object* v_producers_2125_; lean_object* v_consumers_2126_; uint8_t v_closed_2127_; lean_object* v___x_2129_; uint8_t v_isShared_2130_; uint8_t v_isSharedCheck_2148_; 
v_a_2124_ = lean_ctor_get(v_x_2113_, 0);
lean_inc(v_a_2124_);
lean_dec_ref_known(v_x_2113_, 1);
v_producers_2125_ = lean_ctor_get(v_a_2124_, 0);
v_consumers_2126_ = lean_ctor_get(v_a_2124_, 1);
v_closed_2127_ = lean_ctor_get_uint8(v_a_2124_, sizeof(void*)*2);
v_isSharedCheck_2148_ = !lean_is_exclusive(v_a_2124_);
if (v_isSharedCheck_2148_ == 0)
{
v___x_2129_ = v_a_2124_;
v_isShared_2130_ = v_isSharedCheck_2148_;
goto v_resetjp_2128_;
}
else
{
lean_inc(v_consumers_2126_);
lean_inc(v_producers_2125_);
lean_dec(v_a_2124_);
v___x_2129_ = lean_box(0);
v_isShared_2130_ = v_isSharedCheck_2148_;
goto v_resetjp_2128_;
}
v_resetjp_2128_:
{
lean_object* v___x_2131_; 
v___x_2131_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_2125_);
if (!lean_is_scalar(v___x_2131_))
{
lean_object* v_val_2133_; lean_object* v_fst_2134_; lean_object* v_snd_2135_; lean_object* v_fst_2136_; lean_object* v_snd_2137_; lean_object* v___f_2138_; lean_object* v___f_2139_; lean_object* v___x_2141_; 
v_val_2133_ = lean_ctor_get(v___x_2131_, 0);
lean_inc(v_val_2133_);
lean_dec_ref_known(v___x_2131_, 1);
v_fst_2134_ = lean_ctor_get(v_val_2133_, 0);
lean_inc(v_fst_2134_);
v_snd_2135_ = lean_ctor_get(v_val_2133_, 1);
lean_inc(v_snd_2135_);
lean_dec(v_val_2133_);
v_fst_2136_ = lean_ctor_get(v_fst_2134_, 0);
lean_inc(v_fst_2136_);
v_snd_2137_ = lean_ctor_get(v_fst_2134_, 1);
lean_inc(v_snd_2137_);
lean_dec(v_fst_2134_);
v___f_2138_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2138_, 0, v_fst_2136_);
v___f_2139_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2139_, 0, v_snd_2137_);
lean_closure_set(v___f_2139_, 1, v___f_2138_);
if (v_isShared_2130_ == 0)
{
lean_ctor_set(v___x_2129_, 0, v_snd_2135_);
v___x_2141_ = v___x_2129_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v_snd_2135_);
lean_ctor_set(v_reuseFailAlloc_2147_, 1, v_consumers_2126_);
lean_ctor_set_uint8(v_reuseFailAlloc_2147_, sizeof(void*)*2, v_closed_2127_);
v___x_2141_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
lean_object* v___x_2142_; uint8_t v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; 
v___x_2142_ = lean_unsigned_to_nat(0u);
v___x_2143_ = 0;
v___x_2144_ = lean_st_ref_swap(v_a_2112_, v___x_2141_);
lean_dec(v___x_2144_);
v___x_2145_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
v___x_2146_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2142_, v___x_2143_, v___x_2145_, v___f_2139_);
return v___x_2146_;
}
}
else
{
lean_object* v___x_2132_; 
lean_del_object(v___x_2129_);
lean_dec_ref(v_consumers_2126_);
v___x_2132_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__1));
return v___x_2132_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0___boxed(lean_object* v_a_2149_, lean_object* v_x_2150_, lean_object* v___y_2151_){
_start:
{
lean_object* v_res_2152_; 
v_res_2152_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0(v_a_2149_, v_x_2150_);
lean_dec(v_a_2149_);
return v_res_2152_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(lean_object* v_a_2153_){
_start:
{
lean_object* v___f_2155_; lean_object* v___x_2156_; uint8_t v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
lean_inc(v_a_2153_);
v___f_2155_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2155_, 0, v_a_2153_);
v___x_2156_ = lean_unsigned_to_nat(0u);
v___x_2157_ = 0;
v___x_2158_ = lean_st_ref_get(v_a_2153_);
v___x_2159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2158_);
v___x_2160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2160_, 0, v___x_2159_);
v___x_2161_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2156_, v___x_2157_, v___x_2160_, v___f_2155_);
return v___x_2161_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg___boxed(lean_object* v_a_2162_, lean_object* v___y_2163_){
_start:
{
lean_object* v_res_2164_; 
v_res_2164_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(v_a_2162_);
lean_dec(v_a_2162_);
return v_res_2164_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0(lean_object* v_00_u03b1_2165_, lean_object* v_a_2166_){
_start:
{
lean_object* v___x_2168_; 
v___x_2168_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(v_a_2166_);
return v___x_2168_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_2169_, lean_object* v_a_2170_, lean_object* v___y_2171_){
_start:
{
lean_object* v_res_2172_; 
v_res_2172_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0(v_00_u03b1_2169_, v_a_2170_);
lean_dec(v_a_2170_);
return v_res_2172_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1(lean_object* v_lose_2173_, lean_object* v___y_2174_, lean_object* v___f_2175_, lean_object* v_x_2176_){
_start:
{
if (lean_ptr_tag(v_x_2176_) == 0)
{
lean_object* v_a_2178_; lean_object* v___x_2180_; uint8_t v_isShared_2181_; uint8_t v_isSharedCheck_2186_; 
lean_dec_ref(v___f_2175_);
lean_dec_ref(v_lose_2173_);
v_a_2178_ = lean_ctor_get(v_x_2176_, 0);
v_isSharedCheck_2186_ = !lean_is_exclusive(v_x_2176_);
if (v_isSharedCheck_2186_ == 0)
{
v___x_2180_ = v_x_2176_;
v_isShared_2181_ = v_isSharedCheck_2186_;
goto v_resetjp_2179_;
}
else
{
lean_inc(v_a_2178_);
lean_dec(v_x_2176_);
v___x_2180_ = lean_box(0);
v_isShared_2181_ = v_isSharedCheck_2186_;
goto v_resetjp_2179_;
}
v_resetjp_2179_:
{
lean_object* v___x_2183_; 
if (v_isShared_2181_ == 0)
{
v___x_2183_ = v___x_2180_;
goto v_reusejp_2182_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v_a_2178_);
v___x_2183_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2182_;
}
v_reusejp_2182_:
{
lean_object* v___x_2184_; 
v___x_2184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2184_, 0, v___x_2183_);
return v___x_2184_;
}
}
}
else
{
lean_object* v_a_2187_; uint8_t v___x_2188_; 
v_a_2187_ = lean_ctor_get(v_x_2176_, 0);
lean_inc(v_a_2187_);
lean_dec_ref_known(v_x_2176_, 1);
v___x_2188_ = lean_unbox(v_a_2187_);
lean_dec(v_a_2187_);
if (v___x_2188_ == 0)
{
lean_object* v___x_2189_; 
lean_dec_ref(v___f_2175_);
lean_inc(v___y_2174_);
v___x_2189_ = lean_apply_2(v_lose_2173_, v___y_2174_, lean_box(0));
return v___x_2189_;
}
else
{
lean_object* v___x_2190_; uint8_t v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
lean_dec_ref(v_lose_2173_);
v___x_2190_ = lean_unsigned_to_nat(0u);
v___x_2191_ = 0;
v___x_2192_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(v___y_2174_);
v___x_2193_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2190_, v___x_2191_, v___x_2192_, v___f_2175_);
return v___x_2193_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1___boxed(lean_object* v_lose_2194_, lean_object* v___y_2195_, lean_object* v___f_2196_, lean_object* v_x_2197_, lean_object* v___y_2198_){
_start:
{
lean_object* v_res_2199_; 
v_res_2199_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1(v_lose_2194_, v___y_2195_, v___f_2196_, v_x_2197_);
lean_dec(v___y_2195_);
return v_res_2199_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg(lean_object* v_w_2200_, lean_object* v_lose_2201_, lean_object* v___y_2202_){
_start:
{
lean_object* v_finished_2204_; lean_object* v_promise_2205_; lean_object* v___f_2206_; lean_object* v___f_2207_; lean_object* v___x_2208_; uint8_t v___x_2209_; lean_object* v___x_2210_; uint8_t v___y_2212_; uint8_t v___x_2220_; 
v_finished_2204_ = lean_ctor_get(v_w_2200_, 0);
lean_inc(v_finished_2204_);
v_promise_2205_ = lean_ctor_get(v_w_2200_, 1);
lean_inc(v_promise_2205_);
lean_dec_ref(v_w_2200_);
v___f_2206_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__1___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2206_, 0, v_promise_2205_);
lean_inc(v___y_2202_);
v___f_2207_ = lean_alloc_closure((void*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_2207_, 0, v_lose_2201_);
lean_closure_set(v___f_2207_, 1, v___y_2202_);
lean_closure_set(v___f_2207_, 2, v___f_2206_);
v___x_2208_ = lean_unsigned_to_nat(0u);
v___x_2209_ = 0;
v___x_2210_ = lean_st_ref_take(v_finished_2204_);
v___x_2220_ = lean_unbox(v___x_2210_);
lean_dec(v___x_2210_);
if (v___x_2220_ == 0)
{
uint8_t v___x_2221_; 
v___x_2221_ = 1;
v___y_2212_ = v___x_2221_;
goto v___jp_2211_;
}
else
{
v___y_2212_ = v___x_2209_;
goto v___jp_2211_;
}
v___jp_2211_:
{
uint8_t v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2213_ = 1;
v___x_2214_ = lean_box(v___x_2213_);
v___x_2215_ = lean_st_ref_put(v_finished_2204_, v___x_2214_);
lean_dec(v_finished_2204_);
v___x_2216_ = lean_box(v___y_2212_);
v___x_2217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
v___x_2218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2218_, 0, v___x_2217_);
v___x_2219_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2208_, v___x_2209_, v___x_2218_, v___f_2207_);
return v___x_2219_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg___boxed(lean_object* v_w_2222_, lean_object* v_lose_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_){
_start:
{
lean_object* v_res_2226_; 
v_res_2226_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg(v_w_2222_, v_lose_2223_, v___y_2224_);
lean_dec(v___y_2224_);
return v_res_2226_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1(lean_object* v_00_u03b1_2227_, lean_object* v_w_2228_, lean_object* v_lose_2229_, lean_object* v___y_2230_){
_start:
{
lean_object* v___x_2232_; 
v___x_2232_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg(v_w_2228_, v_lose_2229_, v___y_2230_);
return v___x_2232_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___boxed(lean_object* v_00_u03b1_2233_, lean_object* v_w_2234_, lean_object* v_lose_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_){
_start:
{
lean_object* v_res_2238_; 
v_res_2238_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1(v_00_u03b1_2233_, v_w_2234_, v_lose_2235_, v___y_2236_);
lean_dec(v___y_2236_);
return v_res_2238_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__1(lean_object* v_x_2239_){
_start:
{
uint8_t v___y_2242_; 
if (lean_ptr_tag(v_x_2239_) == 0)
{
lean_object* v_a_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2254_; 
v_a_2246_ = lean_ctor_get(v_x_2239_, 0);
v_isSharedCheck_2254_ = !lean_is_exclusive(v_x_2239_);
if (v_isSharedCheck_2254_ == 0)
{
v___x_2248_ = v_x_2239_;
v_isShared_2249_ = v_isSharedCheck_2254_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_a_2246_);
lean_dec(v_x_2239_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2254_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2251_; 
if (v_isShared_2249_ == 0)
{
v___x_2251_ = v___x_2248_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_a_2246_);
v___x_2251_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
lean_object* v___x_2252_; 
v___x_2252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2252_, 0, v___x_2251_);
return v___x_2252_;
}
}
}
else
{
lean_object* v_a_2255_; lean_object* v_producers_2256_; uint8_t v_closed_2257_; uint8_t v___x_2258_; 
v_a_2255_ = lean_ctor_get(v_x_2239_, 0);
lean_inc(v_a_2255_);
lean_dec_ref_known(v_x_2239_, 1);
v_producers_2256_ = lean_ctor_get(v_a_2255_, 0);
lean_inc_ref(v_producers_2256_);
v_closed_2257_ = lean_ctor_get_uint8(v_a_2255_, sizeof(void*)*2);
lean_dec(v_a_2255_);
v___x_2258_ = l_Std_Queue_isEmpty___redArg(v_producers_2256_);
lean_dec_ref(v_producers_2256_);
if (v___x_2258_ == 0)
{
uint8_t v___x_2259_; 
v___x_2259_ = 1;
v___y_2242_ = v___x_2259_;
goto v___jp_2241_;
}
else
{
v___y_2242_ = v_closed_2257_;
goto v___jp_2241_;
}
}
v___jp_2241_:
{
lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2243_ = lean_box(v___y_2242_);
v___x_2244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2244_, 0, v___x_2243_);
v___x_2245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2245_, 0, v___x_2244_);
return v___x_2245_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__1___boxed(lean_object* v_x_2260_, lean_object* v___y_2261_){
_start:
{
lean_object* v_res_2262_; 
v_res_2262_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__1(v_x_2260_);
return v_res_2262_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2(lean_object* v___y_2263_, lean_object* v_waiter_2264_, lean_object* v_x_2265_){
_start:
{
if (lean_ptr_tag(v_x_2265_) == 0)
{
lean_object* v_a_2267_; lean_object* v___x_2269_; uint8_t v_isShared_2270_; uint8_t v_isSharedCheck_2275_; 
lean_dec_ref(v_waiter_2264_);
v_a_2267_ = lean_ctor_get(v_x_2265_, 0);
v_isSharedCheck_2275_ = !lean_is_exclusive(v_x_2265_);
if (v_isSharedCheck_2275_ == 0)
{
v___x_2269_ = v_x_2265_;
v_isShared_2270_ = v_isSharedCheck_2275_;
goto v_resetjp_2268_;
}
else
{
lean_inc(v_a_2267_);
lean_dec(v_x_2265_);
v___x_2269_ = lean_box(0);
v_isShared_2270_ = v_isSharedCheck_2275_;
goto v_resetjp_2268_;
}
v_resetjp_2268_:
{
lean_object* v___x_2272_; 
if (v_isShared_2270_ == 0)
{
v___x_2272_ = v___x_2269_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v_a_2267_);
v___x_2272_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
lean_object* v___x_2273_; 
v___x_2273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2273_, 0, v___x_2272_);
return v___x_2273_;
}
}
}
else
{
lean_object* v_a_2276_; uint8_t v___x_2277_; 
v_a_2276_ = lean_ctor_get(v_x_2265_, 0);
lean_inc(v_a_2276_);
lean_dec_ref_known(v_x_2265_, 1);
v___x_2277_ = lean_unbox(v_a_2276_);
lean_dec(v_a_2276_);
if (v___x_2277_ == 0)
{
lean_object* v___x_2278_; lean_object* v_producers_2279_; lean_object* v_consumers_2280_; uint8_t v_closed_2281_; lean_object* v___x_2283_; uint8_t v_isShared_2284_; uint8_t v_isSharedCheck_2292_; 
v___x_2278_ = lean_st_ref_take(v___y_2263_);
v_producers_2279_ = lean_ctor_get(v___x_2278_, 0);
v_consumers_2280_ = lean_ctor_get(v___x_2278_, 1);
v_closed_2281_ = lean_ctor_get_uint8(v___x_2278_, sizeof(void*)*2);
v_isSharedCheck_2292_ = !lean_is_exclusive(v___x_2278_);
if (v_isSharedCheck_2292_ == 0)
{
v___x_2283_ = v___x_2278_;
v_isShared_2284_ = v_isSharedCheck_2292_;
goto v_resetjp_2282_;
}
else
{
lean_inc(v_consumers_2280_);
lean_inc(v_producers_2279_);
lean_dec(v___x_2278_);
v___x_2283_ = lean_box(0);
v_isShared_2284_ = v_isSharedCheck_2292_;
goto v_resetjp_2282_;
}
v_resetjp_2282_:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2288_; 
v___x_2285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2285_, 0, v_waiter_2264_);
v___x_2286_ = l_Std_Queue_enqueue___redArg(v___x_2285_, v_consumers_2280_);
if (v_isShared_2284_ == 0)
{
lean_ctor_set(v___x_2283_, 1, v___x_2286_);
v___x_2288_ = v___x_2283_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_producers_2279_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v___x_2286_);
lean_ctor_set_uint8(v_reuseFailAlloc_2291_, sizeof(void*)*2, v_closed_2281_);
v___x_2288_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
lean_object* v___x_2289_; lean_object* v___x_2290_; 
v___x_2289_ = lean_st_ref_put(v___y_2263_, v___x_2288_);
v___x_2290_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_2290_;
}
}
}
else
{
lean_object* v_lose_2293_; lean_object* v___x_2294_; 
v_lose_2293_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__3___closed__0));
v___x_2294_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__1___redArg(v_waiter_2264_, v_lose_2293_, v___y_2263_);
return v___x_2294_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2___boxed(lean_object* v___y_2295_, lean_object* v_waiter_2296_, lean_object* v_x_2297_, lean_object* v___y_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2(v___y_2295_, v_waiter_2296_, v_x_2297_);
lean_dec(v___y_2295_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0(lean_object* v_waiter_2300_, lean_object* v___f_2301_, lean_object* v___y_2302_){
_start:
{
lean_object* v___f_2304_; lean_object* v___x_2305_; uint8_t v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; 
lean_inc(v___y_2302_);
v___f_2304_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2304_, 0, v___y_2302_);
lean_closure_set(v___f_2304_, 1, v_waiter_2300_);
v___x_2305_ = lean_unsigned_to_nat(0u);
v___x_2306_ = 0;
v___x_2307_ = lean_st_ref_get(v___y_2302_);
v___x_2308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2307_);
v___x_2309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2309_, 0, v___x_2308_);
v___x_2310_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2305_, v___x_2306_, v___x_2309_, v___f_2301_);
v___x_2311_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2305_, v___x_2306_, v___x_2310_, v___f_2304_);
return v___x_2311_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0___boxed(lean_object* v_waiter_2312_, lean_object* v___f_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_){
_start:
{
lean_object* v_res_2316_; 
v_res_2316_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0(v_waiter_2312_, v___f_2313_, v___y_2314_);
lean_dec(v___y_2314_);
return v_res_2316_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3(lean_object* v___f_2317_, lean_object* v_ch_2318_, lean_object* v_waiter_2319_){
_start:
{
lean_object* v___f_2321_; lean_object* v___x_2322_; 
v___f_2321_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2321_, 0, v_waiter_2319_);
lean_closure_set(v___f_2321_, 1, v___f_2317_);
v___x_2322_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___redArg(v_ch_2318_, v___f_2321_);
return v___x_2322_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3___boxed(lean_object* v___f_2323_, lean_object* v_ch_2324_, lean_object* v_waiter_2325_, lean_object* v___y_2326_){
_start:
{
lean_object* v_res_2327_; 
v_res_2327_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3(v___f_2323_, v_ch_2324_, v_waiter_2325_);
return v_res_2327_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5(lean_object* v___y_2328_, lean_object* v___f_2329_, lean_object* v_x_2330_){
_start:
{
if (lean_ptr_tag(v_x_2330_) == 0)
{
lean_object* v_a_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2340_; 
lean_dec_ref(v___f_2329_);
v_a_2332_ = lean_ctor_get(v_x_2330_, 0);
v_isSharedCheck_2340_ = !lean_is_exclusive(v_x_2330_);
if (v_isSharedCheck_2340_ == 0)
{
v___x_2334_ = v_x_2330_;
v_isShared_2335_ = v_isSharedCheck_2340_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_a_2332_);
lean_dec(v_x_2330_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2340_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2337_; 
if (v_isShared_2335_ == 0)
{
v___x_2337_ = v___x_2334_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v_a_2332_);
v___x_2337_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
lean_object* v___x_2338_; 
v___x_2338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2338_, 0, v___x_2337_);
return v___x_2338_;
}
}
}
else
{
lean_object* v_a_2341_; uint8_t v___x_2342_; 
v_a_2341_ = lean_ctor_get(v_x_2330_, 0);
lean_inc(v_a_2341_);
lean_dec_ref_known(v_x_2330_, 1);
v___x_2342_ = lean_unbox(v_a_2341_);
lean_dec(v_a_2341_);
if (v___x_2342_ == 0)
{
lean_object* v___x_2343_; 
lean_dec_ref(v___f_2329_);
v___x_2343_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__1));
return v___x_2343_;
}
else
{
lean_object* v___x_2344_; uint8_t v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2344_ = lean_unsigned_to_nat(0u);
v___x_2345_ = 0;
v___x_2346_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__0___redArg(v___y_2328_);
v___x_2347_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2344_, v___x_2345_, v___x_2346_, v___f_2329_);
return v___x_2347_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5___boxed(lean_object* v___y_2348_, lean_object* v___f_2349_, lean_object* v_x_2350_, lean_object* v___y_2351_){
_start:
{
lean_object* v_res_2352_; 
v_res_2352_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5(v___y_2348_, v___f_2349_, v_x_2350_);
lean_dec(v___y_2348_);
return v_res_2352_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__4(lean_object* v___f_2353_, lean_object* v___f_2354_, lean_object* v___y_2355_){
_start:
{
lean_object* v___f_2357_; lean_object* v___x_2358_; uint8_t v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
lean_inc(v___y_2355_);
v___f_2357_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__5___boxed), 4, 2);
lean_closure_set(v___f_2357_, 0, v___y_2355_);
lean_closure_set(v___f_2357_, 1, v___f_2353_);
v___x_2358_ = lean_unsigned_to_nat(0u);
v___x_2359_ = 0;
v___x_2360_ = lean_st_ref_get(v___y_2355_);
v___x_2361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2360_);
v___x_2362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2362_, 0, v___x_2361_);
v___x_2363_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2358_, v___x_2359_, v___x_2362_, v___f_2354_);
v___x_2364_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2358_, v___x_2359_, v___x_2363_, v___f_2357_);
return v___x_2364_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__4___boxed(lean_object* v___f_2365_, lean_object* v___f_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_){
_start:
{
lean_object* v_res_2369_; 
v_res_2369_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__4(v___f_2365_, v___f_2366_, v___y_2367_);
lean_dec(v___y_2367_);
return v_res_2369_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6(lean_object* v_producers_2370_, uint8_t v_closed_2371_, lean_object* v___y_2372_, lean_object* v_x_2373_){
_start:
{
if (lean_ptr_tag(v_x_2373_) == 0)
{
lean_object* v_a_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2383_; 
lean_dec_ref(v_producers_2370_);
v_a_2375_ = lean_ctor_get(v_x_2373_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v_x_2373_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2377_ = v_x_2373_;
v_isShared_2378_ = v_isSharedCheck_2383_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_a_2375_);
lean_dec(v_x_2373_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2383_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v___x_2380_; 
if (v_isShared_2378_ == 0)
{
v___x_2380_ = v___x_2377_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v_a_2375_);
v___x_2380_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
lean_object* v___x_2381_; 
v___x_2381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2380_);
return v___x_2381_;
}
}
}
else
{
lean_object* v_a_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; 
v_a_2384_ = lean_ctor_get(v_x_2373_, 0);
lean_inc(v_a_2384_);
lean_dec_ref_known(v_x_2373_, 1);
v___x_2385_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2385_, 0, v_producers_2370_);
lean_ctor_set(v___x_2385_, 1, v_a_2384_);
lean_ctor_set_uint8(v___x_2385_, sizeof(void*)*2, v_closed_2371_);
v___x_2386_ = lean_st_ref_swap(v___y_2372_, v___x_2385_);
lean_dec(v___x_2386_);
v___x_2387_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_2387_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6___boxed(lean_object* v_producers_2388_, lean_object* v_closed_2389_, lean_object* v___y_2390_, lean_object* v_x_2391_, lean_object* v___y_2392_){
_start:
{
uint8_t v_closed_boxed_2393_; lean_object* v_res_2394_; 
v_closed_boxed_2393_ = lean_unbox(v_closed_2389_);
v_res_2394_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6(v_producers_2388_, v_closed_boxed_2393_, v___y_2390_, v_x_2391_);
lean_dec(v___y_2390_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v_tail_2395_, lean_object* v_x_2396_, lean_object* v_head_2397_, lean_object* v_x_2398_, lean_object* v___y_2399_){
_start:
{
lean_object* v_res_2400_; 
v_res_2400_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0(v_tail_2395_, v_x_2396_, v_head_2397_, v_x_2398_);
return v_res_2400_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(lean_object* v_x_2401_, lean_object* v_x_2402_){
_start:
{
if (!lean_is_scalar(v_x_2401_))
{
lean_object* v_head_2406_; lean_object* v_tail_2407_; lean_object* v___f_2408_; lean_object* v___x_2409_; uint8_t v___x_2410_; 
v_head_2406_ = lean_ctor_get(v_x_2401_, 0);
lean_inc_n(v_head_2406_, 2);
v_tail_2407_ = lean_ctor_get(v_x_2401_, 1);
lean_inc(v_tail_2407_);
lean_dec_ref_known(v_x_2401_, 2);
v___f_2408_ = lean_alloc_closure((void*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_2408_, 0, v_tail_2407_);
lean_closure_set(v___f_2408_, 1, v_x_2402_);
lean_closure_set(v___f_2408_, 2, v_head_2406_);
v___x_2409_ = lean_unsigned_to_nat(0u);
v___x_2410_ = 0;
if (lean_obj_tag(v_head_2406_) == 0)
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
lean_dec_ref_known(v_head_2406_, 1);
v___x_2411_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__1));
v___x_2412_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2409_, v___x_2410_, v___x_2411_, v___f_2408_);
return v___x_2412_;
}
else
{
lean_object* v_finished_2413_; lean_object* v___x_2415_; uint8_t v_isShared_2416_; uint8_t v_isSharedCheck_2426_; 
v_finished_2413_ = lean_ctor_get(v_head_2406_, 0);
v_isSharedCheck_2426_ = !lean_is_exclusive(v_head_2406_);
if (v_isSharedCheck_2426_ == 0)
{
v___x_2415_ = v_head_2406_;
v_isShared_2416_ = v_isSharedCheck_2426_;
goto v_resetjp_2414_;
}
else
{
lean_inc(v_finished_2413_);
lean_dec(v_head_2406_);
v___x_2415_ = lean_box(0);
v_isShared_2416_ = v_isSharedCheck_2426_;
goto v_resetjp_2414_;
}
v_resetjp_2414_:
{
lean_object* v_finished_2417_; lean_object* v___f_2418_; lean_object* v___x_2419_; lean_object* v___x_2421_; 
v_finished_2417_ = lean_ctor_get(v_finished_2413_, 0);
lean_inc(v_finished_2417_);
lean_dec_ref(v_finished_2413_);
v___f_2418_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__2));
v___x_2419_ = lean_st_ref_get(v_finished_2417_);
lean_dec(v_finished_2417_);
if (v_isShared_2416_ == 0)
{
lean_ctor_set(v___x_2415_, 0, v___x_2419_);
v___x_2421_ = v___x_2415_;
goto v_reusejp_2420_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v___x_2419_);
v___x_2421_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2420_;
}
v_reusejp_2420_:
{
lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; 
v___x_2422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2422_, 0, v___x_2421_);
v___x_2423_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2409_, v___x_2410_, v___x_2422_, v___f_2418_);
v___x_2424_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2409_, v___x_2410_, v___x_2423_, v___f_2408_);
return v___x_2424_;
}
}
}
}
else
{
lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___x_2404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2404_, 0, v_x_2402_);
v___x_2405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2405_, 0, v___x_2404_);
return v___x_2405_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___lam__0(lean_object* v_tail_2427_, lean_object* v_x_2428_, lean_object* v_head_2429_, lean_object* v_x_2430_){
_start:
{
if (lean_ptr_tag(v_x_2430_) == 0)
{
lean_object* v_a_2432_; lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2440_; 
lean_dec_ref(v_head_2429_);
lean_dec(v_x_2428_);
lean_dec(v_tail_2427_);
v_a_2432_ = lean_ctor_get(v_x_2430_, 0);
v_isSharedCheck_2440_ = !lean_is_exclusive(v_x_2430_);
if (v_isSharedCheck_2440_ == 0)
{
v___x_2434_ = v_x_2430_;
v_isShared_2435_ = v_isSharedCheck_2440_;
goto v_resetjp_2433_;
}
else
{
lean_inc(v_a_2432_);
lean_dec(v_x_2430_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2440_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v___x_2437_; 
if (v_isShared_2435_ == 0)
{
v___x_2437_ = v___x_2434_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v_a_2432_);
v___x_2437_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
lean_object* v___x_2438_; 
v___x_2438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2438_, 0, v___x_2437_);
return v___x_2438_;
}
}
}
else
{
lean_object* v_a_2441_; uint8_t v___x_2442_; 
v_a_2441_ = lean_ctor_get(v_x_2430_, 0);
lean_inc(v_a_2441_);
lean_dec_ref_known(v_x_2430_, 1);
v___x_2442_ = lean_unbox(v_a_2441_);
lean_dec(v_a_2441_);
if (v___x_2442_ == 0)
{
lean_object* v___x_2443_; 
lean_dec_ref(v_head_2429_);
v___x_2443_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_tail_2427_, v_x_2428_);
return v___x_2443_;
}
else
{
lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2444_, 0, v_head_2429_);
lean_ctor_set(v___x_2444_, 1, v_x_2428_);
v___x_2445_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_tail_2427_, v___x_2444_);
return v___x_2445_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg___boxed(lean_object* v_x_2446_, lean_object* v_x_2447_, lean_object* v___y_2448_){
_start:
{
lean_object* v_res_2449_; 
v_res_2449_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_x_2446_, v_x_2447_);
return v_res_2449_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3(lean_object* v___x_2450_, lean_object* v_eList_2451_, lean_object* v___f_2452_, lean_object* v_x_2453_){
_start:
{
if (lean_ptr_tag(v_x_2453_) == 0)
{
lean_object* v_a_2455_; lean_object* v___x_2457_; uint8_t v_isShared_2458_; uint8_t v_isSharedCheck_2463_; 
lean_dec_ref(v___f_2452_);
lean_dec(v_eList_2451_);
lean_dec(v___x_2450_);
v_a_2455_ = lean_ctor_get(v_x_2453_, 0);
v_isSharedCheck_2463_ = !lean_is_exclusive(v_x_2453_);
if (v_isSharedCheck_2463_ == 0)
{
v___x_2457_ = v_x_2453_;
v_isShared_2458_ = v_isSharedCheck_2463_;
goto v_resetjp_2456_;
}
else
{
lean_inc(v_a_2455_);
lean_dec(v_x_2453_);
v___x_2457_ = lean_box(0);
v_isShared_2458_ = v_isSharedCheck_2463_;
goto v_resetjp_2456_;
}
v_resetjp_2456_:
{
lean_object* v___x_2460_; 
if (v_isShared_2458_ == 0)
{
v___x_2460_ = v___x_2457_;
goto v_reusejp_2459_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v_a_2455_);
v___x_2460_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2459_;
}
v_reusejp_2459_:
{
lean_object* v___x_2461_; 
v___x_2461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2461_, 0, v___x_2460_);
return v___x_2461_;
}
}
}
else
{
lean_object* v_a_2464_; lean_object* v___f_2465_; lean_object* v___x_2466_; uint8_t v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; 
v_a_2464_ = lean_ctor_get(v_x_2453_, 0);
lean_inc(v_a_2464_);
lean_dec_ref_known(v_x_2453_, 1);
lean_inc(v___x_2450_);
v___f_2465_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2465_, 0, v_a_2464_);
lean_closure_set(v___f_2465_, 1, v___x_2450_);
v___x_2466_ = lean_unsigned_to_nat(0u);
v___x_2467_ = 0;
v___x_2468_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_eList_2451_, v___x_2450_);
v___x_2469_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2466_, v___x_2467_, v___x_2468_, v___f_2452_);
v___x_2470_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2466_, v___x_2467_, v___x_2469_, v___f_2465_);
return v___x_2470_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3___boxed(lean_object* v___x_2471_, lean_object* v_eList_2472_, lean_object* v___f_2473_, lean_object* v_x_2474_, lean_object* v___y_2475_){
_start:
{
lean_object* v_res_2476_; 
v_res_2476_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3(v___x_2471_, v_eList_2472_, v___f_2473_, v_x_2474_);
return v_res_2476_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg(lean_object* v_q_2477_, lean_object* v___y_2478_){
_start:
{
lean_object* v_eList_2480_; lean_object* v_dList_2481_; lean_object* v___f_2482_; lean_object* v___x_2483_; lean_object* v___f_2484_; lean_object* v___x_2485_; uint8_t v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; 
v_eList_2480_ = lean_ctor_get(v_q_2477_, 0);
lean_inc(v_eList_2480_);
v_dList_2481_ = lean_ctor_get(v_q_2477_, 1);
lean_inc(v_dList_2481_);
lean_dec_ref(v_q_2477_);
v___f_2482_ = ((lean_object*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3___redArg___closed__0));
v___x_2483_ = lean_box(0);
v___f_2484_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_2484_, 0, v___x_2483_);
lean_closure_set(v___f_2484_, 1, v_eList_2480_);
lean_closure_set(v___f_2484_, 2, v___f_2482_);
v___x_2485_ = lean_unsigned_to_nat(0u);
v___x_2486_ = 0;
v___x_2487_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_dList_2481_, v___x_2483_);
v___x_2488_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2485_, v___x_2486_, v___x_2487_, v___f_2482_);
v___x_2489_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2485_, v___x_2486_, v___x_2488_, v___f_2484_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg___boxed(lean_object* v_q_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_){
_start:
{
lean_object* v_res_2493_; 
v_res_2493_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg(v_q_2490_, v___y_2491_);
lean_dec(v___y_2491_);
return v_res_2493_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7(lean_object* v___y_2494_, lean_object* v_x_2495_){
_start:
{
if (lean_ptr_tag(v_x_2495_) == 0)
{
lean_object* v_a_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2505_; 
v_a_2497_ = lean_ctor_get(v_x_2495_, 0);
v_isSharedCheck_2505_ = !lean_is_exclusive(v_x_2495_);
if (v_isSharedCheck_2505_ == 0)
{
v___x_2499_ = v_x_2495_;
v_isShared_2500_ = v_isSharedCheck_2505_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_a_2497_);
lean_dec(v_x_2495_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2505_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v___x_2502_; 
if (v_isShared_2500_ == 0)
{
v___x_2502_ = v___x_2499_;
goto v_reusejp_2501_;
}
else
{
lean_object* v_reuseFailAlloc_2504_; 
v_reuseFailAlloc_2504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2504_, 0, v_a_2497_);
v___x_2502_ = v_reuseFailAlloc_2504_;
goto v_reusejp_2501_;
}
v_reusejp_2501_:
{
lean_object* v___x_2503_; 
v___x_2503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2502_);
return v___x_2503_;
}
}
}
else
{
lean_object* v_a_2506_; lean_object* v_producers_2507_; lean_object* v_consumers_2508_; uint8_t v_closed_2509_; lean_object* v___x_2510_; lean_object* v___f_2511_; lean_object* v___x_2512_; uint8_t v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; 
v_a_2506_ = lean_ctor_get(v_x_2495_, 0);
lean_inc(v_a_2506_);
lean_dec_ref_known(v_x_2495_, 1);
v_producers_2507_ = lean_ctor_get(v_a_2506_, 0);
lean_inc_ref(v_producers_2507_);
v_consumers_2508_ = lean_ctor_get(v_a_2506_, 1);
lean_inc_ref(v_consumers_2508_);
v_closed_2509_ = lean_ctor_get_uint8(v_a_2506_, sizeof(void*)*2);
lean_dec(v_a_2506_);
v___x_2510_ = lean_box(v_closed_2509_);
lean_inc(v___y_2494_);
v___f_2511_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__6___boxed), 5, 3);
lean_closure_set(v___f_2511_, 0, v_producers_2507_);
lean_closure_set(v___f_2511_, 1, v___x_2510_);
lean_closure_set(v___f_2511_, 2, v___y_2494_);
v___x_2512_ = lean_unsigned_to_nat(0u);
v___x_2513_ = 0;
v___x_2514_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg(v_consumers_2508_, v___y_2494_);
v___x_2515_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2512_, v___x_2513_, v___x_2514_, v___f_2511_);
return v___x_2515_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7___boxed(lean_object* v___y_2516_, lean_object* v_x_2517_, lean_object* v___y_2518_){
_start:
{
lean_object* v_res_2519_; 
v_res_2519_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7(v___y_2516_, v_x_2517_);
lean_dec(v___y_2516_);
return v_res_2519_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__8(lean_object* v___y_2520_){
_start:
{
lean_object* v___f_2522_; lean_object* v___x_2523_; uint8_t v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; 
lean_inc(v___y_2520_);
v___f_2522_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__7___boxed), 3, 1);
lean_closure_set(v___f_2522_, 0, v___y_2520_);
v___x_2523_ = lean_unsigned_to_nat(0u);
v___x_2524_ = 0;
v___x_2525_ = lean_st_ref_get(v___y_2520_);
v___x_2526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2526_, 0, v___x_2525_);
v___x_2527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2527_, 0, v___x_2526_);
v___x_2528_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_2523_, v___x_2524_, v___x_2527_, v___f_2522_);
return v___x_2528_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__8___boxed(lean_object* v___y_2529_, lean_object* v___y_2530_){
_start:
{
lean_object* v_res_2531_; 
v_res_2531_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__8(v___y_2529_);
lean_dec(v___y_2529_);
return v_res_2531_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg(lean_object* v_ch_2537_){
_start:
{
lean_object* v___f_2538_; lean_object* v___f_2539_; lean_object* v___f_2540_; lean_object* v___f_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___f_2538_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__0));
lean_inc_ref_n(v_ch_2537_, 2);
v___f_2539_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_2539_, 0, v___f_2538_);
lean_closure_set(v___f_2539_, 1, v_ch_2537_);
v___f_2540_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__1));
v___f_2541_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg___closed__2));
v___x_2542_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_2542_, 0, lean_box(0));
lean_closure_set(v___x_2542_, 1, lean_box(0));
lean_closure_set(v___x_2542_, 2, v_ch_2537_);
lean_closure_set(v___x_2542_, 3, v___f_2540_);
v___x_2543_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_2543_, 0, lean_box(0));
lean_closure_set(v___x_2543_, 1, lean_box(0));
lean_closure_set(v___x_2543_, 2, v_ch_2537_);
lean_closure_set(v___x_2543_, 3, v___f_2541_);
v___x_2544_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2544_, 0, v___x_2542_);
lean_ctor_set(v___x_2544_, 1, v___f_2539_);
lean_ctor_set(v___x_2544_, 2, v___x_2543_);
return v___x_2544_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector(lean_object* v_00_u03b1_2545_, lean_object* v_ch_2546_){
_start:
{
lean_object* v___x_2547_; 
v___x_2547_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg(v_ch_2546_);
return v___x_2547_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2(lean_object* v_00_u03b1_2548_, lean_object* v_q_2549_, lean_object* v___y_2550_){
_start:
{
lean_object* v___x_2552_; 
v___x_2552_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___redArg(v_q_2549_, v___y_2550_);
return v___x_2552_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2___boxed(lean_object* v_00_u03b1_2553_, lean_object* v_q_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_){
_start:
{
lean_object* v_res_2557_; 
v_res_2557_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2(v_00_u03b1_2553_, v_q_2554_, v___y_2555_);
lean_dec(v___y_2555_);
return v_res_2557_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2(lean_object* v_00_u03b1_2558_, lean_object* v_x_2559_, lean_object* v_x_2560_, lean_object* v___y_2561_){
_start:
{
lean_object* v___x_2563_; 
v___x_2563_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___redArg(v_x_2559_, v_x_2560_);
return v___x_2563_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2___boxed(lean_object* v_00_u03b1_2564_, lean_object* v_x_2565_, lean_object* v_x_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_){
_start:
{
lean_object* v_res_2569_; 
v_res_2569_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector_spec__2_spec__2(v_00_u03b1_2564_, v_x_2565_, v_x_2566_, v___y_2567_);
lean_dec(v___y_2567_);
return v_res_2569_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(lean_object* v_c_2570_, uint8_t v_b_2571_){
_start:
{
lean_object* v_promise_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; 
v_promise_2573_ = lean_ctor_get(v_c_2570_, 0);
v___x_2574_ = lean_box(v_b_2571_);
v___x_2575_ = lean_io_promise_resolve(v___x_2574_, v_promise_2573_);
return v___x_2575_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg___boxed(lean_object* v_c_2576_, lean_object* v_b_2577_, lean_object* v_a_2578_){
_start:
{
uint8_t v_b_boxed_2579_; lean_object* v_res_2580_; 
v_b_boxed_2579_ = lean_unbox(v_b_2577_);
v_res_2580_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_c_2576_, v_b_boxed_2579_);
lean_dec_ref(v_c_2576_);
return v_res_2580_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve(lean_object* v_00_u03b1_2581_, lean_object* v_c_2582_, uint8_t v_b_2583_){
_start:
{
lean_object* v___x_2585_; 
v___x_2585_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_c_2582_, v_b_2583_);
return v___x_2585_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___boxed(lean_object* v_00_u03b1_2586_, lean_object* v_c_2587_, lean_object* v_b_2588_, lean_object* v_a_2589_){
_start:
{
uint8_t v_b_boxed_2590_; lean_object* v_res_2591_; 
v_b_boxed_2590_ = lean_unbox(v_b_2588_);
v_res_2591_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve(v_00_u03b1_2586_, v_c_2587_, v_b_boxed_2590_);
lean_dec_ref(v_c_2587_);
return v_res_2591_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___lam__0(lean_object* v_x_2592_){
_start:
{
lean_object* v___x_2594_; lean_object* v___x_2595_; 
v___x_2594_ = lean_box(0);
v___x_2595_ = lean_st_mk_ref(v___x_2594_);
return v___x_2595_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___lam__0___boxed(lean_object* v_x_2596_, lean_object* v___y_2597_){
_start:
{
lean_object* v_res_2598_; 
v_res_2598_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___lam__0(v_x_2596_);
lean_dec(v_x_2596_);
return v_res_2598_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg(lean_object* v_n_2599_, lean_object* v_f_2600_, lean_object* v_xs_2601_, lean_object* v_k_2602_, lean_object* v_acc_2603_){
_start:
{
uint8_t v___x_2605_; 
v___x_2605_ = lean_nat_dec_lt(v_k_2602_, v_n_2599_);
if (v___x_2605_ == 0)
{
lean_dec(v_k_2602_);
lean_dec_ref(v_f_2600_);
return v_acc_2603_;
}
else
{
lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; 
v___x_2606_ = lean_array_fget_borrowed(v_xs_2601_, v_k_2602_);
lean_inc_ref(v_f_2600_);
lean_inc(v___x_2606_);
v___x_2607_ = lean_apply_2(v_f_2600_, v___x_2606_, lean_box(0));
v___x_2608_ = lean_unsigned_to_nat(1u);
v___x_2609_ = lean_nat_add(v_k_2602_, v___x_2608_);
lean_dec(v_k_2602_);
v___x_2610_ = lean_array_push(v_acc_2603_, v___x_2607_);
v_k_2602_ = v___x_2609_;
v_acc_2603_ = v___x_2610_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg___boxed(lean_object* v_n_2612_, lean_object* v_f_2613_, lean_object* v_xs_2614_, lean_object* v_k_2615_, lean_object* v_acc_2616_, lean_object* v___y_2617_){
_start:
{
lean_object* v_res_2618_; 
v_res_2618_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg(v_n_2612_, v_f_2613_, v_xs_2614_, v_k_2615_, v_acc_2616_);
lean_dec_ref(v_xs_2614_);
lean_dec(v_n_2612_);
return v_res_2618_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg(lean_object* v_capacity_2622_){
_start:
{
lean_object* v___f_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; uint8_t v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___f_2624_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__0));
lean_inc(v_capacity_2622_);
v___x_2625_ = l_Array_range(v_capacity_2622_);
v___x_2626_ = lean_unsigned_to_nat(0u);
v___x_2627_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___closed__1));
v___x_2628_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg(v_capacity_2622_, v___f_2624_, v___x_2625_, v___x_2626_, v___x_2627_);
lean_dec_ref(v___x_2625_);
v___x_2629_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_2630_ = 0;
v___x_2631_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_2631_, 0, v___x_2629_);
lean_ctor_set(v___x_2631_, 1, v___x_2629_);
lean_ctor_set(v___x_2631_, 2, v_capacity_2622_);
lean_ctor_set(v___x_2631_, 3, v___x_2628_);
lean_ctor_set(v___x_2631_, 4, v___x_2626_);
lean_ctor_set(v___x_2631_, 5, v___x_2626_);
lean_ctor_set(v___x_2631_, 6, v___x_2626_);
lean_ctor_set_uint8(v___x_2631_, sizeof(void*)*7, v___x_2630_);
v___x_2632_ = l_Std_Mutex_new___redArg(v___x_2631_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg___boxed(lean_object* v_capacity_2633_, lean_object* v_a_2634_){
_start:
{
lean_object* v_res_2635_; 
v_res_2635_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg(v_capacity_2633_);
return v_res_2635_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new(lean_object* v_00_u03b1_2636_, lean_object* v_capacity_2637_, lean_object* v_hcap_2638_){
_start:
{
lean_object* v___x_2640_; 
v___x_2640_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg(v_capacity_2637_);
return v___x_2640_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___boxed(lean_object* v_00_u03b1_2641_, lean_object* v_capacity_2642_, lean_object* v_hcap_2643_, lean_object* v_a_2644_){
_start:
{
lean_object* v_res_2645_; 
v_res_2645_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new(v_00_u03b1_2641_, v_capacity_2642_, v_hcap_2643_);
return v_res_2645_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0(lean_object* v_00_u03b1_2646_, lean_object* v_00_u03b2_2647_, lean_object* v_n_2648_, lean_object* v_f_2649_, lean_object* v_xs_2650_, lean_object* v_k_2651_, lean_object* v_h_2652_, lean_object* v_acc_2653_){
_start:
{
lean_object* v___x_2655_; 
v___x_2655_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___redArg(v_n_2648_, v_f_2649_, v_xs_2650_, v_k_2651_, v_acc_2653_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0___boxed(lean_object* v_00_u03b1_2656_, lean_object* v_00_u03b2_2657_, lean_object* v_n_2658_, lean_object* v_f_2659_, lean_object* v_xs_2660_, lean_object* v_k_2661_, lean_object* v_h_2662_, lean_object* v_acc_2663_, lean_object* v___y_2664_){
_start:
{
lean_object* v_res_2665_; 
v_res_2665_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new_spec__0(v_00_u03b1_2656_, v_00_u03b2_2657_, v_n_2658_, v_f_2659_, v_xs_2660_, v_k_2661_, v_h_2662_, v_acc_2663_);
lean_dec_ref(v_xs_2660_);
lean_dec(v_n_2658_);
return v_res_2665_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_incMod(lean_object* v_idx_2666_, lean_object* v_cap_2667_){
_start:
{
lean_object* v___x_2668_; lean_object* v___x_2669_; uint8_t v___x_2670_; 
v___x_2668_ = lean_unsigned_to_nat(1u);
v___x_2669_ = lean_nat_add(v_idx_2666_, v___x_2668_);
v___x_2670_ = lean_nat_dec_eq(v___x_2669_, v_cap_2667_);
if (v___x_2670_ == 0)
{
return v___x_2669_;
}
else
{
lean_object* v___x_2671_; 
lean_dec(v___x_2669_);
v___x_2671_ = lean_unsigned_to_nat(0u);
return v___x_2671_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_incMod___boxed(lean_object* v_idx_2672_, lean_object* v_cap_2673_){
_start:
{
lean_object* v_res_2674_; 
v_res_2674_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_incMod(v_idx_2672_, v_cap_2673_);
lean_dec(v_cap_2673_);
lean_dec(v_idx_2672_);
return v_res_2674_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(lean_object* v_v_2675_, lean_object* v_a_2676_){
_start:
{
lean_object* v_st_2679_; lean_object* v___y_2680_; lean_object* v___x_2683_; lean_object* v_producers_2684_; lean_object* v_consumers_2685_; lean_object* v_capacity_2686_; lean_object* v_buf_2687_; lean_object* v_bufCount_2688_; lean_object* v_sendIdx_2689_; lean_object* v_recvIdx_2690_; uint8_t v_closed_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2717_; 
v___x_2683_ = lean_st_ref_get(v_a_2676_);
v_producers_2684_ = lean_ctor_get(v___x_2683_, 0);
v_consumers_2685_ = lean_ctor_get(v___x_2683_, 1);
v_capacity_2686_ = lean_ctor_get(v___x_2683_, 2);
v_buf_2687_ = lean_ctor_get(v___x_2683_, 3);
v_bufCount_2688_ = lean_ctor_get(v___x_2683_, 4);
v_sendIdx_2689_ = lean_ctor_get(v___x_2683_, 5);
v_recvIdx_2690_ = lean_ctor_get(v___x_2683_, 6);
v_closed_2691_ = lean_ctor_get_uint8(v___x_2683_, sizeof(void*)*7);
v_isSharedCheck_2717_ = !lean_is_exclusive(v___x_2683_);
if (v_isSharedCheck_2717_ == 0)
{
v___x_2693_ = v___x_2683_;
v_isShared_2694_ = v_isSharedCheck_2717_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_recvIdx_2690_);
lean_inc(v_sendIdx_2689_);
lean_inc(v_bufCount_2688_);
lean_inc(v_buf_2687_);
lean_inc(v_capacity_2686_);
lean_inc(v_consumers_2685_);
lean_inc(v_producers_2684_);
lean_dec(v___x_2683_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2717_;
goto v_resetjp_2692_;
}
v___jp_2678_:
{
lean_object* v___x_2681_; uint8_t v___x_2682_; 
v___x_2681_ = lean_st_ref_swap(v___y_2680_, v_st_2679_);
lean_dec(v___x_2681_);
v___x_2682_ = 1;
return v___x_2682_;
}
v_resetjp_2692_:
{
uint8_t v___x_2695_; 
v___x_2695_ = lean_nat_dec_eq(v_bufCount_2688_, v_capacity_2686_);
if (v___x_2695_ == 0)
{
lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___y_2702_; lean_object* v___x_2713_; uint8_t v___x_2714_; 
v___x_2696_ = lean_array_fget_borrowed(v_buf_2687_, v_sendIdx_2689_);
v___x_2697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2697_, 0, v_v_2675_);
v___x_2698_ = lean_st_ref_swap(v___x_2696_, v___x_2697_);
lean_dec(v___x_2698_);
v___x_2699_ = lean_unsigned_to_nat(1u);
v___x_2700_ = lean_nat_add(v_bufCount_2688_, v___x_2699_);
lean_dec(v_bufCount_2688_);
v___x_2713_ = lean_nat_add(v_sendIdx_2689_, v___x_2699_);
lean_dec(v_sendIdx_2689_);
v___x_2714_ = lean_nat_dec_eq(v___x_2713_, v_capacity_2686_);
if (v___x_2714_ == 0)
{
v___y_2702_ = v___x_2713_;
goto v___jp_2701_;
}
else
{
lean_object* v___x_2715_; 
lean_dec(v___x_2713_);
v___x_2715_ = lean_unsigned_to_nat(0u);
v___y_2702_ = v___x_2715_;
goto v___jp_2701_;
}
v___jp_2701_:
{
lean_object* v___x_2704_; 
lean_inc(v_recvIdx_2690_);
lean_inc(v___y_2702_);
lean_inc(v___x_2700_);
lean_inc_ref(v_buf_2687_);
lean_inc(v_capacity_2686_);
lean_inc_ref(v_consumers_2685_);
lean_inc_ref(v_producers_2684_);
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 5, v___y_2702_);
lean_ctor_set(v___x_2693_, 4, v___x_2700_);
v___x_2704_ = v___x_2693_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v_producers_2684_);
lean_ctor_set(v_reuseFailAlloc_2712_, 1, v_consumers_2685_);
lean_ctor_set(v_reuseFailAlloc_2712_, 2, v_capacity_2686_);
lean_ctor_set(v_reuseFailAlloc_2712_, 3, v_buf_2687_);
lean_ctor_set(v_reuseFailAlloc_2712_, 4, v___x_2700_);
lean_ctor_set(v_reuseFailAlloc_2712_, 5, v___y_2702_);
lean_ctor_set(v_reuseFailAlloc_2712_, 6, v_recvIdx_2690_);
lean_ctor_set_uint8(v_reuseFailAlloc_2712_, sizeof(void*)*7, v_closed_2691_);
v___x_2704_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
lean_object* v___x_2705_; 
v___x_2705_ = l_Std_Queue_dequeue_x3f___redArg(v_consumers_2685_);
if (!lean_is_scalar(v___x_2705_))
{
lean_object* v_val_2706_; lean_object* v_fst_2707_; lean_object* v_snd_2708_; uint8_t v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; 
lean_dec_ref(v___x_2704_);
v_val_2706_ = lean_ctor_get(v___x_2705_, 0);
lean_inc(v_val_2706_);
lean_dec_ref_known(v___x_2705_, 1);
v_fst_2707_ = lean_ctor_get(v_val_2706_, 0);
lean_inc(v_fst_2707_);
v_snd_2708_ = lean_ctor_get(v_val_2706_, 1);
lean_inc(v_snd_2708_);
lean_dec(v_val_2706_);
v___x_2709_ = 1;
v___x_2710_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_fst_2707_, v___x_2709_);
lean_dec(v_fst_2707_);
v___x_2711_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_2711_, 0, v_producers_2684_);
lean_ctor_set(v___x_2711_, 1, v_snd_2708_);
lean_ctor_set(v___x_2711_, 2, v_capacity_2686_);
lean_ctor_set(v___x_2711_, 3, v_buf_2687_);
lean_ctor_set(v___x_2711_, 4, v___x_2700_);
lean_ctor_set(v___x_2711_, 5, v___y_2702_);
lean_ctor_set(v___x_2711_, 6, v_recvIdx_2690_);
lean_ctor_set_uint8(v___x_2711_, sizeof(void*)*7, v_closed_2691_);
v_st_2679_ = v___x_2711_;
v___y_2680_ = v_a_2676_;
goto v___jp_2678_;
}
else
{
lean_dec(v___y_2702_);
lean_dec(v___x_2700_);
lean_dec(v_recvIdx_2690_);
lean_dec_ref(v_buf_2687_);
lean_dec(v_capacity_2686_);
lean_dec_ref(v_producers_2684_);
v_st_2679_ = v___x_2704_;
v___y_2680_ = v_a_2676_;
goto v___jp_2678_;
}
}
}
}
else
{
uint8_t v___x_2716_; 
lean_del_object(v___x_2693_);
lean_dec(v_recvIdx_2690_);
lean_dec(v_sendIdx_2689_);
lean_dec(v_bufCount_2688_);
lean_dec_ref(v_buf_2687_);
lean_dec(v_capacity_2686_);
lean_dec_ref(v_consumers_2685_);
lean_dec_ref(v_producers_2684_);
lean_dec(v_v_2675_);
v___x_2716_ = 0;
return v___x_2716_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg___boxed(lean_object* v_v_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_){
_start:
{
uint8_t v_res_2721_; lean_object* v_r_2722_; 
v_res_2721_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(v_v_2718_, v_a_2719_);
lean_dec(v_a_2719_);
v_r_2722_ = lean_box(v_res_2721_);
return v_r_2722_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27(lean_object* v_00_u03b1_2723_, lean_object* v_v_2724_, lean_object* v_a_2725_){
_start:
{
uint8_t v___x_2727_; 
v___x_2727_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(v_v_2724_, v_a_2725_);
return v___x_2727_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___boxed(lean_object* v_00_u03b1_2728_, lean_object* v_v_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_){
_start:
{
uint8_t v_res_2732_; lean_object* v_r_2733_; 
v_res_2732_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27(v_00_u03b1_2728_, v_v_2729_, v_a_2730_);
lean_dec(v_a_2730_);
v_r_2733_ = lean_box(v_res_2732_);
return v_r_2733_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0(lean_object* v_v_2734_, lean_object* v___y_2735_){
_start:
{
lean_object* v___x_2737_; uint8_t v_closed_2738_; 
v___x_2737_ = lean_st_ref_get(v___y_2735_);
v_closed_2738_ = lean_ctor_get_uint8(v___x_2737_, sizeof(void*)*7);
lean_dec(v___x_2737_);
if (v_closed_2738_ == 0)
{
uint8_t v___x_2739_; 
v___x_2739_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(v_v_2734_, v___y_2735_);
return v___x_2739_;
}
else
{
uint8_t v___x_2740_; 
lean_dec(v_v_2734_);
v___x_2740_ = 0;
return v___x_2740_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0___boxed(lean_object* v_v_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_){
_start:
{
uint8_t v_res_2744_; lean_object* v_r_2745_; 
v_res_2744_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0(v_v_2741_, v___y_2742_);
lean_dec(v___y_2742_);
v_r_2745_ = lean_box(v_res_2744_);
return v_r_2745_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg(lean_object* v_ch_2746_, lean_object* v_v_2747_){
_start:
{
lean_object* v___f_2749_; lean_object* v___x_2750_; 
v___f_2749_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2749_, 0, v_v_2747_);
v___x_2750_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_2746_, v___f_2749_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg___boxed(lean_object* v_ch_2751_, lean_object* v_v_2752_, lean_object* v_a_2753_){
_start:
{
lean_object* v_res_2754_; 
v_res_2754_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg(v_ch_2751_, v_v_2752_);
return v_res_2754_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend(lean_object* v_00_u03b1_2755_, lean_object* v_ch_2756_, lean_object* v_v_2757_){
_start:
{
lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2759_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg(v_ch_2756_, v_v_2757_);
v___x_2760_ = lean_unbox(v___x_2759_);
lean_dec(v___x_2759_);
return v___x_2760_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___boxed(lean_object* v_00_u03b1_2761_, lean_object* v_ch_2762_, lean_object* v_v_2763_, lean_object* v_a_2764_){
_start:
{
uint8_t v_res_2765_; lean_object* v_r_2766_; 
v_res_2765_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend(v_00_u03b1_2761_, v_ch_2762_, v_v_2763_);
v_r_2766_ = lean_box(v_res_2765_);
return v_r_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1(lean_object* v_v_2767_, lean_object* v___f_2768_, lean_object* v___y_2769_){
_start:
{
lean_object* v___x_2771_; uint8_t v_closed_2772_; 
v___x_2771_ = lean_st_ref_get(v___y_2769_);
v_closed_2772_ = lean_ctor_get_uint8(v___x_2771_, sizeof(void*)*7);
lean_dec(v___x_2771_);
if (v_closed_2772_ == 0)
{
uint8_t v___x_2773_; 
v___x_2773_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend_x27___redArg(v_v_2767_, v___y_2769_);
if (v___x_2773_ == 0)
{
lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v_producers_2776_; lean_object* v_consumers_2777_; lean_object* v_capacity_2778_; lean_object* v_buf_2779_; lean_object* v_bufCount_2780_; lean_object* v_sendIdx_2781_; lean_object* v_recvIdx_2782_; uint8_t v_closed_2783_; lean_object* v___x_2785_; uint8_t v_isShared_2786_; uint8_t v_isSharedCheck_2795_; 
v___x_2774_ = lean_io_promise_new();
v___x_2775_ = lean_st_ref_take(v___y_2769_);
v_producers_2776_ = lean_ctor_get(v___x_2775_, 0);
v_consumers_2777_ = lean_ctor_get(v___x_2775_, 1);
v_capacity_2778_ = lean_ctor_get(v___x_2775_, 2);
v_buf_2779_ = lean_ctor_get(v___x_2775_, 3);
v_bufCount_2780_ = lean_ctor_get(v___x_2775_, 4);
v_sendIdx_2781_ = lean_ctor_get(v___x_2775_, 5);
v_recvIdx_2782_ = lean_ctor_get(v___x_2775_, 6);
v_closed_2783_ = lean_ctor_get_uint8(v___x_2775_, sizeof(void*)*7);
v_isSharedCheck_2795_ = !lean_is_exclusive(v___x_2775_);
if (v_isSharedCheck_2795_ == 0)
{
v___x_2785_ = v___x_2775_;
v_isShared_2786_ = v_isSharedCheck_2795_;
goto v_resetjp_2784_;
}
else
{
lean_inc(v_recvIdx_2782_);
lean_inc(v_sendIdx_2781_);
lean_inc(v_bufCount_2780_);
lean_inc(v_buf_2779_);
lean_inc(v_capacity_2778_);
lean_inc(v_consumers_2777_);
lean_inc(v_producers_2776_);
lean_dec(v___x_2775_);
v___x_2785_ = lean_box(0);
v_isShared_2786_ = v_isSharedCheck_2795_;
goto v_resetjp_2784_;
}
v_resetjp_2784_:
{
lean_object* v___x_2787_; lean_object* v___x_2789_; 
lean_inc(v___x_2774_);
v___x_2787_ = l_Std_Queue_enqueue___redArg(v___x_2774_, v_producers_2776_);
if (v_isShared_2786_ == 0)
{
lean_ctor_set(v___x_2785_, 0, v___x_2787_);
v___x_2789_ = v___x_2785_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2794_; 
v_reuseFailAlloc_2794_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2794_, 0, v___x_2787_);
lean_ctor_set(v_reuseFailAlloc_2794_, 1, v_consumers_2777_);
lean_ctor_set(v_reuseFailAlloc_2794_, 2, v_capacity_2778_);
lean_ctor_set(v_reuseFailAlloc_2794_, 3, v_buf_2779_);
lean_ctor_set(v_reuseFailAlloc_2794_, 4, v_bufCount_2780_);
lean_ctor_set(v_reuseFailAlloc_2794_, 5, v_sendIdx_2781_);
lean_ctor_set(v_reuseFailAlloc_2794_, 6, v_recvIdx_2782_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, sizeof(void*)*7, v_closed_2783_);
v___x_2789_ = v_reuseFailAlloc_2794_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; 
v___x_2790_ = lean_st_ref_put(v___y_2769_, v___x_2789_);
v___x_2791_ = lean_io_promise_result_opt(v___x_2774_);
lean_dec(v___x_2774_);
v___x_2792_ = lean_unsigned_to_nat(0u);
v___x_2793_ = lean_io_bind_task(v___x_2791_, v___f_2768_, v___x_2792_, v___x_2773_);
return v___x_2793_;
}
}
}
else
{
lean_object* v___x_2796_; 
lean_dec_ref(v___f_2768_);
v___x_2796_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__3);
return v___x_2796_;
}
}
else
{
lean_object* v___x_2797_; 
lean_dec_ref(v___f_2768_);
lean_dec(v_v_2767_);
v___x_2797_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1);
return v___x_2797_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1___boxed(lean_object* v_v_2798_, lean_object* v___f_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_){
_start:
{
lean_object* v_res_2802_; 
v_res_2802_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1(v_v_2798_, v___f_2799_, v___y_2800_);
lean_dec(v___y_2800_);
return v_res_2802_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0(lean_object* v_ch_2803_, lean_object* v_v_2804_, lean_object* v_res_2805_){
_start:
{
if (!lean_is_scalar(v_res_2805_))
{
lean_object* v_val_2809_; uint8_t v___x_2810_; 
v_val_2809_ = lean_ctor_get(v_res_2805_, 0);
v___x_2810_ = lean_unbox(v_val_2809_);
if (v___x_2810_ == 0)
{
lean_dec(v_v_2804_);
lean_dec_ref(v_ch_2803_);
goto v___jp_2807_;
}
else
{
lean_object* v___x_2811_; 
v___x_2811_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(v_ch_2803_, v_v_2804_);
return v___x_2811_;
}
}
else
{
lean_dec(v_v_2804_);
lean_dec_ref(v_ch_2803_);
goto v___jp_2807_;
}
v___jp_2807_:
{
lean_object* v___x_2808_; 
v___x_2808_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg___closed__1);
return v___x_2808_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0___boxed(lean_object* v_ch_2812_, lean_object* v_v_2813_, lean_object* v_res_2814_, lean_object* v___y_2815_){
_start:
{
lean_object* v_res_2816_; 
v_res_2816_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0(v_ch_2812_, v_v_2813_, v_res_2814_);
lean_dec(v_res_2814_);
return v_res_2816_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(lean_object* v_ch_2817_, lean_object* v_v_2818_){
_start:
{
lean_object* v___f_2820_; lean_object* v___f_2821_; lean_object* v___x_2822_; 
lean_inc(v_v_2818_);
lean_inc_ref(v_ch_2817_);
v___f_2820_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_2820_, 0, v_ch_2817_);
lean_closure_set(v___f_2820_, 1, v_v_2818_);
v___f_2821_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2821_, 0, v_v_2818_);
lean_closure_set(v___f_2821_, 1, v___f_2820_);
v___x_2822_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_2817_, v___f_2821_);
return v___x_2822_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg___boxed(lean_object* v_ch_2823_, lean_object* v_v_2824_, lean_object* v_a_2825_){
_start:
{
lean_object* v_res_2826_; 
v_res_2826_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(v_ch_2823_, v_v_2824_);
return v_res_2826_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send(lean_object* v_00_u03b1_2827_, lean_object* v_ch_2828_, lean_object* v_v_2829_){
_start:
{
lean_object* v___x_2831_; 
v___x_2831_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(v_ch_2828_, v_v_2829_);
return v___x_2831_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___boxed(lean_object* v_00_u03b1_2832_, lean_object* v_ch_2833_, lean_object* v_v_2834_, lean_object* v_a_2835_){
_start:
{
lean_object* v_res_2836_; 
v_res_2836_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send(v_00_u03b1_2832_, v_ch_2833_, v_v_2834_);
return v_res_2836_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(uint8_t v___x_2837_, lean_object* v_as_2838_, size_t v_sz_2839_, size_t v_i_2840_, lean_object* v_b_2841_){
_start:
{
uint8_t v___x_2843_; 
v___x_2843_ = lean_usize_dec_lt(v_i_2840_, v_sz_2839_);
if (v___x_2843_ == 0)
{
lean_object* v___x_2844_; 
v___x_2844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2844_, 0, v_b_2841_);
return v___x_2844_;
}
else
{
lean_object* v___x_2845_; lean_object* v_a_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; size_t v___x_2849_; size_t v___x_2850_; 
v___x_2845_ = lean_box(0);
v_a_2846_ = lean_array_uget_borrowed(v_as_2838_, v_i_2840_);
v___x_2847_ = lean_box(v___x_2837_);
v___x_2848_ = lean_io_promise_resolve(v___x_2847_, v_a_2846_);
v___x_2849_ = ((size_t)1ULL);
v___x_2850_ = lean_usize_add(v_i_2840_, v___x_2849_);
v_i_2840_ = v___x_2850_;
v_b_2841_ = v___x_2845_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg___boxed(lean_object* v___x_2852_, lean_object* v_as_2853_, lean_object* v_sz_2854_, lean_object* v_i_2855_, lean_object* v_b_2856_, lean_object* v___y_2857_){
_start:
{
uint8_t v___x_1488__boxed_2858_; size_t v_sz_boxed_2859_; size_t v_i_boxed_2860_; lean_object* v_res_2861_; 
v___x_1488__boxed_2858_ = lean_unbox(v___x_2852_);
v_sz_boxed_2859_ = lean_unbox_usize(v_sz_2854_);
lean_dec(v_sz_2854_);
v_i_boxed_2860_ = lean_unbox_usize(v_i_2855_);
lean_dec(v_i_2855_);
v_res_2861_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(v___x_1488__boxed_2858_, v_as_2853_, v_sz_boxed_2859_, v_i_boxed_2860_, v_b_2856_);
lean_dec_ref(v_as_2853_);
return v_res_2861_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(uint8_t v___x_2862_, lean_object* v_as_2863_, size_t v_sz_2864_, size_t v_i_2865_, lean_object* v_b_2866_){
_start:
{
uint8_t v___x_2868_; 
v___x_2868_ = lean_usize_dec_lt(v_i_2865_, v_sz_2864_);
if (v___x_2868_ == 0)
{
lean_object* v___x_2869_; 
v___x_2869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2869_, 0, v_b_2866_);
return v___x_2869_;
}
else
{
lean_object* v___x_2870_; lean_object* v_a_2871_; lean_object* v___x_2872_; size_t v___x_2873_; size_t v___x_2874_; 
v___x_2870_ = lean_box(0);
v_a_2871_ = lean_array_uget_borrowed(v_as_2863_, v_i_2865_);
v___x_2872_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_a_2871_, v___x_2862_);
v___x_2873_ = ((size_t)1ULL);
v___x_2874_ = lean_usize_add(v_i_2865_, v___x_2873_);
v_i_2865_ = v___x_2874_;
v_b_2866_ = v___x_2870_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg___boxed(lean_object* v___x_2876_, lean_object* v_as_2877_, lean_object* v_sz_2878_, lean_object* v_i_2879_, lean_object* v_b_2880_, lean_object* v___y_2881_){
_start:
{
uint8_t v___x_1510__boxed_2882_; size_t v_sz_boxed_2883_; size_t v_i_boxed_2884_; lean_object* v_res_2885_; 
v___x_1510__boxed_2882_ = lean_unbox(v___x_2876_);
v_sz_boxed_2883_ = lean_unbox_usize(v_sz_2878_);
lean_dec(v_sz_2878_);
v_i_boxed_2884_ = lean_unbox_usize(v_i_2879_);
lean_dec(v_i_2879_);
v_res_2885_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(v___x_1510__boxed_2882_, v_as_2877_, v_sz_boxed_2883_, v_i_boxed_2884_, v_b_2880_);
lean_dec_ref(v_as_2877_);
return v_res_2885_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0(lean_object* v___y_2886_){
_start:
{
lean_object* v___x_2888_; uint8_t v_closed_2889_; 
v___x_2888_ = lean_st_ref_get(v___y_2886_);
v_closed_2889_ = lean_ctor_get_uint8(v___x_2888_, sizeof(void*)*7);
if (v_closed_2889_ == 0)
{
lean_object* v_producers_2890_; lean_object* v_consumers_2891_; lean_object* v_capacity_2892_; lean_object* v_buf_2893_; lean_object* v_bufCount_2894_; lean_object* v_sendIdx_2895_; lean_object* v_recvIdx_2896_; lean_object* v___x_2898_; uint8_t v_isShared_2899_; uint8_t v_isSharedCheck_2922_; 
v_producers_2890_ = lean_ctor_get(v___x_2888_, 0);
v_consumers_2891_ = lean_ctor_get(v___x_2888_, 1);
v_capacity_2892_ = lean_ctor_get(v___x_2888_, 2);
v_buf_2893_ = lean_ctor_get(v___x_2888_, 3);
v_bufCount_2894_ = lean_ctor_get(v___x_2888_, 4);
v_sendIdx_2895_ = lean_ctor_get(v___x_2888_, 5);
v_recvIdx_2896_ = lean_ctor_get(v___x_2888_, 6);
v_isSharedCheck_2922_ = !lean_is_exclusive(v___x_2888_);
if (v_isSharedCheck_2922_ == 0)
{
v___x_2898_ = v___x_2888_;
v_isShared_2899_ = v_isSharedCheck_2922_;
goto v_resetjp_2897_;
}
else
{
lean_inc(v_recvIdx_2896_);
lean_inc(v_sendIdx_2895_);
lean_inc(v_bufCount_2894_);
lean_inc(v_buf_2893_);
lean_inc(v_capacity_2892_);
lean_inc(v_consumers_2891_);
lean_inc(v_producers_2890_);
lean_dec(v___x_2888_);
v___x_2898_ = lean_box(0);
v_isShared_2899_ = v_isSharedCheck_2922_;
goto v_resetjp_2897_;
}
v_resetjp_2897_:
{
lean_object* v___x_2900_; lean_object* v___x_2901_; size_t v_sz_2902_; size_t v___x_2903_; lean_object* v___x_2904_; 
v___x_2900_ = l_Std_Queue_toArray___redArg(v_consumers_2891_);
v___x_2901_ = lean_box(0);
v_sz_2902_ = lean_array_size(v___x_2900_);
v___x_2903_ = ((size_t)0ULL);
v___x_2904_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(v_closed_2889_, v___x_2900_, v_sz_2902_, v___x_2903_, v___x_2901_);
lean_dec_ref(v___x_2900_);
if (lean_ptr_tag(v___x_2904_) == 0)
{
lean_object* v___x_2905_; size_t v_sz_2906_; lean_object* v___x_2907_; 
lean_dec_ref_known(v___x_2904_, 1);
v___x_2905_ = l_Std_Queue_toArray___redArg(v_producers_2890_);
v_sz_2906_ = lean_array_size(v___x_2905_);
v___x_2907_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(v_closed_2889_, v___x_2905_, v_sz_2906_, v___x_2903_, v___x_2901_);
lean_dec_ref(v___x_2905_);
if (lean_ptr_tag(v___x_2907_) == 0)
{
lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2920_; 
v_isSharedCheck_2920_ = !lean_is_exclusive(v___x_2907_);
if (v_isSharedCheck_2920_ == 0)
{
lean_object* v_unused_2921_; 
v_unused_2921_ = lean_ctor_get(v___x_2907_, 0);
lean_dec(v_unused_2921_);
v___x_2909_ = v___x_2907_;
v_isShared_2910_ = v_isSharedCheck_2920_;
goto v_resetjp_2908_;
}
else
{
lean_dec(v___x_2907_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2920_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___x_2911_; uint8_t v___x_2912_; lean_object* v___x_2914_; 
v___x_2911_ = lean_obj_once(&l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0, &l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0_once, _init_l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg___closed__0);
v___x_2912_ = 1;
if (v_isShared_2899_ == 0)
{
lean_ctor_set(v___x_2898_, 1, v___x_2911_);
lean_ctor_set(v___x_2898_, 0, v___x_2911_);
v___x_2914_ = v___x_2898_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v___x_2911_);
lean_ctor_set(v_reuseFailAlloc_2919_, 1, v___x_2911_);
lean_ctor_set(v_reuseFailAlloc_2919_, 2, v_capacity_2892_);
lean_ctor_set(v_reuseFailAlloc_2919_, 3, v_buf_2893_);
lean_ctor_set(v_reuseFailAlloc_2919_, 4, v_bufCount_2894_);
lean_ctor_set(v_reuseFailAlloc_2919_, 5, v_sendIdx_2895_);
lean_ctor_set(v_reuseFailAlloc_2919_, 6, v_recvIdx_2896_);
v___x_2914_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
lean_object* v___x_2915_; lean_object* v___x_2917_; 
lean_ctor_set_uint8(v___x_2914_, sizeof(void*)*7, v___x_2912_);
v___x_2915_ = lean_st_ref_swap(v___y_2886_, v___x_2914_);
lean_dec(v___x_2915_);
if (v_isShared_2910_ == 0)
{
lean_ctor_set(v___x_2909_, 0, v___x_2901_);
v___x_2917_ = v___x_2909_;
goto v_reusejp_2916_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v___x_2901_);
v___x_2917_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2916_;
}
v_reusejp_2916_:
{
return v___x_2917_;
}
}
}
}
else
{
lean_del_object(v___x_2898_);
lean_dec(v_recvIdx_2896_);
lean_dec(v_sendIdx_2895_);
lean_dec(v_bufCount_2894_);
lean_dec_ref(v_buf_2893_);
lean_dec(v_capacity_2892_);
return v___x_2907_;
}
}
else
{
lean_del_object(v___x_2898_);
lean_dec(v_recvIdx_2896_);
lean_dec(v_sendIdx_2895_);
lean_dec(v_bufCount_2894_);
lean_dec_ref(v_buf_2893_);
lean_dec(v_capacity_2892_);
lean_dec_ref(v_producers_2890_);
return v___x_2904_;
}
}
}
else
{
uint8_t v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; 
lean_dec(v___x_2888_);
v___x_2923_ = 1;
v___x_2924_ = lean_box(v___x_2923_);
v___x_2925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2925_, 0, v___x_2924_);
return v___x_2925_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0___boxed(lean_object* v___y_2926_, lean_object* v___y_2927_){
_start:
{
lean_object* v_res_2928_; 
v_res_2928_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___lam__0(v___y_2926_);
lean_dec(v___y_2926_);
return v_res_2928_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(lean_object* v_ch_2930_){
_start:
{
lean_object* v___f_2932_; lean_object* v___x_2933_; 
v___f_2932_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___closed__0));
v___x_2933_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close_spec__1___redArg(v_ch_2930_, v___f_2932_);
return v___x_2933_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg___boxed(lean_object* v_ch_2934_, lean_object* v_a_2935_){
_start:
{
lean_object* v_res_2936_; 
v_res_2936_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(v_ch_2934_);
return v_res_2936_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close(lean_object* v_00_u03b1_2937_, lean_object* v_ch_2938_){
_start:
{
lean_object* v___x_2940_; 
v___x_2940_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(v_ch_2938_);
return v___x_2940_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___boxed(lean_object* v_00_u03b1_2941_, lean_object* v_ch_2942_, lean_object* v_a_2943_){
_start:
{
lean_object* v_res_2944_; 
v_res_2944_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close(v_00_u03b1_2941_, v_ch_2942_);
return v_res_2944_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0(lean_object* v_00_u03b1_2945_, uint8_t v___x_2946_, lean_object* v_as_2947_, size_t v_sz_2948_, size_t v_i_2949_, lean_object* v_b_2950_, lean_object* v___y_2951_){
_start:
{
lean_object* v___x_2953_; 
v___x_2953_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___redArg(v___x_2946_, v_as_2947_, v_sz_2948_, v_i_2949_, v_b_2950_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0___boxed(lean_object* v_00_u03b1_2954_, lean_object* v___x_2955_, lean_object* v_as_2956_, lean_object* v_sz_2957_, lean_object* v_i_2958_, lean_object* v_b_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_){
_start:
{
uint8_t v___x_1612__boxed_2962_; size_t v_sz_boxed_2963_; size_t v_i_boxed_2964_; lean_object* v_res_2965_; 
v___x_1612__boxed_2962_ = lean_unbox(v___x_2955_);
v_sz_boxed_2963_ = lean_unbox_usize(v_sz_2957_);
lean_dec(v_sz_2957_);
v_i_boxed_2964_ = lean_unbox_usize(v_i_2958_);
lean_dec(v_i_2958_);
v_res_2965_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__0(v_00_u03b1_2954_, v___x_1612__boxed_2962_, v_as_2956_, v_sz_boxed_2963_, v_i_boxed_2964_, v_b_2959_, v___y_2960_);
lean_dec(v___y_2960_);
lean_dec_ref(v_as_2956_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1(lean_object* v_00_u03b1_2966_, uint8_t v___x_2967_, lean_object* v_as_2968_, size_t v_sz_2969_, size_t v_i_2970_, lean_object* v_b_2971_, lean_object* v___y_2972_){
_start:
{
lean_object* v___x_2974_; 
v___x_2974_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___redArg(v___x_2967_, v_as_2968_, v_sz_2969_, v_i_2970_, v_b_2971_);
return v___x_2974_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1___boxed(lean_object* v_00_u03b1_2975_, lean_object* v___x_2976_, lean_object* v_as_2977_, lean_object* v_sz_2978_, lean_object* v_i_2979_, lean_object* v_b_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_){
_start:
{
uint8_t v___x_1623__boxed_2983_; size_t v_sz_boxed_2984_; size_t v_i_boxed_2985_; lean_object* v_res_2986_; 
v___x_1623__boxed_2983_ = lean_unbox(v___x_2976_);
v_sz_boxed_2984_ = lean_unbox_usize(v_sz_2978_);
lean_dec(v_sz_2978_);
v_i_boxed_2985_ = lean_unbox_usize(v_i_2979_);
lean_dec(v_i_2979_);
v_res_2986_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close_spec__1(v_00_u03b1_2975_, v___x_1623__boxed_2983_, v_as_2977_, v_sz_boxed_2984_, v_i_boxed_2985_, v_b_2980_, v___y_2981_);
lean_dec(v___y_2981_);
lean_dec_ref(v_as_2977_);
return v_res_2986_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___lam__0(lean_object* v___y_2987_){
_start:
{
lean_object* v___x_2989_; uint8_t v_closed_2990_; 
v___x_2989_ = lean_st_ref_get(v___y_2987_);
v_closed_2990_ = lean_ctor_get_uint8(v___x_2989_, sizeof(void*)*7);
lean_dec(v___x_2989_);
return v_closed_2990_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___lam__0___boxed(lean_object* v___y_2991_, lean_object* v___y_2992_){
_start:
{
uint8_t v_res_2993_; lean_object* v_r_2994_; 
v_res_2993_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___lam__0(v___y_2991_);
lean_dec(v___y_2991_);
v_r_2994_ = lean_box(v_res_2993_);
return v_r_2994_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg(lean_object* v_ch_2996_){
_start:
{
lean_object* v___f_2998_; lean_object* v___x_2999_; 
v___f_2998_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___closed__0));
v___x_2999_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_2996_, v___f_2998_);
return v___x_2999_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg___boxed(lean_object* v_ch_3000_, lean_object* v_a_3001_){
_start:
{
lean_object* v_res_3002_; 
v_res_3002_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg(v_ch_3000_);
return v_res_3002_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed(lean_object* v_00_u03b1_3003_, lean_object* v_ch_3004_){
_start:
{
lean_object* v___x_3006_; uint8_t v___x_3007_; 
v___x_3006_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg(v_ch_3004_);
v___x_3007_ = lean_unbox(v___x_3006_);
lean_dec(v___x_3006_);
return v___x_3007_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___boxed(lean_object* v_00_u03b1_3008_, lean_object* v_ch_3009_, lean_object* v_a_3010_){
_start:
{
uint8_t v_res_3011_; lean_object* v_r_3012_; 
v_res_3011_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed(v_00_u03b1_3008_, v_ch_3009_);
v_r_3012_ = lean_box(v_res_3011_);
return v_r_3012_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__0(lean_object* v_toApplicative_3013_, lean_object* v_a_3014_, lean_object* v_a_3015_){
_start:
{
lean_object* v_toPure_3016_; lean_object* v___x_3017_; 
v_toPure_3016_ = lean_ctor_get(v_toApplicative_3013_, 1);
lean_inc(v_toPure_3016_);
lean_dec_ref(v_toApplicative_3013_);
v___x_3017_ = lean_apply_2(v_toPure_3016_, lean_box(0), v_a_3014_);
return v___x_3017_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1(lean_object* v_inst_3018_, lean_object* v_toBind_3019_, lean_object* v___f_3020_, lean_object* v_____r_3021_, lean_object* v_st_3022_, lean_object* v___y_3023_){
_start:
{
lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; 
lean_inc(v___y_3023_);
v___x_3024_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_3024_, 0, lean_box(0));
lean_closure_set(v___x_3024_, 1, lean_box(0));
lean_closure_set(v___x_3024_, 2, v___y_3023_);
lean_closure_set(v___x_3024_, 3, v_st_3022_);
v___x_3025_ = lean_apply_2(v_inst_3018_, lean_box(0), v___x_3024_);
v___x_3026_ = lean_apply_4(v_toBind_3019_, lean_box(0), lean_box(0), v___x_3025_, v___f_3020_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1___boxed(lean_object* v_inst_3027_, lean_object* v_toBind_3028_, lean_object* v___f_3029_, lean_object* v_____r_3030_, lean_object* v_st_3031_, lean_object* v___y_3032_){
_start:
{
lean_object* v_res_3033_; 
v_res_3033_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1(v_inst_3027_, v_toBind_3028_, v___f_3029_, v_____r_3030_, v_st_3031_, v___y_3032_);
lean_dec(v___y_3032_);
return v_res_3033_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2(lean_object* v_snd_3034_, lean_object* v_consumers_3035_, lean_object* v_capacity_3036_, lean_object* v_buf_3037_, lean_object* v___x_3038_, lean_object* v_sendIdx_3039_, lean_object* v___y_3040_, uint8_t v_closed_3041_, lean_object* v___f_3042_, lean_object* v_a_3043_, lean_object* v_a_3044_){
_start:
{
lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___x_3045_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3045_, 0, v_snd_3034_);
lean_ctor_set(v___x_3045_, 1, v_consumers_3035_);
lean_ctor_set(v___x_3045_, 2, v_capacity_3036_);
lean_ctor_set(v___x_3045_, 3, v_buf_3037_);
lean_ctor_set(v___x_3045_, 4, v___x_3038_);
lean_ctor_set(v___x_3045_, 5, v_sendIdx_3039_);
lean_ctor_set(v___x_3045_, 6, v___y_3040_);
lean_ctor_set_uint8(v___x_3045_, sizeof(void*)*7, v_closed_3041_);
v___x_3046_ = lean_box(0);
lean_inc(v_a_3043_);
v___x_3047_ = lean_apply_3(v___f_3042_, v___x_3046_, v___x_3045_, v_a_3043_);
return v___x_3047_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2___boxed(lean_object* v_snd_3048_, lean_object* v_consumers_3049_, lean_object* v_capacity_3050_, lean_object* v_buf_3051_, lean_object* v___x_3052_, lean_object* v_sendIdx_3053_, lean_object* v___y_3054_, lean_object* v_closed_3055_, lean_object* v___f_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_){
_start:
{
uint8_t v_closed_boxed_3059_; lean_object* v_res_3060_; 
v_closed_boxed_3059_ = lean_unbox(v_closed_3055_);
v_res_3060_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2(v_snd_3048_, v_consumers_3049_, v_capacity_3050_, v_buf_3051_, v___x_3052_, v_sendIdx_3053_, v___y_3054_, v_closed_boxed_3059_, v___f_3056_, v_a_3057_, v_a_3058_);
lean_dec(v_a_3057_);
return v_res_3060_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3(lean_object* v_toApplicative_3061_, lean_object* v_inst_3062_, lean_object* v_toBind_3063_, lean_object* v_bufCount_3064_, lean_object* v_producers_3065_, lean_object* v_consumers_3066_, lean_object* v_capacity_3067_, lean_object* v_buf_3068_, lean_object* v_sendIdx_3069_, uint8_t v_closed_3070_, lean_object* v_a_3071_, uint8_t v___x_3072_, lean_object* v_inst_3073_, lean_object* v_recvIdx_3074_, lean_object* v___x_3075_, lean_object* v_a_3076_){
_start:
{
lean_object* v___f_3077_; lean_object* v___f_3078_; lean_object* v___y_3080_; lean_object* v___x_3096_; lean_object* v___x_3097_; uint8_t v___x_3098_; 
v___f_3077_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3077_, 0, v_toApplicative_3061_);
lean_closure_set(v___f_3077_, 1, v_a_3076_);
lean_inc_ref(v___f_3077_);
lean_inc(v_toBind_3063_);
lean_inc(v_inst_3062_);
v___f_3078_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_3078_, 0, v_inst_3062_);
lean_closure_set(v___f_3078_, 1, v_toBind_3063_);
lean_closure_set(v___f_3078_, 2, v___f_3077_);
v___x_3096_ = lean_unsigned_to_nat(1u);
v___x_3097_ = lean_nat_add(v_recvIdx_3074_, v___x_3096_);
v___x_3098_ = lean_nat_dec_eq(v___x_3097_, v_capacity_3067_);
if (v___x_3098_ == 0)
{
lean_dec(v___x_3075_);
v___y_3080_ = v___x_3097_;
goto v___jp_3079_;
}
else
{
lean_dec(v___x_3097_);
v___y_3080_ = v___x_3075_;
goto v___jp_3079_;
}
v___jp_3079_:
{
lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; 
v___x_3081_ = lean_unsigned_to_nat(1u);
v___x_3082_ = lean_nat_sub(v_bufCount_3064_, v___x_3081_);
lean_inc(v___y_3080_);
lean_inc(v_sendIdx_3069_);
lean_inc(v___x_3082_);
lean_inc_ref(v_buf_3068_);
lean_inc(v_capacity_3067_);
lean_inc_ref(v_consumers_3066_);
lean_inc_ref(v_producers_3065_);
v___x_3083_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3083_, 0, v_producers_3065_);
lean_ctor_set(v___x_3083_, 1, v_consumers_3066_);
lean_ctor_set(v___x_3083_, 2, v_capacity_3067_);
lean_ctor_set(v___x_3083_, 3, v_buf_3068_);
lean_ctor_set(v___x_3083_, 4, v___x_3082_);
lean_ctor_set(v___x_3083_, 5, v_sendIdx_3069_);
lean_ctor_set(v___x_3083_, 6, v___y_3080_);
lean_ctor_set_uint8(v___x_3083_, sizeof(void*)*7, v_closed_3070_);
v___x_3084_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3065_);
if (!lean_is_scalar(v___x_3084_))
{
lean_object* v_val_3087_; lean_object* v_fst_3088_; lean_object* v_snd_3089_; lean_object* v___x_3090_; lean_object* v___f_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; 
lean_dec_ref_known(v___x_3083_, 7);
lean_dec_ref(v___f_3077_);
lean_dec(v_inst_3062_);
v_val_3087_ = lean_ctor_get(v___x_3084_, 0);
lean_inc(v_val_3087_);
lean_dec_ref_known(v___x_3084_, 1);
v_fst_3088_ = lean_ctor_get(v_val_3087_, 0);
lean_inc(v_fst_3088_);
v_snd_3089_ = lean_ctor_get(v_val_3087_, 1);
lean_inc(v_snd_3089_);
lean_dec(v_val_3087_);
v___x_3090_ = lean_box(v_closed_3070_);
lean_inc(v_a_3071_);
v___f_3091_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__2___boxed), 11, 10);
lean_closure_set(v___f_3091_, 0, v_snd_3089_);
lean_closure_set(v___f_3091_, 1, v_consumers_3066_);
lean_closure_set(v___f_3091_, 2, v_capacity_3067_);
lean_closure_set(v___f_3091_, 3, v_buf_3068_);
lean_closure_set(v___f_3091_, 4, v___x_3082_);
lean_closure_set(v___f_3091_, 5, v_sendIdx_3069_);
lean_closure_set(v___f_3091_, 6, v___y_3080_);
lean_closure_set(v___f_3091_, 7, v___x_3090_);
lean_closure_set(v___f_3091_, 8, v___f_3078_);
lean_closure_set(v___f_3091_, 9, v_a_3071_);
v___x_3092_ = lean_box(v___x_3072_);
v___x_3093_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_3093_, 0, lean_box(0));
lean_closure_set(v___x_3093_, 1, v___x_3092_);
lean_closure_set(v___x_3093_, 2, v_fst_3088_);
v___x_3094_ = lean_apply_2(v_inst_3073_, lean_box(0), v___x_3093_);
v___x_3095_ = lean_apply_4(v_toBind_3063_, lean_box(0), lean_box(0), v___x_3094_, v___f_3091_);
return v___x_3095_;
}
else
{
lean_object* v___x_3085_; lean_object* v___x_3086_; 
lean_dec(v___x_3082_);
lean_dec(v___y_3080_);
lean_dec_ref(v___f_3078_);
lean_dec(v_inst_3073_);
lean_dec(v_sendIdx_3069_);
lean_dec_ref(v_buf_3068_);
lean_dec(v_capacity_3067_);
lean_dec_ref(v_consumers_3066_);
v___x_3085_ = lean_box(0);
v___x_3086_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__1(v_inst_3062_, v_toBind_3063_, v___f_3077_, v___x_3085_, v___x_3083_, v_a_3071_);
return v___x_3086_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3___boxed(lean_object* v_toApplicative_3099_, lean_object* v_inst_3100_, lean_object* v_toBind_3101_, lean_object* v_bufCount_3102_, lean_object* v_producers_3103_, lean_object* v_consumers_3104_, lean_object* v_capacity_3105_, lean_object* v_buf_3106_, lean_object* v_sendIdx_3107_, lean_object* v_closed_3108_, lean_object* v_a_3109_, lean_object* v___x_3110_, lean_object* v_inst_3111_, lean_object* v_recvIdx_3112_, lean_object* v___x_3113_, lean_object* v_a_3114_){
_start:
{
uint8_t v_closed_boxed_3115_; uint8_t v___x_489__boxed_3116_; lean_object* v_res_3117_; 
v_closed_boxed_3115_ = lean_unbox(v_closed_3108_);
v___x_489__boxed_3116_ = lean_unbox(v___x_3110_);
v_res_3117_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3(v_toApplicative_3099_, v_inst_3100_, v_toBind_3101_, v_bufCount_3102_, v_producers_3103_, v_consumers_3104_, v_capacity_3105_, v_buf_3106_, v_sendIdx_3107_, v_closed_boxed_3115_, v_a_3109_, v___x_489__boxed_3116_, v_inst_3111_, v_recvIdx_3112_, v___x_3113_, v_a_3114_);
lean_dec(v_recvIdx_3112_);
lean_dec(v_a_3109_);
lean_dec(v_bufCount_3102_);
return v_res_3117_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4(lean_object* v_toApplicative_3118_, lean_object* v_inst_3119_, lean_object* v_toBind_3120_, lean_object* v_a_3121_, lean_object* v_inst_3122_, lean_object* v_a_3123_){
_start:
{
lean_object* v_producers_3124_; lean_object* v_consumers_3125_; lean_object* v_capacity_3126_; lean_object* v_buf_3127_; lean_object* v_bufCount_3128_; lean_object* v_sendIdx_3129_; lean_object* v_recvIdx_3130_; uint8_t v_closed_3131_; lean_object* v___x_3132_; uint8_t v___x_3133_; 
v_producers_3124_ = lean_ctor_get(v_a_3123_, 0);
lean_inc_ref(v_producers_3124_);
v_consumers_3125_ = lean_ctor_get(v_a_3123_, 1);
lean_inc_ref(v_consumers_3125_);
v_capacity_3126_ = lean_ctor_get(v_a_3123_, 2);
lean_inc(v_capacity_3126_);
v_buf_3127_ = lean_ctor_get(v_a_3123_, 3);
lean_inc_ref(v_buf_3127_);
v_bufCount_3128_ = lean_ctor_get(v_a_3123_, 4);
lean_inc(v_bufCount_3128_);
v_sendIdx_3129_ = lean_ctor_get(v_a_3123_, 5);
lean_inc(v_sendIdx_3129_);
v_recvIdx_3130_ = lean_ctor_get(v_a_3123_, 6);
lean_inc(v_recvIdx_3130_);
v_closed_3131_ = lean_ctor_get_uint8(v_a_3123_, sizeof(void*)*7);
lean_dec_ref(v_a_3123_);
v___x_3132_ = lean_unsigned_to_nat(0u);
v___x_3133_ = lean_nat_dec_eq(v_bufCount_3128_, v___x_3132_);
if (v___x_3133_ == 0)
{
uint8_t v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___f_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; 
v___x_3134_ = 1;
v___x_3135_ = lean_box(v_closed_3131_);
v___x_3136_ = lean_box(v___x_3134_);
lean_inc(v_recvIdx_3130_);
lean_inc(v_a_3121_);
lean_inc_ref(v_buf_3127_);
lean_inc(v_toBind_3120_);
lean_inc(v_inst_3119_);
v___f_3137_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__3___boxed), 16, 15);
lean_closure_set(v___f_3137_, 0, v_toApplicative_3118_);
lean_closure_set(v___f_3137_, 1, v_inst_3119_);
lean_closure_set(v___f_3137_, 2, v_toBind_3120_);
lean_closure_set(v___f_3137_, 3, v_bufCount_3128_);
lean_closure_set(v___f_3137_, 4, v_producers_3124_);
lean_closure_set(v___f_3137_, 5, v_consumers_3125_);
lean_closure_set(v___f_3137_, 6, v_capacity_3126_);
lean_closure_set(v___f_3137_, 7, v_buf_3127_);
lean_closure_set(v___f_3137_, 8, v_sendIdx_3129_);
lean_closure_set(v___f_3137_, 9, v___x_3135_);
lean_closure_set(v___f_3137_, 10, v_a_3121_);
lean_closure_set(v___f_3137_, 11, v___x_3136_);
lean_closure_set(v___f_3137_, 12, v_inst_3122_);
lean_closure_set(v___f_3137_, 13, v_recvIdx_3130_);
lean_closure_set(v___f_3137_, 14, v___x_3132_);
v___x_3138_ = lean_array_fget(v_buf_3127_, v_recvIdx_3130_);
lean_dec(v_recvIdx_3130_);
lean_dec_ref(v_buf_3127_);
v___x_3139_ = lean_box(0);
v___x_3140_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_swap___boxed), 5, 4);
lean_closure_set(v___x_3140_, 0, lean_box(0));
lean_closure_set(v___x_3140_, 1, lean_box(0));
lean_closure_set(v___x_3140_, 2, v___x_3138_);
lean_closure_set(v___x_3140_, 3, v___x_3139_);
v___x_3141_ = lean_apply_2(v_inst_3119_, lean_box(0), v___x_3140_);
v___x_3142_ = lean_apply_4(v_toBind_3120_, lean_box(0), lean_box(0), v___x_3141_, v___f_3137_);
return v___x_3142_;
}
else
{
lean_object* v_toPure_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; 
lean_dec(v_recvIdx_3130_);
lean_dec(v_sendIdx_3129_);
lean_dec(v_bufCount_3128_);
lean_dec_ref(v_buf_3127_);
lean_dec(v_capacity_3126_);
lean_dec_ref(v_consumers_3125_);
lean_dec_ref(v_producers_3124_);
lean_dec(v_inst_3122_);
lean_dec(v_toBind_3120_);
lean_dec(v_inst_3119_);
v_toPure_3143_ = lean_ctor_get(v_toApplicative_3118_, 1);
lean_inc(v_toPure_3143_);
lean_dec_ref(v_toApplicative_3118_);
v___x_3144_ = lean_box(0);
v___x_3145_ = lean_apply_2(v_toPure_3143_, lean_box(0), v___x_3144_);
return v___x_3145_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4___boxed(lean_object* v_toApplicative_3146_, lean_object* v_inst_3147_, lean_object* v_toBind_3148_, lean_object* v_a_3149_, lean_object* v_inst_3150_, lean_object* v_a_3151_){
_start:
{
lean_object* v_res_3152_; 
v_res_3152_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4(v_toApplicative_3146_, v_inst_3147_, v_toBind_3148_, v_a_3149_, v_inst_3150_, v_a_3151_);
lean_dec(v_a_3149_);
return v_res_3152_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg(lean_object* v_inst_3153_, lean_object* v_inst_3154_, lean_object* v_inst_3155_, lean_object* v_a_3156_){
_start:
{
lean_object* v_toApplicative_3157_; lean_object* v_toBind_3158_; lean_object* v___f_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; 
v_toApplicative_3157_ = lean_ctor_get(v_inst_3153_, 0);
lean_inc_ref(v_toApplicative_3157_);
v_toBind_3158_ = lean_ctor_get(v_inst_3153_, 1);
lean_inc_n(v_toBind_3158_, 2);
lean_dec_ref(v_inst_3153_);
lean_inc_n(v_a_3156_, 2);
lean_inc(v_inst_3154_);
v___f_3159_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_3159_, 0, v_toApplicative_3157_);
lean_closure_set(v___f_3159_, 1, v_inst_3154_);
lean_closure_set(v___f_3159_, 2, v_toBind_3158_);
lean_closure_set(v___f_3159_, 3, v_a_3156_);
lean_closure_set(v___f_3159_, 4, v_inst_3155_);
v___x_3160_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3160_, 0, lean_box(0));
lean_closure_set(v___x_3160_, 1, lean_box(0));
lean_closure_set(v___x_3160_, 2, v_a_3156_);
v___x_3161_ = lean_apply_2(v_inst_3154_, lean_box(0), v___x_3160_);
v___x_3162_ = lean_apply_4(v_toBind_3158_, lean_box(0), lean_box(0), v___x_3161_, v___f_3159_);
return v___x_3162_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg___boxed(lean_object* v_inst_3163_, lean_object* v_inst_3164_, lean_object* v_inst_3165_, lean_object* v_a_3166_){
_start:
{
lean_object* v_res_3167_; 
v_res_3167_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg(v_inst_3163_, v_inst_3164_, v_inst_3165_, v_a_3166_);
lean_dec(v_a_3166_);
return v_res_3167_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27(lean_object* v_m_3168_, lean_object* v_00_u03b1_3169_, lean_object* v_inst_3170_, lean_object* v_inst_3171_, lean_object* v_inst_3172_, lean_object* v_a_3173_){
_start:
{
lean_object* v___x_3174_; 
v___x_3174_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___redArg(v_inst_3170_, v_inst_3171_, v_inst_3172_, v_a_3173_);
return v___x_3174_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___boxed(lean_object* v_m_3175_, lean_object* v_00_u03b1_3176_, lean_object* v_inst_3177_, lean_object* v_inst_3178_, lean_object* v_inst_3179_, lean_object* v_a_3180_){
_start:
{
lean_object* v_res_3181_; 
v_res_3181_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27(v_m_3175_, v_00_u03b1_3176_, v_inst_3177_, v_inst_3178_, v_inst_3179_, v_a_3180_);
lean_dec(v_a_3180_);
return v_res_3181_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg(lean_object* v_a_3182_){
_start:
{
lean_object* v___x_3184_; lean_object* v_producers_3185_; lean_object* v_consumers_3186_; lean_object* v_capacity_3187_; lean_object* v_buf_3188_; lean_object* v_bufCount_3189_; lean_object* v_sendIdx_3190_; lean_object* v_recvIdx_3191_; uint8_t v_closed_3192_; lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3224_; 
v___x_3184_ = lean_st_ref_get(v_a_3182_);
v_producers_3185_ = lean_ctor_get(v___x_3184_, 0);
v_consumers_3186_ = lean_ctor_get(v___x_3184_, 1);
v_capacity_3187_ = lean_ctor_get(v___x_3184_, 2);
v_buf_3188_ = lean_ctor_get(v___x_3184_, 3);
v_bufCount_3189_ = lean_ctor_get(v___x_3184_, 4);
v_sendIdx_3190_ = lean_ctor_get(v___x_3184_, 5);
v_recvIdx_3191_ = lean_ctor_get(v___x_3184_, 6);
v_closed_3192_ = lean_ctor_get_uint8(v___x_3184_, sizeof(void*)*7);
v_isSharedCheck_3224_ = !lean_is_exclusive(v___x_3184_);
if (v_isSharedCheck_3224_ == 0)
{
v___x_3194_ = v___x_3184_;
v_isShared_3195_ = v_isSharedCheck_3224_;
goto v_resetjp_3193_;
}
else
{
lean_inc(v_recvIdx_3191_);
lean_inc(v_sendIdx_3190_);
lean_inc(v_bufCount_3189_);
lean_inc(v_buf_3188_);
lean_inc(v_capacity_3187_);
lean_inc(v_consumers_3186_);
lean_inc(v_producers_3185_);
lean_dec(v___x_3184_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3224_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
lean_object* v___x_3196_; uint8_t v___x_3197_; 
v___x_3196_ = lean_unsigned_to_nat(0u);
v___x_3197_ = lean_nat_dec_eq(v_bufCount_3189_, v___x_3196_);
if (v___x_3197_ == 0)
{
uint8_t v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v_st_3203_; lean_object* v___y_3204_; lean_object* v___y_3207_; lean_object* v___x_3220_; lean_object* v___x_3221_; uint8_t v___x_3222_; 
v___x_3198_ = 1;
v___x_3199_ = lean_array_fget_borrowed(v_buf_3188_, v_recvIdx_3191_);
v___x_3200_ = lean_box(0);
v___x_3201_ = lean_st_ref_swap(v___x_3199_, v___x_3200_);
v___x_3220_ = lean_unsigned_to_nat(1u);
v___x_3221_ = lean_nat_add(v_recvIdx_3191_, v___x_3220_);
lean_dec(v_recvIdx_3191_);
v___x_3222_ = lean_nat_dec_eq(v___x_3221_, v_capacity_3187_);
if (v___x_3222_ == 0)
{
v___y_3207_ = v___x_3221_;
goto v___jp_3206_;
}
else
{
lean_dec(v___x_3221_);
v___y_3207_ = v___x_3196_;
goto v___jp_3206_;
}
v___jp_3202_:
{
lean_object* v___x_3205_; 
v___x_3205_ = lean_st_ref_swap(v___y_3204_, v_st_3203_);
lean_dec(v___x_3205_);
return v___x_3201_;
}
v___jp_3206_:
{
lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3211_; 
v___x_3208_ = lean_unsigned_to_nat(1u);
v___x_3209_ = lean_nat_sub(v_bufCount_3189_, v___x_3208_);
lean_dec(v_bufCount_3189_);
lean_inc(v___y_3207_);
lean_inc(v_sendIdx_3190_);
lean_inc(v___x_3209_);
lean_inc_ref(v_buf_3188_);
lean_inc(v_capacity_3187_);
lean_inc_ref(v_consumers_3186_);
lean_inc_ref(v_producers_3185_);
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 6, v___y_3207_);
lean_ctor_set(v___x_3194_, 4, v___x_3209_);
v___x_3211_ = v___x_3194_;
goto v_reusejp_3210_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v_producers_3185_);
lean_ctor_set(v_reuseFailAlloc_3219_, 1, v_consumers_3186_);
lean_ctor_set(v_reuseFailAlloc_3219_, 2, v_capacity_3187_);
lean_ctor_set(v_reuseFailAlloc_3219_, 3, v_buf_3188_);
lean_ctor_set(v_reuseFailAlloc_3219_, 4, v___x_3209_);
lean_ctor_set(v_reuseFailAlloc_3219_, 5, v_sendIdx_3190_);
lean_ctor_set(v_reuseFailAlloc_3219_, 6, v___y_3207_);
lean_ctor_set_uint8(v_reuseFailAlloc_3219_, sizeof(void*)*7, v_closed_3192_);
v___x_3211_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3210_;
}
v_reusejp_3210_:
{
lean_object* v___x_3212_; 
v___x_3212_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3185_);
if (!lean_is_scalar(v___x_3212_))
{
lean_object* v_val_3213_; lean_object* v_fst_3214_; lean_object* v_snd_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; 
lean_dec_ref(v___x_3211_);
v_val_3213_ = lean_ctor_get(v___x_3212_, 0);
lean_inc(v_val_3213_);
lean_dec_ref_known(v___x_3212_, 1);
v_fst_3214_ = lean_ctor_get(v_val_3213_, 0);
lean_inc(v_fst_3214_);
v_snd_3215_ = lean_ctor_get(v_val_3213_, 1);
lean_inc(v_snd_3215_);
lean_dec(v_val_3213_);
v___x_3216_ = lean_box(v___x_3198_);
v___x_3217_ = lean_io_promise_resolve(v___x_3216_, v_fst_3214_);
lean_dec(v_fst_3214_);
v___x_3218_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3218_, 0, v_snd_3215_);
lean_ctor_set(v___x_3218_, 1, v_consumers_3186_);
lean_ctor_set(v___x_3218_, 2, v_capacity_3187_);
lean_ctor_set(v___x_3218_, 3, v_buf_3188_);
lean_ctor_set(v___x_3218_, 4, v___x_3209_);
lean_ctor_set(v___x_3218_, 5, v_sendIdx_3190_);
lean_ctor_set(v___x_3218_, 6, v___y_3207_);
lean_ctor_set_uint8(v___x_3218_, sizeof(void*)*7, v_closed_3192_);
v_st_3203_ = v___x_3218_;
v___y_3204_ = v_a_3182_;
goto v___jp_3202_;
}
else
{
lean_dec(v___x_3209_);
lean_dec(v___y_3207_);
lean_dec(v_sendIdx_3190_);
lean_dec_ref(v_buf_3188_);
lean_dec(v_capacity_3187_);
lean_dec_ref(v_consumers_3186_);
v_st_3203_ = v___x_3211_;
v___y_3204_ = v_a_3182_;
goto v___jp_3202_;
}
}
}
}
else
{
lean_object* v___x_3223_; 
lean_del_object(v___x_3194_);
lean_dec(v_recvIdx_3191_);
lean_dec(v_sendIdx_3190_);
lean_dec(v_bufCount_3189_);
lean_dec_ref(v_buf_3188_);
lean_dec(v_capacity_3187_);
lean_dec_ref(v_consumers_3186_);
lean_dec_ref(v_producers_3185_);
v___x_3223_ = lean_box(0);
return v___x_3223_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg___boxed(lean_object* v_a_3225_, lean_object* v___y_3226_){
_start:
{
lean_object* v_res_3227_; 
v_res_3227_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg(v_a_3225_);
lean_dec(v_a_3225_);
return v_res_3227_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0(lean_object* v_00_u03b1_3228_, lean_object* v_a_3229_){
_start:
{
lean_object* v___x_3231_; 
v___x_3231_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg(v_a_3229_);
return v___x_3231_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___boxed(lean_object* v_00_u03b1_3232_, lean_object* v_a_3233_, lean_object* v___y_3234_){
_start:
{
lean_object* v_res_3235_; 
v_res_3235_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0(v_00_u03b1_3232_, v_a_3233_);
lean_dec(v_a_3233_);
return v_res_3235_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg(lean_object* v_ch_3237_){
_start:
{
lean_object* v___f_3239_; lean_object* v___x_3240_; 
v___f_3239_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg___closed__0));
v___x_3240_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_3237_, v___f_3239_);
return v___x_3240_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg___boxed(lean_object* v_ch_3241_, lean_object* v_a_3242_){
_start:
{
lean_object* v_res_3243_; 
v_res_3243_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg(v_ch_3241_);
return v_res_3243_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv(lean_object* v_00_u03b1_3244_, lean_object* v_ch_3245_){
_start:
{
lean_object* v___x_3247_; 
v___x_3247_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg(v_ch_3245_);
return v___x_3247_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___boxed(lean_object* v_00_u03b1_3248_, lean_object* v_ch_3249_, lean_object* v_a_3250_){
_start:
{
lean_object* v_res_3251_; 
v_res_3251_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv(v_00_u03b1_3248_, v_ch_3249_);
return v_res_3251_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0(lean_object* v_val_3252_, lean_object* v_ch_3253_, lean_object* v_res_3254_){
_start:
{
if (!lean_is_scalar(v_res_3254_))
{
lean_object* v_val_3258_; uint8_t v___x_3259_; 
v_val_3258_ = lean_ctor_get(v_res_3254_, 0);
v___x_3259_ = lean_unbox(v_val_3258_);
if (v___x_3259_ == 0)
{
lean_dec_ref(v_ch_3253_);
goto v___jp_3256_;
}
else
{
lean_object* v___x_3260_; 
lean_dec(v_val_3252_);
v___x_3260_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(v_ch_3253_);
return v___x_3260_;
}
}
else
{
lean_dec_ref(v_ch_3253_);
goto v___jp_3256_;
}
v___jp_3256_:
{
lean_object* v___x_3257_; 
v___x_3257_ = lean_task_pure(v_val_3252_);
return v___x_3257_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0___boxed(lean_object* v_val_3261_, lean_object* v_ch_3262_, lean_object* v_res_3263_, lean_object* v___y_3264_){
_start:
{
lean_object* v_res_3265_; 
v_res_3265_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0(v_val_3261_, v_ch_3262_, v_res_3263_);
lean_dec(v_res_3263_);
return v_res_3265_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1(lean_object* v_ch_3266_, lean_object* v___y_3267_){
_start:
{
lean_object* v___x_3269_; 
v___x_3269_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_spec__0___redArg(v___y_3267_);
if (!lean_is_scalar(v___x_3269_))
{
lean_object* v___x_3298_; 
lean_dec_ref(v_ch_3266_);
v___x_3298_ = lean_task_pure(v___x_3269_);
return v___x_3298_;
}
else
{
lean_object* v___f_3270_; lean_object* v___x_3271_; uint8_t v_closed_3272_; 
v___f_3270_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3270_, 0, v___x_3269_);
lean_closure_set(v___f_3270_, 1, v_ch_3266_);
v___x_3271_ = lean_st_ref_get(v___y_3267_);
v_closed_3272_ = lean_ctor_get_uint8(v___x_3271_, sizeof(void*)*7);
lean_dec(v___x_3271_);
if (v_closed_3272_ == 0)
{
lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v_producers_3275_; lean_object* v_consumers_3276_; lean_object* v_capacity_3277_; lean_object* v_buf_3278_; lean_object* v_bufCount_3279_; lean_object* v_sendIdx_3280_; lean_object* v_recvIdx_3281_; uint8_t v_closed_3282_; lean_object* v___x_3284_; uint8_t v_isShared_3285_; uint8_t v_isSharedCheck_3296_; 
v___x_3273_ = lean_io_promise_new();
v___x_3274_ = lean_st_ref_take(v___y_3267_);
v_producers_3275_ = lean_ctor_get(v___x_3274_, 0);
v_consumers_3276_ = lean_ctor_get(v___x_3274_, 1);
v_capacity_3277_ = lean_ctor_get(v___x_3274_, 2);
v_buf_3278_ = lean_ctor_get(v___x_3274_, 3);
v_bufCount_3279_ = lean_ctor_get(v___x_3274_, 4);
v_sendIdx_3280_ = lean_ctor_get(v___x_3274_, 5);
v_recvIdx_3281_ = lean_ctor_get(v___x_3274_, 6);
v_closed_3282_ = lean_ctor_get_uint8(v___x_3274_, sizeof(void*)*7);
v_isSharedCheck_3296_ = !lean_is_exclusive(v___x_3274_);
if (v_isSharedCheck_3296_ == 0)
{
v___x_3284_ = v___x_3274_;
v_isShared_3285_ = v_isSharedCheck_3296_;
goto v_resetjp_3283_;
}
else
{
lean_inc(v_recvIdx_3281_);
lean_inc(v_sendIdx_3280_);
lean_inc(v_bufCount_3279_);
lean_inc(v_buf_3278_);
lean_inc(v_capacity_3277_);
lean_inc(v_consumers_3276_);
lean_inc(v_producers_3275_);
lean_dec(v___x_3274_);
v___x_3284_ = lean_box(0);
v_isShared_3285_ = v_isSharedCheck_3296_;
goto v_resetjp_3283_;
}
v_resetjp_3283_:
{
lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3290_; 
v___x_3286_ = lean_box(0);
lean_inc(v___x_3273_);
v___x_3287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3287_, 0, v___x_3273_);
lean_ctor_set(v___x_3287_, 1, v___x_3286_);
v___x_3288_ = l_Std_Queue_enqueue___redArg(v___x_3287_, v_consumers_3276_);
if (v_isShared_3285_ == 0)
{
lean_ctor_set(v___x_3284_, 1, v___x_3288_);
v___x_3290_ = v___x_3284_;
goto v_reusejp_3289_;
}
else
{
lean_object* v_reuseFailAlloc_3295_; 
v_reuseFailAlloc_3295_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3295_, 0, v_producers_3275_);
lean_ctor_set(v_reuseFailAlloc_3295_, 1, v___x_3288_);
lean_ctor_set(v_reuseFailAlloc_3295_, 2, v_capacity_3277_);
lean_ctor_set(v_reuseFailAlloc_3295_, 3, v_buf_3278_);
lean_ctor_set(v_reuseFailAlloc_3295_, 4, v_bufCount_3279_);
lean_ctor_set(v_reuseFailAlloc_3295_, 5, v_sendIdx_3280_);
lean_ctor_set(v_reuseFailAlloc_3295_, 6, v_recvIdx_3281_);
lean_ctor_set_uint8(v_reuseFailAlloc_3295_, sizeof(void*)*7, v_closed_3282_);
v___x_3290_ = v_reuseFailAlloc_3295_;
goto v_reusejp_3289_;
}
v_reusejp_3289_:
{
lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; 
v___x_3291_ = lean_st_ref_put(v___y_3267_, v___x_3290_);
v___x_3292_ = lean_io_promise_result_opt(v___x_3273_);
lean_dec(v___x_3273_);
v___x_3293_ = lean_unsigned_to_nat(0u);
v___x_3294_ = lean_io_bind_task(v___x_3292_, v___f_3270_, v___x_3293_, v_closed_3272_);
return v___x_3294_;
}
}
}
else
{
lean_object* v___x_3297_; 
lean_dec_ref(v___f_3270_);
v___x_3297_ = lean_task_pure(v___x_3269_);
return v___x_3297_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1___boxed(lean_object* v_ch_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_){
_start:
{
lean_object* v_res_3302_; 
v_res_3302_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1(v_ch_3299_, v___y_3300_);
lean_dec(v___y_3300_);
return v_res_3302_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(lean_object* v_ch_3303_){
_start:
{
lean_object* v___f_3305_; lean_object* v___x_3306_; 
lean_inc_ref(v_ch_3303_);
v___f_3305_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3305_, 0, v_ch_3303_);
v___x_3306_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend_spec__1___redArg(v_ch_3303_, v___f_3305_);
return v___x_3306_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg___boxed(lean_object* v_ch_3307_, lean_object* v_a_3308_){
_start:
{
lean_object* v_res_3309_; 
v_res_3309_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(v_ch_3307_);
return v_res_3309_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv(lean_object* v_00_u03b1_3310_, lean_object* v_ch_3311_){
_start:
{
lean_object* v___x_3313_; 
v___x_3313_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(v_ch_3311_);
return v___x_3313_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___boxed(lean_object* v_00_u03b1_3314_, lean_object* v_ch_3315_, lean_object* v_a_3316_){
_start:
{
lean_object* v_res_3317_; 
v_res_3317_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv(v_00_u03b1_3314_, v_ch_3315_);
return v_res_3317_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0(lean_object* v_toApplicative_3318_, lean_object* v_a_3319_){
_start:
{
uint8_t v___y_3321_; lean_object* v_bufCount_3325_; uint8_t v_closed_3326_; lean_object* v___x_3327_; uint8_t v___x_3328_; 
v_bufCount_3325_ = lean_ctor_get(v_a_3319_, 4);
v_closed_3326_ = lean_ctor_get_uint8(v_a_3319_, sizeof(void*)*7);
v___x_3327_ = lean_unsigned_to_nat(0u);
v___x_3328_ = lean_nat_dec_eq(v_bufCount_3325_, v___x_3327_);
if (v___x_3328_ == 0)
{
uint8_t v___x_3329_; 
v___x_3329_ = 1;
v___y_3321_ = v___x_3329_;
goto v___jp_3320_;
}
else
{
v___y_3321_ = v_closed_3326_;
goto v___jp_3320_;
}
v___jp_3320_:
{
lean_object* v_toPure_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; 
v_toPure_3322_ = lean_ctor_get(v_toApplicative_3318_, 1);
lean_inc(v_toPure_3322_);
lean_dec_ref(v_toApplicative_3318_);
v___x_3323_ = lean_box(v___y_3321_);
v___x_3324_ = lean_apply_2(v_toPure_3322_, lean_box(0), v___x_3323_);
return v___x_3324_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0___boxed(lean_object* v_toApplicative_3330_, lean_object* v_a_3331_){
_start:
{
lean_object* v_res_3332_; 
v_res_3332_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0(v_toApplicative_3330_, v_a_3331_);
lean_dec_ref(v_a_3331_);
return v_res_3332_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg(lean_object* v_inst_3333_, lean_object* v_inst_3334_, lean_object* v_a_3335_){
_start:
{
lean_object* v_toApplicative_3336_; lean_object* v_toBind_3337_; lean_object* v___f_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; 
v_toApplicative_3336_ = lean_ctor_get(v_inst_3333_, 0);
lean_inc_ref(v_toApplicative_3336_);
v_toBind_3337_ = lean_ctor_get(v_inst_3333_, 1);
lean_inc(v_toBind_3337_);
lean_dec_ref(v_inst_3333_);
v___f_3338_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3338_, 0, v_toApplicative_3336_);
lean_inc(v_a_3335_);
v___x_3339_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3339_, 0, lean_box(0));
lean_closure_set(v___x_3339_, 1, lean_box(0));
lean_closure_set(v___x_3339_, 2, v_a_3335_);
v___x_3340_ = lean_apply_2(v_inst_3334_, lean_box(0), v___x_3339_);
v___x_3341_ = lean_apply_4(v_toBind_3337_, lean_box(0), lean_box(0), v___x_3340_, v___f_3338_);
return v___x_3341_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___boxed(lean_object* v_inst_3342_, lean_object* v_inst_3343_, lean_object* v_a_3344_){
_start:
{
lean_object* v_res_3345_; 
v_res_3345_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg(v_inst_3342_, v_inst_3343_, v_a_3344_);
lean_dec(v_a_3344_);
return v_res_3345_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27(lean_object* v_m_3346_, lean_object* v_00_u03b1_3347_, lean_object* v_inst_3348_, lean_object* v_inst_3349_, lean_object* v_a_3350_){
_start:
{
lean_object* v_toApplicative_3351_; lean_object* v_toBind_3352_; lean_object* v___f_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; 
v_toApplicative_3351_ = lean_ctor_get(v_inst_3348_, 0);
lean_inc_ref(v_toApplicative_3351_);
v_toBind_3352_ = lean_ctor_get(v_inst_3348_, 1);
lean_inc(v_toBind_3352_);
lean_dec_ref(v_inst_3348_);
v___f_3353_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3353_, 0, v_toApplicative_3351_);
lean_inc(v_a_3350_);
v___x_3354_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3354_, 0, lean_box(0));
lean_closure_set(v___x_3354_, 1, lean_box(0));
lean_closure_set(v___x_3354_, 2, v_a_3350_);
v___x_3355_ = lean_apply_2(v_inst_3349_, lean_box(0), v___x_3354_);
v___x_3356_ = lean_apply_4(v_toBind_3352_, lean_box(0), lean_box(0), v___x_3355_, v___f_3353_);
return v___x_3356_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27___boxed(lean_object* v_m_3357_, lean_object* v_00_u03b1_3358_, lean_object* v_inst_3359_, lean_object* v_inst_3360_, lean_object* v_a_3361_){
_start:
{
lean_object* v_res_3362_; 
v_res_3362_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvReady_x27(v_m_3357_, v_00_u03b1_3358_, v_inst_3359_, v_inst_3360_, v_a_3361_);
lean_dec(v_a_3361_);
return v_res_3362_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(lean_object* v_a_3363_){
_start:
{
lean_object* v___x_3365_; lean_object* v_producers_3366_; lean_object* v_consumers_3367_; lean_object* v_capacity_3368_; lean_object* v_buf_3369_; lean_object* v_bufCount_3370_; lean_object* v_sendIdx_3371_; lean_object* v_recvIdx_3372_; uint8_t v_closed_3373_; lean_object* v___x_3375_; uint8_t v_isShared_3376_; uint8_t v_isSharedCheck_3407_; 
v___x_3365_ = lean_st_ref_get(v_a_3363_);
v_producers_3366_ = lean_ctor_get(v___x_3365_, 0);
v_consumers_3367_ = lean_ctor_get(v___x_3365_, 1);
v_capacity_3368_ = lean_ctor_get(v___x_3365_, 2);
v_buf_3369_ = lean_ctor_get(v___x_3365_, 3);
v_bufCount_3370_ = lean_ctor_get(v___x_3365_, 4);
v_sendIdx_3371_ = lean_ctor_get(v___x_3365_, 5);
v_recvIdx_3372_ = lean_ctor_get(v___x_3365_, 6);
v_closed_3373_ = lean_ctor_get_uint8(v___x_3365_, sizeof(void*)*7);
v_isSharedCheck_3407_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3407_ == 0)
{
v___x_3375_ = v___x_3365_;
v_isShared_3376_ = v_isSharedCheck_3407_;
goto v_resetjp_3374_;
}
else
{
lean_inc(v_recvIdx_3372_);
lean_inc(v_sendIdx_3371_);
lean_inc(v_bufCount_3370_);
lean_inc(v_buf_3369_);
lean_inc(v_capacity_3368_);
lean_inc(v_consumers_3367_);
lean_inc(v_producers_3366_);
lean_dec(v___x_3365_);
v___x_3375_ = lean_box(0);
v_isShared_3376_ = v_isSharedCheck_3407_;
goto v_resetjp_3374_;
}
v_resetjp_3374_:
{
lean_object* v___x_3377_; uint8_t v___x_3378_; 
v___x_3377_ = lean_unsigned_to_nat(0u);
v___x_3378_ = lean_nat_dec_eq(v_bufCount_3370_, v___x_3377_);
if (v___x_3378_ == 0)
{
uint8_t v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v_st_3384_; lean_object* v___y_3385_; lean_object* v___y_3389_; lean_object* v___x_3402_; lean_object* v___x_3403_; uint8_t v___x_3404_; 
v___x_3379_ = 1;
v___x_3380_ = lean_array_fget_borrowed(v_buf_3369_, v_recvIdx_3372_);
v___x_3381_ = lean_box(0);
v___x_3382_ = lean_st_ref_swap(v___x_3380_, v___x_3381_);
v___x_3402_ = lean_unsigned_to_nat(1u);
v___x_3403_ = lean_nat_add(v_recvIdx_3372_, v___x_3402_);
lean_dec(v_recvIdx_3372_);
v___x_3404_ = lean_nat_dec_eq(v___x_3403_, v_capacity_3368_);
if (v___x_3404_ == 0)
{
v___y_3389_ = v___x_3403_;
goto v___jp_3388_;
}
else
{
lean_dec(v___x_3403_);
v___y_3389_ = v___x_3377_;
goto v___jp_3388_;
}
v___jp_3383_:
{
lean_object* v___x_3386_; lean_object* v___x_3387_; 
v___x_3386_ = lean_st_ref_swap(v___y_3385_, v_st_3384_);
lean_dec(v___x_3386_);
v___x_3387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3387_, 0, v___x_3382_);
return v___x_3387_;
}
v___jp_3388_:
{
lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3393_; 
v___x_3390_ = lean_unsigned_to_nat(1u);
v___x_3391_ = lean_nat_sub(v_bufCount_3370_, v___x_3390_);
lean_dec(v_bufCount_3370_);
lean_inc(v___y_3389_);
lean_inc(v_sendIdx_3371_);
lean_inc(v___x_3391_);
lean_inc_ref(v_buf_3369_);
lean_inc(v_capacity_3368_);
lean_inc_ref(v_consumers_3367_);
lean_inc_ref(v_producers_3366_);
if (v_isShared_3376_ == 0)
{
lean_ctor_set(v___x_3375_, 6, v___y_3389_);
lean_ctor_set(v___x_3375_, 4, v___x_3391_);
v___x_3393_ = v___x_3375_;
goto v_reusejp_3392_;
}
else
{
lean_object* v_reuseFailAlloc_3401_; 
v_reuseFailAlloc_3401_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3401_, 0, v_producers_3366_);
lean_ctor_set(v_reuseFailAlloc_3401_, 1, v_consumers_3367_);
lean_ctor_set(v_reuseFailAlloc_3401_, 2, v_capacity_3368_);
lean_ctor_set(v_reuseFailAlloc_3401_, 3, v_buf_3369_);
lean_ctor_set(v_reuseFailAlloc_3401_, 4, v___x_3391_);
lean_ctor_set(v_reuseFailAlloc_3401_, 5, v_sendIdx_3371_);
lean_ctor_set(v_reuseFailAlloc_3401_, 6, v___y_3389_);
lean_ctor_set_uint8(v_reuseFailAlloc_3401_, sizeof(void*)*7, v_closed_3373_);
v___x_3393_ = v_reuseFailAlloc_3401_;
goto v_reusejp_3392_;
}
v_reusejp_3392_:
{
lean_object* v___x_3394_; 
v___x_3394_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3366_);
if (!lean_is_scalar(v___x_3394_))
{
lean_object* v_val_3395_; lean_object* v_fst_3396_; lean_object* v_snd_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; 
lean_dec_ref(v___x_3393_);
v_val_3395_ = lean_ctor_get(v___x_3394_, 0);
lean_inc(v_val_3395_);
lean_dec_ref_known(v___x_3394_, 1);
v_fst_3396_ = lean_ctor_get(v_val_3395_, 0);
lean_inc(v_fst_3396_);
v_snd_3397_ = lean_ctor_get(v_val_3395_, 1);
lean_inc(v_snd_3397_);
lean_dec(v_val_3395_);
v___x_3398_ = lean_box(v___x_3379_);
v___x_3399_ = lean_io_promise_resolve(v___x_3398_, v_fst_3396_);
lean_dec(v_fst_3396_);
v___x_3400_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3400_, 0, v_snd_3397_);
lean_ctor_set(v___x_3400_, 1, v_consumers_3367_);
lean_ctor_set(v___x_3400_, 2, v_capacity_3368_);
lean_ctor_set(v___x_3400_, 3, v_buf_3369_);
lean_ctor_set(v___x_3400_, 4, v___x_3391_);
lean_ctor_set(v___x_3400_, 5, v_sendIdx_3371_);
lean_ctor_set(v___x_3400_, 6, v___y_3389_);
lean_ctor_set_uint8(v___x_3400_, sizeof(void*)*7, v_closed_3373_);
v_st_3384_ = v___x_3400_;
v___y_3385_ = v_a_3363_;
goto v___jp_3383_;
}
else
{
lean_dec(v___x_3391_);
lean_dec(v___y_3389_);
lean_dec(v_sendIdx_3371_);
lean_dec_ref(v_buf_3369_);
lean_dec(v_capacity_3368_);
lean_dec_ref(v_consumers_3367_);
v_st_3384_ = v___x_3393_;
v___y_3385_ = v_a_3363_;
goto v___jp_3383_;
}
}
}
}
else
{
lean_object* v___x_3405_; lean_object* v___x_3406_; 
lean_del_object(v___x_3375_);
lean_dec(v_recvIdx_3372_);
lean_dec(v_sendIdx_3371_);
lean_dec(v_bufCount_3370_);
lean_dec_ref(v_buf_3369_);
lean_dec(v_capacity_3368_);
lean_dec_ref(v_consumers_3367_);
lean_dec_ref(v_producers_3366_);
v___x_3405_ = lean_box(0);
v___x_3406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3406_, 0, v___x_3405_);
return v___x_3406_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg___boxed(lean_object* v_a_3408_, lean_object* v___y_3409_){
_start:
{
lean_object* v_res_3410_; 
v_res_3410_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(v_a_3408_);
lean_dec(v_a_3408_);
return v_res_3410_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0(lean_object* v_00_u03b1_3411_, lean_object* v_a_3412_){
_start:
{
lean_object* v___x_3414_; 
v___x_3414_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(v_a_3412_);
return v___x_3414_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___boxed(lean_object* v_00_u03b1_3415_, lean_object* v_a_3416_, lean_object* v___y_3417_){
_start:
{
lean_object* v_res_3418_; 
v_res_3418_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0(v_00_u03b1_3415_, v_a_3416_);
lean_dec(v_a_3416_);
return v_res_3418_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(lean_object* v_w_3419_, lean_object* v_lose_3420_){
_start:
{
lean_object* v_finished_3422_; lean_object* v_promise_3423_; lean_object* v___x_3424_; uint8_t v___y_3426_; uint8_t v___x_3434_; 
v_finished_3422_ = lean_ctor_get(v_w_3419_, 0);
v_promise_3423_ = lean_ctor_get(v_w_3419_, 1);
v___x_3424_ = lean_st_ref_take(v_finished_3422_);
v___x_3434_ = lean_unbox(v___x_3424_);
lean_dec(v___x_3424_);
if (v___x_3434_ == 0)
{
uint8_t v___x_3435_; 
v___x_3435_ = 1;
v___y_3426_ = v___x_3435_;
goto v___jp_3425_;
}
else
{
uint8_t v___x_3436_; 
v___x_3436_ = 0;
v___y_3426_ = v___x_3436_;
goto v___jp_3425_;
}
v___jp_3425_:
{
uint8_t v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; 
v___x_3427_ = 1;
v___x_3428_ = lean_box(v___x_3427_);
v___x_3429_ = lean_st_ref_put(v_finished_3422_, v___x_3428_);
if (v___y_3426_ == 0)
{
lean_object* v___x_3430_; 
v___x_3430_ = lean_apply_1(v_lose_3420_, lean_box(0));
return v___x_3430_;
}
else
{
lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; 
lean_dec_ref(v_lose_3420_);
v___x_3431_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__0));
v___x_3432_ = lean_io_promise_resolve(v___x_3431_, v_promise_3423_);
v___x_3433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3433_, 0, v___x_3432_);
return v___x_3433_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg___boxed(lean_object* v_w_3437_, lean_object* v_lose_3438_, lean_object* v___y_3439_){
_start:
{
lean_object* v_res_3440_; 
v_res_3440_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(v_w_3437_, v_lose_3438_);
lean_dec_ref(v_w_3437_);
return v_res_3440_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1(lean_object* v_00_u03b1_3441_, lean_object* v_w_3442_, lean_object* v_lose_3443_){
_start:
{
lean_object* v___x_3445_; 
v___x_3445_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(v_w_3442_, v_lose_3443_);
return v___x_3445_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___boxed(lean_object* v_00_u03b1_3446_, lean_object* v_w_3447_, lean_object* v_lose_3448_, lean_object* v___y_3449_){
_start:
{
lean_object* v_res_3450_; 
v_res_3450_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1(v_00_u03b1_3446_, v_w_3447_, v_lose_3448_);
lean_dec_ref(v_w_3447_);
return v_res_3450_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(lean_object* v_w_3451_, lean_object* v_lose_3452_, lean_object* v___y_3453_){
_start:
{
lean_object* v_finished_3455_; lean_object* v_promise_3456_; lean_object* v___x_3457_; uint8_t v___y_3459_; uint8_t v___x_3475_; 
v_finished_3455_ = lean_ctor_get(v_w_3451_, 0);
v_promise_3456_ = lean_ctor_get(v_w_3451_, 1);
v___x_3457_ = lean_st_ref_take(v_finished_3455_);
v___x_3475_ = lean_unbox(v___x_3457_);
lean_dec(v___x_3457_);
if (v___x_3475_ == 0)
{
uint8_t v___x_3476_; 
v___x_3476_ = 1;
v___y_3459_ = v___x_3476_;
goto v___jp_3458_;
}
else
{
uint8_t v___x_3477_; 
v___x_3477_ = 0;
v___y_3459_ = v___x_3477_;
goto v___jp_3458_;
}
v___jp_3458_:
{
uint8_t v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; 
v___x_3460_ = 1;
v___x_3461_ = lean_box(v___x_3460_);
v___x_3462_ = lean_st_ref_put(v_finished_3455_, v___x_3461_);
if (v___y_3459_ == 0)
{
lean_object* v___x_3463_; 
lean_inc(v___y_3453_);
v___x_3463_ = lean_apply_2(v_lose_3452_, v___y_3453_, lean_box(0));
return v___x_3463_;
}
else
{
lean_object* v___x_3464_; lean_object* v_a_3465_; lean_object* v___x_3467_; uint8_t v_isShared_3468_; uint8_t v_isSharedCheck_3474_; 
lean_dec_ref(v_lose_3452_);
v___x_3464_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__0___redArg(v___y_3453_);
v_a_3465_ = lean_ctor_get(v___x_3464_, 0);
v_isSharedCheck_3474_ = !lean_is_exclusive(v___x_3464_);
if (v_isSharedCheck_3474_ == 0)
{
v___x_3467_ = v___x_3464_;
v_isShared_3468_ = v_isSharedCheck_3474_;
goto v_resetjp_3466_;
}
else
{
lean_inc(v_a_3465_);
lean_dec(v___x_3464_);
v___x_3467_ = lean_box(0);
v_isShared_3468_ = v_isSharedCheck_3474_;
goto v_resetjp_3466_;
}
v_resetjp_3466_:
{
lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3472_; 
v___x_3469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3469_, 0, v_a_3465_);
v___x_3470_ = lean_io_promise_resolve(v___x_3469_, v_promise_3456_);
if (v_isShared_3468_ == 0)
{
lean_ctor_set(v___x_3467_, 0, v___x_3470_);
v___x_3472_ = v___x_3467_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3473_; 
v_reuseFailAlloc_3473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3473_, 0, v___x_3470_);
v___x_3472_ = v_reuseFailAlloc_3473_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
return v___x_3472_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg___boxed(lean_object* v_w_3478_, lean_object* v_lose_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_){
_start:
{
lean_object* v_res_3482_; 
v_res_3482_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(v_w_3478_, v_lose_3479_, v___y_3480_);
lean_dec(v___y_3480_);
lean_dec_ref(v_w_3478_);
return v_res_3482_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2(lean_object* v_00_u03b1_3483_, lean_object* v_w_3484_, lean_object* v_lose_3485_, lean_object* v___y_3486_){
_start:
{
lean_object* v___x_3488_; 
v___x_3488_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(v_w_3484_, v_lose_3485_, v___y_3486_);
return v___x_3488_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___boxed(lean_object* v_00_u03b1_3489_, lean_object* v_w_3490_, lean_object* v_lose_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_){
_start:
{
lean_object* v_res_3494_; 
v_res_3494_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2(v_00_u03b1_3489_, v_w_3490_, v_lose_3491_, v___y_3492_);
lean_dec(v___y_3492_);
lean_dec_ref(v_w_3490_);
return v_res_3494_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(lean_object* v_mutex_3495_, lean_object* v_k_3496_){
_start:
{
lean_object* v_ref_3498_; lean_object* v_mutex_3499_; lean_object* v___x_3500_; lean_object* v_r_3501_; 
v_ref_3498_ = lean_ctor_get(v_mutex_3495_, 0);
lean_inc(v_ref_3498_);
v_mutex_3499_ = lean_ctor_get(v_mutex_3495_, 1);
lean_inc(v_mutex_3499_);
lean_dec_ref(v_mutex_3495_);
v___x_3500_ = lean_io_basemutex_lock(v_mutex_3499_);
v_r_3501_ = lean_apply_2(v_k_3496_, v_ref_3498_, lean_box(0));
if (lean_ptr_tag(v_r_3501_) == 0)
{
lean_object* v_a_3502_; lean_object* v___x_3504_; uint8_t v_isShared_3505_; uint8_t v_isSharedCheck_3510_; 
v_a_3502_ = lean_ctor_get(v_r_3501_, 0);
v_isSharedCheck_3510_ = !lean_is_exclusive(v_r_3501_);
if (v_isSharedCheck_3510_ == 0)
{
v___x_3504_ = v_r_3501_;
v_isShared_3505_ = v_isSharedCheck_3510_;
goto v_resetjp_3503_;
}
else
{
lean_inc(v_a_3502_);
lean_dec(v_r_3501_);
v___x_3504_ = lean_box(0);
v_isShared_3505_ = v_isSharedCheck_3510_;
goto v_resetjp_3503_;
}
v_resetjp_3503_:
{
lean_object* v___x_3506_; lean_object* v___x_3508_; 
v___x_3506_ = lean_io_basemutex_unlock(v_mutex_3499_);
lean_dec(v_mutex_3499_);
if (v_isShared_3505_ == 0)
{
v___x_3508_ = v___x_3504_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3509_; 
v_reuseFailAlloc_3509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3509_, 0, v_a_3502_);
v___x_3508_ = v_reuseFailAlloc_3509_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
return v___x_3508_;
}
}
}
else
{
lean_object* v_a_3511_; lean_object* v___x_3513_; uint8_t v_isShared_3514_; uint8_t v_isSharedCheck_3519_; 
v_a_3511_ = lean_ctor_get(v_r_3501_, 0);
v_isSharedCheck_3519_ = !lean_is_exclusive(v_r_3501_);
if (v_isSharedCheck_3519_ == 0)
{
v___x_3513_ = v_r_3501_;
v_isShared_3514_ = v_isSharedCheck_3519_;
goto v_resetjp_3512_;
}
else
{
lean_inc(v_a_3511_);
lean_dec(v_r_3501_);
v___x_3513_ = lean_box(0);
v_isShared_3514_ = v_isSharedCheck_3519_;
goto v_resetjp_3512_;
}
v_resetjp_3512_:
{
lean_object* v___x_3515_; lean_object* v___x_3517_; 
v___x_3515_ = lean_io_basemutex_unlock(v_mutex_3499_);
lean_dec(v_mutex_3499_);
if (v_isShared_3514_ == 0)
{
v___x_3517_ = v___x_3513_;
goto v_reusejp_3516_;
}
else
{
lean_object* v_reuseFailAlloc_3518_; 
v_reuseFailAlloc_3518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3518_, 0, v_a_3511_);
v___x_3517_ = v_reuseFailAlloc_3518_;
goto v_reusejp_3516_;
}
v_reusejp_3516_:
{
return v___x_3517_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg___boxed(lean_object* v_mutex_3520_, lean_object* v_k_3521_, lean_object* v___y_3522_){
_start:
{
lean_object* v_res_3523_; 
v_res_3523_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(v_mutex_3520_, v_k_3521_);
return v_res_3523_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3(lean_object* v_00_u03b1_3524_, lean_object* v_00_u03b2_3525_, lean_object* v_mutex_3526_, lean_object* v_k_3527_){
_start:
{
lean_object* v___x_3529_; 
v___x_3529_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(v_mutex_3526_, v_k_3527_);
return v___x_3529_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___boxed(lean_object* v_00_u03b1_3530_, lean_object* v_00_u03b2_3531_, lean_object* v_mutex_3532_, lean_object* v_k_3533_, lean_object* v___y_3534_){
_start:
{
lean_object* v_res_3535_; 
v_res_3535_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3(v_00_u03b1_3530_, v_00_u03b2_3531_, v_mutex_3532_, v_k_3533_);
return v_res_3535_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0(lean_object* v___x_3536_){
_start:
{
lean_object* v___x_3538_; 
v___x_3538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3536_);
return v___x_3538_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0___boxed(lean_object* v___x_3539_, lean_object* v___y_3540_){
_start:
{
lean_object* v_res_3541_; 
v_res_3541_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__0(v___x_3539_);
return v_res_3541_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2(uint8_t v_____do__lift_3542_, lean_object* v___y_3543_){
_start:
{
lean_object* v___x_3545_; lean_object* v_producers_3546_; lean_object* v_consumers_3547_; lean_object* v_capacity_3548_; lean_object* v_buf_3549_; lean_object* v_bufCount_3550_; lean_object* v_sendIdx_3551_; lean_object* v_recvIdx_3552_; uint8_t v_closed_3553_; lean_object* v___x_3555_; uint8_t v_isShared_3556_; uint8_t v_isSharedCheck_3576_; 
v___x_3545_ = lean_st_ref_get(v___y_3543_);
v_producers_3546_ = lean_ctor_get(v___x_3545_, 0);
v_consumers_3547_ = lean_ctor_get(v___x_3545_, 1);
v_capacity_3548_ = lean_ctor_get(v___x_3545_, 2);
v_buf_3549_ = lean_ctor_get(v___x_3545_, 3);
v_bufCount_3550_ = lean_ctor_get(v___x_3545_, 4);
v_sendIdx_3551_ = lean_ctor_get(v___x_3545_, 5);
v_recvIdx_3552_ = lean_ctor_get(v___x_3545_, 6);
v_closed_3553_ = lean_ctor_get_uint8(v___x_3545_, sizeof(void*)*7);
v_isSharedCheck_3576_ = !lean_is_exclusive(v___x_3545_);
if (v_isSharedCheck_3576_ == 0)
{
v___x_3555_ = v___x_3545_;
v_isShared_3556_ = v_isSharedCheck_3576_;
goto v_resetjp_3554_;
}
else
{
lean_inc(v_recvIdx_3552_);
lean_inc(v_sendIdx_3551_);
lean_inc(v_bufCount_3550_);
lean_inc(v_buf_3549_);
lean_inc(v_capacity_3548_);
lean_inc(v_consumers_3547_);
lean_inc(v_producers_3546_);
lean_dec(v___x_3545_);
v___x_3555_ = lean_box(0);
v_isShared_3556_ = v_isSharedCheck_3576_;
goto v_resetjp_3554_;
}
v_resetjp_3554_:
{
lean_object* v___x_3557_; 
v___x_3557_ = l_Std_Queue_dequeue_x3f___redArg(v_consumers_3547_);
if (!lean_is_scalar(v___x_3557_))
{
lean_object* v_val_3560_; lean_object* v___x_3562_; uint8_t v_isShared_3563_; uint8_t v_isSharedCheck_3575_; 
v_val_3560_ = lean_ctor_get(v___x_3557_, 0);
v_isSharedCheck_3575_ = !lean_is_exclusive(v___x_3557_);
if (v_isSharedCheck_3575_ == 0)
{
v___x_3562_ = v___x_3557_;
v_isShared_3563_ = v_isSharedCheck_3575_;
goto v_resetjp_3561_;
}
else
{
lean_inc(v_val_3560_);
lean_dec(v___x_3557_);
v___x_3562_ = lean_box(0);
v_isShared_3563_ = v_isSharedCheck_3575_;
goto v_resetjp_3561_;
}
v_resetjp_3561_:
{
lean_object* v_fst_3564_; lean_object* v_snd_3565_; lean_object* v___x_3566_; lean_object* v___x_3568_; 
v_fst_3564_ = lean_ctor_get(v_val_3560_, 0);
lean_inc(v_fst_3564_);
v_snd_3565_ = lean_ctor_get(v_val_3560_, 1);
lean_inc(v_snd_3565_);
lean_dec(v_val_3560_);
v___x_3566_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_Consumer_resolve___redArg(v_fst_3564_, v_____do__lift_3542_);
lean_dec(v_fst_3564_);
if (v_isShared_3556_ == 0)
{
lean_ctor_set(v___x_3555_, 1, v_snd_3565_);
v___x_3568_ = v___x_3555_;
goto v_reusejp_3567_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v_producers_3546_);
lean_ctor_set(v_reuseFailAlloc_3574_, 1, v_snd_3565_);
lean_ctor_set(v_reuseFailAlloc_3574_, 2, v_capacity_3548_);
lean_ctor_set(v_reuseFailAlloc_3574_, 3, v_buf_3549_);
lean_ctor_set(v_reuseFailAlloc_3574_, 4, v_bufCount_3550_);
lean_ctor_set(v_reuseFailAlloc_3574_, 5, v_sendIdx_3551_);
lean_ctor_set(v_reuseFailAlloc_3574_, 6, v_recvIdx_3552_);
lean_ctor_set_uint8(v_reuseFailAlloc_3574_, sizeof(void*)*7, v_closed_3553_);
v___x_3568_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3567_;
}
v_reusejp_3567_:
{
lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3572_; 
v___x_3569_ = lean_box(0);
v___x_3570_ = lean_st_ref_swap(v___y_3543_, v___x_3568_);
lean_dec(v___x_3570_);
if (v_isShared_3563_ == 0)
{
lean_ctor_set_tag(v___x_3562_, 0);
lean_ctor_set(v___x_3562_, 0, v___x_3569_);
v___x_3572_ = v___x_3562_;
goto v_reusejp_3571_;
}
else
{
lean_object* v_reuseFailAlloc_3573_; 
v_reuseFailAlloc_3573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3573_, 0, v___x_3569_);
v___x_3572_ = v_reuseFailAlloc_3573_;
goto v_reusejp_3571_;
}
v_reusejp_3571_:
{
return v___x_3572_;
}
}
}
}
else
{
lean_object* v___x_3558_; lean_object* v___x_3559_; 
lean_del_object(v___x_3555_);
lean_dec(v_recvIdx_3552_);
lean_dec(v_sendIdx_3551_);
lean_dec(v_bufCount_3550_);
lean_dec_ref(v_buf_3549_);
lean_dec(v_capacity_3548_);
lean_dec_ref(v_producers_3546_);
v___x_3558_ = lean_box(0);
v___x_3559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3559_, 0, v___x_3558_);
return v___x_3559_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2___boxed(lean_object* v_____do__lift_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_){
_start:
{
uint8_t v_____do__lift_3251__boxed_3580_; lean_object* v_res_3581_; 
v_____do__lift_3251__boxed_3580_ = lean_unbox(v_____do__lift_3577_);
v_res_3581_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2(v_____do__lift_3251__boxed_3580_, v___y_3578_);
lean_dec(v___y_3578_);
return v_res_3581_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3(lean_object* v_waiter_3582_, lean_object* v___f_3583_, uint8_t v_____do__lift_3584_, lean_object* v___y_3585_){
_start:
{
if (v_____do__lift_3584_ == 0)
{
lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v_producers_3589_; lean_object* v_consumers_3590_; lean_object* v_capacity_3591_; lean_object* v_buf_3592_; lean_object* v_bufCount_3593_; lean_object* v_sendIdx_3594_; lean_object* v_recvIdx_3595_; uint8_t v_closed_3596_; lean_object* v___x_3598_; uint8_t v_isShared_3599_; uint8_t v_isSharedCheck_3610_; 
v___x_3587_ = lean_io_promise_new();
v___x_3588_ = lean_st_ref_take(v___y_3585_);
v_producers_3589_ = lean_ctor_get(v___x_3588_, 0);
v_consumers_3590_ = lean_ctor_get(v___x_3588_, 1);
v_capacity_3591_ = lean_ctor_get(v___x_3588_, 2);
v_buf_3592_ = lean_ctor_get(v___x_3588_, 3);
v_bufCount_3593_ = lean_ctor_get(v___x_3588_, 4);
v_sendIdx_3594_ = lean_ctor_get(v___x_3588_, 5);
v_recvIdx_3595_ = lean_ctor_get(v___x_3588_, 6);
v_closed_3596_ = lean_ctor_get_uint8(v___x_3588_, sizeof(void*)*7);
v_isSharedCheck_3610_ = !lean_is_exclusive(v___x_3588_);
if (v_isSharedCheck_3610_ == 0)
{
v___x_3598_ = v___x_3588_;
v_isShared_3599_ = v_isSharedCheck_3610_;
goto v_resetjp_3597_;
}
else
{
lean_inc(v_recvIdx_3595_);
lean_inc(v_sendIdx_3594_);
lean_inc(v_bufCount_3593_);
lean_inc(v_buf_3592_);
lean_inc(v_capacity_3591_);
lean_inc(v_consumers_3590_);
lean_inc(v_producers_3589_);
lean_dec(v___x_3588_);
v___x_3598_ = lean_box(0);
v_isShared_3599_ = v_isSharedCheck_3610_;
goto v_resetjp_3597_;
}
v_resetjp_3597_:
{
lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3604_; 
v___x_3600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3600_, 0, v_waiter_3582_);
lean_inc(v___x_3587_);
v___x_3601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3601_, 0, v___x_3587_);
lean_ctor_set(v___x_3601_, 1, v___x_3600_);
v___x_3602_ = l_Std_Queue_enqueue___redArg(v___x_3601_, v_consumers_3590_);
if (v_isShared_3599_ == 0)
{
lean_ctor_set(v___x_3598_, 1, v___x_3602_);
v___x_3604_ = v___x_3598_;
goto v_reusejp_3603_;
}
else
{
lean_object* v_reuseFailAlloc_3609_; 
v_reuseFailAlloc_3609_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_3609_, 0, v_producers_3589_);
lean_ctor_set(v_reuseFailAlloc_3609_, 1, v___x_3602_);
lean_ctor_set(v_reuseFailAlloc_3609_, 2, v_capacity_3591_);
lean_ctor_set(v_reuseFailAlloc_3609_, 3, v_buf_3592_);
lean_ctor_set(v_reuseFailAlloc_3609_, 4, v_bufCount_3593_);
lean_ctor_set(v_reuseFailAlloc_3609_, 5, v_sendIdx_3594_);
lean_ctor_set(v_reuseFailAlloc_3609_, 6, v_recvIdx_3595_);
lean_ctor_set_uint8(v_reuseFailAlloc_3609_, sizeof(void*)*7, v_closed_3596_);
v___x_3604_ = v_reuseFailAlloc_3609_;
goto v_reusejp_3603_;
}
v_reusejp_3603_:
{
lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; 
v___x_3605_ = lean_st_ref_put(v___y_3585_, v___x_3604_);
v___x_3606_ = lean_io_promise_result_opt(v___x_3587_);
lean_dec(v___x_3587_);
v___x_3607_ = lean_unsigned_to_nat(0u);
v___x_3608_ = l_EIO_chainTask___redArg(v___x_3606_, v___f_3583_, v___x_3607_, v_____do__lift_3584_);
return v___x_3608_;
}
}
}
else
{
lean_object* v___x_3611_; lean_object* v_lose_3612_; lean_object* v___x_3613_; 
lean_dec_ref(v___f_3583_);
v___x_3611_ = lean_box(v_____do__lift_3584_);
v_lose_3612_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v_lose_3612_, 0, v___x_3611_);
v___x_3613_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__2___redArg(v_waiter_3582_, v_lose_3612_, v___y_3585_);
lean_dec_ref(v_waiter_3582_);
return v___x_3613_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3___boxed(lean_object* v_waiter_3614_, lean_object* v___f_3615_, lean_object* v_____do__lift_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_){
_start:
{
uint8_t v_____do__lift_3309__boxed_3619_; lean_object* v_res_3620_; 
v_____do__lift_3309__boxed_3619_ = lean_unbox(v_____do__lift_3616_);
v_res_3620_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3(v_waiter_3614_, v___f_3615_, v_____do__lift_3309__boxed_3619_, v___y_3617_);
lean_dec(v___y_3617_);
return v_res_3620_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4(lean_object* v___f_3621_, lean_object* v___y_3622_){
_start:
{
lean_object* v___x_3624_; lean_object* v_bufCount_3625_; uint8_t v_closed_3626_; lean_object* v___x_3627_; uint8_t v___x_3628_; 
v___x_3624_ = lean_st_ref_get(v___y_3622_);
v_bufCount_3625_ = lean_ctor_get(v___x_3624_, 4);
lean_inc(v_bufCount_3625_);
v_closed_3626_ = lean_ctor_get_uint8(v___x_3624_, sizeof(void*)*7);
lean_dec(v___x_3624_);
v___x_3627_ = lean_unsigned_to_nat(0u);
v___x_3628_ = lean_nat_dec_eq(v_bufCount_3625_, v___x_3627_);
lean_dec(v_bufCount_3625_);
if (v___x_3628_ == 0)
{
uint8_t v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; 
v___x_3629_ = 1;
v___x_3630_ = lean_box(v___x_3629_);
lean_inc(v___y_3622_);
v___x_3631_ = lean_apply_3(v___f_3621_, v___x_3630_, v___y_3622_, lean_box(0));
return v___x_3631_;
}
else
{
lean_object* v___x_3632_; lean_object* v___x_3633_; 
v___x_3632_ = lean_box(v_closed_3626_);
lean_inc(v___y_3622_);
v___x_3633_ = lean_apply_3(v___f_3621_, v___x_3632_, v___y_3622_, lean_box(0));
return v___x_3633_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4___boxed(lean_object* v___f_3634_, lean_object* v___y_3635_, lean_object* v___y_3636_){
_start:
{
lean_object* v_res_3637_; 
v_res_3637_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4(v___f_3634_, v___y_3635_);
lean_dec(v___y_3635_);
return v_res_3637_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1(lean_object* v_waiter_3640_, lean_object* v_ch_3641_, lean_object* v_x_3642_){
_start:
{
if (!lean_is_scalar(v_x_3642_))
{
lean_object* v_val_3646_; uint8_t v___x_3647_; 
v_val_3646_ = lean_ctor_get(v_x_3642_, 0);
v___x_3647_ = lean_unbox(v_val_3646_);
if (v___x_3647_ == 0)
{
lean_object* v___f_3648_; lean_object* v___x_3649_; 
lean_dec_ref(v_ch_3641_);
v___f_3648_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___closed__0));
v___x_3649_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__1___redArg(v_waiter_3640_, v___f_3648_);
lean_dec_ref(v_waiter_3640_);
return v___x_3649_;
}
else
{
lean_object* v___x_3650_; 
v___x_3650_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(v_ch_3641_, v_waiter_3640_);
return v___x_3650_;
}
}
else
{
lean_object* v___x_3644_; lean_object* v___x_3645_; 
lean_dec_ref(v_ch_3641_);
lean_dec_ref(v_waiter_3640_);
v___x_3644_ = lean_box(0);
v___x_3645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3645_, 0, v___x_3644_);
return v___x_3645_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___boxed(lean_object* v_waiter_3651_, lean_object* v_ch_3652_, lean_object* v_x_3653_, lean_object* v___y_3654_){
_start:
{
lean_object* v_res_3655_; 
v_res_3655_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1(v_waiter_3651_, v_ch_3652_, v_x_3653_);
lean_dec(v_x_3653_);
return v_res_3655_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(lean_object* v_ch_3656_, lean_object* v_waiter_3657_){
_start:
{
lean_object* v___f_3659_; lean_object* v___f_3660_; lean_object* v___f_3661_; lean_object* v___x_3662_; 
lean_inc_ref(v_ch_3656_);
lean_inc_ref(v_waiter_3657_);
v___f_3659_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_3659_, 0, v_waiter_3657_);
lean_closure_set(v___f_3659_, 1, v_ch_3656_);
v___f_3660_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__3___boxed), 5, 2);
lean_closure_set(v___f_3660_, 0, v_waiter_3657_);
lean_closure_set(v___f_3660_, 1, v___f_3659_);
v___f_3661_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_3661_, 0, v___f_3660_);
v___x_3662_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux_spec__3___redArg(v_ch_3656_, v___f_3661_);
return v___x_3662_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg___boxed(lean_object* v_ch_3663_, lean_object* v_waiter_3664_, lean_object* v_a_3665_){
_start:
{
lean_object* v_res_3666_; 
v_res_3666_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(v_ch_3663_, v_waiter_3664_);
return v_res_3666_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux(lean_object* v_00_u03b1_3667_, lean_object* v_ch_3668_, lean_object* v_waiter_3669_){
_start:
{
lean_object* v___x_3671_; 
v___x_3671_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(v_ch_3668_, v_waiter_3669_);
return v___x_3671_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___boxed(lean_object* v_00_u03b1_3672_, lean_object* v_ch_3673_, lean_object* v_waiter_3674_, lean_object* v_a_3675_){
_start:
{
lean_object* v_res_3676_; 
v_res_3676_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux(v_00_u03b1_3672_, v_ch_3673_, v_waiter_3674_);
return v_res_3676_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0(lean_object* v_x_3677_, lean_object* v_x_3678_){
_start:
{
if (lean_ptr_tag(v_x_3678_) == 0)
{
lean_object* v_a_3680_; lean_object* v___x_3682_; uint8_t v_isShared_3683_; uint8_t v_isSharedCheck_3688_; 
lean_dec_ref(v_x_3677_);
v_a_3680_ = lean_ctor_get(v_x_3678_, 0);
v_isSharedCheck_3688_ = !lean_is_exclusive(v_x_3678_);
if (v_isSharedCheck_3688_ == 0)
{
v___x_3682_ = v_x_3678_;
v_isShared_3683_ = v_isSharedCheck_3688_;
goto v_resetjp_3681_;
}
else
{
lean_inc(v_a_3680_);
lean_dec(v_x_3678_);
v___x_3682_ = lean_box(0);
v_isShared_3683_ = v_isSharedCheck_3688_;
goto v_resetjp_3681_;
}
v_resetjp_3681_:
{
lean_object* v___x_3685_; 
if (v_isShared_3683_ == 0)
{
v___x_3685_ = v___x_3682_;
goto v_reusejp_3684_;
}
else
{
lean_object* v_reuseFailAlloc_3687_; 
v_reuseFailAlloc_3687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3687_, 0, v_a_3680_);
v___x_3685_ = v_reuseFailAlloc_3687_;
goto v_reusejp_3684_;
}
v_reusejp_3684_:
{
lean_object* v___x_3686_; 
v___x_3686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3686_, 0, v___x_3685_);
return v___x_3686_;
}
}
}
else
{
lean_object* v___x_3689_; 
lean_dec_ref_known(v_x_3678_, 1);
v___x_3689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3689_, 0, v_x_3677_);
return v___x_3689_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0___boxed(lean_object* v_x_3690_, lean_object* v_x_3691_, lean_object* v___y_3692_){
_start:
{
lean_object* v_res_3693_; 
v_res_3693_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0(v_x_3690_, v_x_3691_);
return v_res_3693_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1(lean_object* v___x_3694_, uint8_t v___x_3695_, lean_object* v___f_3696_, lean_object* v_____r_3697_, lean_object* v_st_3698_, lean_object* v___y_3699_){
_start:
{
lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; 
v___x_3701_ = lean_st_ref_swap(v___y_3699_, v_st_3698_);
lean_dec(v___x_3701_);
v___x_3702_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
v___x_3703_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3694_, v___x_3695_, v___x_3702_, v___f_3696_);
return v___x_3703_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1___boxed(lean_object* v___x_3704_, lean_object* v___x_3705_, lean_object* v___f_3706_, lean_object* v_____r_3707_, lean_object* v_st_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_){
_start:
{
uint8_t v___x_3459__boxed_3711_; lean_object* v_res_3712_; 
v___x_3459__boxed_3711_ = lean_unbox(v___x_3705_);
v_res_3712_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1(v___x_3704_, v___x_3459__boxed_3711_, v___f_3706_, v_____r_3707_, v_st_3708_, v___y_3709_);
lean_dec(v___y_3709_);
return v_res_3712_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2(lean_object* v_snd_3713_, lean_object* v_consumers_3714_, lean_object* v_capacity_3715_, lean_object* v_buf_3716_, lean_object* v___x_3717_, lean_object* v_sendIdx_3718_, lean_object* v___y_3719_, uint8_t v_closed_3720_, lean_object* v___f_3721_, lean_object* v_a_3722_, lean_object* v_x_3723_){
_start:
{
if (lean_ptr_tag(v_x_3723_) == 0)
{
lean_object* v_a_3725_; lean_object* v___x_3727_; uint8_t v_isShared_3728_; uint8_t v_isSharedCheck_3733_; 
lean_dec_ref(v___f_3721_);
lean_dec(v___y_3719_);
lean_dec(v_sendIdx_3718_);
lean_dec(v___x_3717_);
lean_dec_ref(v_buf_3716_);
lean_dec(v_capacity_3715_);
lean_dec_ref(v_consumers_3714_);
lean_dec_ref(v_snd_3713_);
v_a_3725_ = lean_ctor_get(v_x_3723_, 0);
v_isSharedCheck_3733_ = !lean_is_exclusive(v_x_3723_);
if (v_isSharedCheck_3733_ == 0)
{
v___x_3727_ = v_x_3723_;
v_isShared_3728_ = v_isSharedCheck_3733_;
goto v_resetjp_3726_;
}
else
{
lean_inc(v_a_3725_);
lean_dec(v_x_3723_);
v___x_3727_ = lean_box(0);
v_isShared_3728_ = v_isSharedCheck_3733_;
goto v_resetjp_3726_;
}
v_resetjp_3726_:
{
lean_object* v___x_3730_; 
if (v_isShared_3728_ == 0)
{
v___x_3730_ = v___x_3727_;
goto v_reusejp_3729_;
}
else
{
lean_object* v_reuseFailAlloc_3732_; 
v_reuseFailAlloc_3732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3732_, 0, v_a_3725_);
v___x_3730_ = v_reuseFailAlloc_3732_;
goto v_reusejp_3729_;
}
v_reusejp_3729_:
{
lean_object* v___x_3731_; 
v___x_3731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3731_, 0, v___x_3730_);
return v___x_3731_;
}
}
}
else
{
lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; 
lean_dec_ref_known(v_x_3723_, 1);
v___x_3734_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3734_, 0, v_snd_3713_);
lean_ctor_set(v___x_3734_, 1, v_consumers_3714_);
lean_ctor_set(v___x_3734_, 2, v_capacity_3715_);
lean_ctor_set(v___x_3734_, 3, v_buf_3716_);
lean_ctor_set(v___x_3734_, 4, v___x_3717_);
lean_ctor_set(v___x_3734_, 5, v_sendIdx_3718_);
lean_ctor_set(v___x_3734_, 6, v___y_3719_);
lean_ctor_set_uint8(v___x_3734_, sizeof(void*)*7, v_closed_3720_);
v___x_3735_ = lean_box(0);
lean_inc(v_a_3722_);
v___x_3736_ = lean_apply_4(v___f_3721_, v___x_3735_, v___x_3734_, v_a_3722_, lean_box(0));
return v___x_3736_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2___boxed(lean_object* v_snd_3737_, lean_object* v_consumers_3738_, lean_object* v_capacity_3739_, lean_object* v_buf_3740_, lean_object* v___x_3741_, lean_object* v_sendIdx_3742_, lean_object* v___y_3743_, lean_object* v_closed_3744_, lean_object* v___f_3745_, lean_object* v_a_3746_, lean_object* v_x_3747_, lean_object* v___y_3748_){
_start:
{
uint8_t v_closed_boxed_3749_; lean_object* v_res_3750_; 
v_closed_boxed_3749_ = lean_unbox(v_closed_3744_);
v_res_3750_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2(v_snd_3737_, v_consumers_3738_, v_capacity_3739_, v_buf_3740_, v___x_3741_, v_sendIdx_3742_, v___y_3743_, v_closed_boxed_3749_, v___f_3745_, v_a_3746_, v_x_3747_);
lean_dec(v_a_3746_);
return v_res_3750_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3(lean_object* v___x_3751_, uint8_t v___x_3752_, lean_object* v_bufCount_3753_, lean_object* v_producers_3754_, lean_object* v_consumers_3755_, lean_object* v_capacity_3756_, lean_object* v_buf_3757_, lean_object* v_sendIdx_3758_, uint8_t v_closed_3759_, lean_object* v_a_3760_, uint8_t v___x_3761_, lean_object* v_recvIdx_3762_, lean_object* v_x_3763_){
_start:
{
if (lean_ptr_tag(v_x_3763_) == 0)
{
lean_object* v___x_3765_; 
lean_dec(v_sendIdx_3758_);
lean_dec_ref(v_buf_3757_);
lean_dec(v_capacity_3756_);
lean_dec_ref(v_consumers_3755_);
lean_dec_ref(v_producers_3754_);
lean_dec(v___x_3751_);
v___x_3765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3765_, 0, v_x_3763_);
return v___x_3765_;
}
else
{
lean_object* v___f_3766_; lean_object* v___x_3767_; lean_object* v___f_3768_; lean_object* v___y_3770_; lean_object* v___x_3793_; lean_object* v___x_3794_; uint8_t v___x_3795_; 
v___f_3766_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3766_, 0, v_x_3763_);
v___x_3767_ = lean_box(v___x_3752_);
lean_inc_ref(v___f_3766_);
lean_inc(v___x_3751_);
v___f_3768_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1___boxed), 7, 3);
lean_closure_set(v___f_3768_, 0, v___x_3751_);
lean_closure_set(v___f_3768_, 1, v___x_3767_);
lean_closure_set(v___f_3768_, 2, v___f_3766_);
v___x_3793_ = lean_unsigned_to_nat(1u);
v___x_3794_ = lean_nat_add(v_recvIdx_3762_, v___x_3793_);
v___x_3795_ = lean_nat_dec_eq(v___x_3794_, v_capacity_3756_);
if (v___x_3795_ == 0)
{
v___y_3770_ = v___x_3794_;
goto v___jp_3769_;
}
else
{
lean_dec(v___x_3794_);
lean_inc(v___x_3751_);
v___y_3770_ = v___x_3751_;
goto v___jp_3769_;
}
v___jp_3769_:
{
lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; 
v___x_3771_ = lean_unsigned_to_nat(1u);
v___x_3772_ = lean_nat_sub(v_bufCount_3753_, v___x_3771_);
lean_inc(v___y_3770_);
lean_inc(v_sendIdx_3758_);
lean_inc(v___x_3772_);
lean_inc_ref(v_buf_3757_);
lean_inc(v_capacity_3756_);
lean_inc_ref(v_consumers_3755_);
lean_inc_ref(v_producers_3754_);
v___x_3773_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3773_, 0, v_producers_3754_);
lean_ctor_set(v___x_3773_, 1, v_consumers_3755_);
lean_ctor_set(v___x_3773_, 2, v_capacity_3756_);
lean_ctor_set(v___x_3773_, 3, v_buf_3757_);
lean_ctor_set(v___x_3773_, 4, v___x_3772_);
lean_ctor_set(v___x_3773_, 5, v_sendIdx_3758_);
lean_ctor_set(v___x_3773_, 6, v___y_3770_);
lean_ctor_set_uint8(v___x_3773_, sizeof(void*)*7, v_closed_3759_);
v___x_3774_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3754_);
if (!lean_is_scalar(v___x_3774_))
{
lean_object* v_val_3777_; lean_object* v___x_3779_; uint8_t v_isShared_3780_; uint8_t v_isSharedCheck_3792_; 
lean_dec_ref_known(v___x_3773_, 7);
lean_dec_ref(v___f_3766_);
v_val_3777_ = lean_ctor_get(v___x_3774_, 0);
v_isSharedCheck_3792_ = !lean_is_exclusive(v___x_3774_);
if (v_isSharedCheck_3792_ == 0)
{
v___x_3779_ = v___x_3774_;
v_isShared_3780_ = v_isSharedCheck_3792_;
goto v_resetjp_3778_;
}
else
{
lean_inc(v_val_3777_);
lean_dec(v___x_3774_);
v___x_3779_ = lean_box(0);
v_isShared_3780_ = v_isSharedCheck_3792_;
goto v_resetjp_3778_;
}
v_resetjp_3778_:
{
lean_object* v_fst_3781_; lean_object* v_snd_3782_; lean_object* v___x_3783_; lean_object* v___f_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3788_; 
v_fst_3781_ = lean_ctor_get(v_val_3777_, 0);
lean_inc(v_fst_3781_);
v_snd_3782_ = lean_ctor_get(v_val_3777_, 1);
lean_inc(v_snd_3782_);
lean_dec(v_val_3777_);
v___x_3783_ = lean_box(v_closed_3759_);
lean_inc(v_a_3760_);
v___f_3784_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__2___boxed), 12, 10);
lean_closure_set(v___f_3784_, 0, v_snd_3782_);
lean_closure_set(v___f_3784_, 1, v_consumers_3755_);
lean_closure_set(v___f_3784_, 2, v_capacity_3756_);
lean_closure_set(v___f_3784_, 3, v_buf_3757_);
lean_closure_set(v___f_3784_, 4, v___x_3772_);
lean_closure_set(v___f_3784_, 5, v_sendIdx_3758_);
lean_closure_set(v___f_3784_, 6, v___y_3770_);
lean_closure_set(v___f_3784_, 7, v___x_3783_);
lean_closure_set(v___f_3784_, 8, v___f_3768_);
lean_closure_set(v___f_3784_, 9, v_a_3760_);
v___x_3785_ = lean_box(v___x_3761_);
v___x_3786_ = lean_io_promise_resolve(v___x_3785_, v_fst_3781_);
lean_dec(v_fst_3781_);
if (v_isShared_3780_ == 0)
{
lean_ctor_set(v___x_3779_, 0, v___x_3786_);
v___x_3788_ = v___x_3779_;
goto v_reusejp_3787_;
}
else
{
lean_object* v_reuseFailAlloc_3791_; 
v_reuseFailAlloc_3791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3791_, 0, v___x_3786_);
v___x_3788_ = v_reuseFailAlloc_3791_;
goto v_reusejp_3787_;
}
v_reusejp_3787_:
{
lean_object* v___x_3789_; lean_object* v___x_3790_; 
v___x_3789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3789_, 0, v___x_3788_);
v___x_3790_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3751_, v___x_3752_, v___x_3789_, v___f_3784_);
return v___x_3790_;
}
}
}
else
{
lean_object* v___x_3775_; lean_object* v___x_3776_; 
lean_dec(v___x_3772_);
lean_dec(v___y_3770_);
lean_dec_ref(v___f_3768_);
lean_dec(v_sendIdx_3758_);
lean_dec_ref(v_buf_3757_);
lean_dec(v_capacity_3756_);
lean_dec_ref(v_consumers_3755_);
v___x_3775_ = lean_box(0);
v___x_3776_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__1(v___x_3751_, v___x_3752_, v___f_3766_, v___x_3775_, v___x_3773_, v_a_3760_);
return v___x_3776_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3___boxed(lean_object* v___x_3796_, lean_object* v___x_3797_, lean_object* v_bufCount_3798_, lean_object* v_producers_3799_, lean_object* v_consumers_3800_, lean_object* v_capacity_3801_, lean_object* v_buf_3802_, lean_object* v_sendIdx_3803_, lean_object* v_closed_3804_, lean_object* v_a_3805_, lean_object* v___x_3806_, lean_object* v_recvIdx_3807_, lean_object* v_x_3808_, lean_object* v___y_3809_){
_start:
{
uint8_t v___x_3528__boxed_3810_; uint8_t v_closed_boxed_3811_; uint8_t v___x_3529__boxed_3812_; lean_object* v_res_3813_; 
v___x_3528__boxed_3810_ = lean_unbox(v___x_3797_);
v_closed_boxed_3811_ = lean_unbox(v_closed_3804_);
v___x_3529__boxed_3812_ = lean_unbox(v___x_3806_);
v_res_3813_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3(v___x_3796_, v___x_3528__boxed_3810_, v_bufCount_3798_, v_producers_3799_, v_consumers_3800_, v_capacity_3801_, v_buf_3802_, v_sendIdx_3803_, v_closed_boxed_3811_, v_a_3805_, v___x_3529__boxed_3812_, v_recvIdx_3807_, v_x_3808_);
lean_dec(v_recvIdx_3807_);
lean_dec(v_a_3805_);
lean_dec(v_bufCount_3798_);
return v_res_3813_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4(lean_object* v_a_3814_, lean_object* v_x_3815_){
_start:
{
if (lean_ptr_tag(v_x_3815_) == 0)
{
lean_object* v_a_3817_; lean_object* v___x_3819_; uint8_t v_isShared_3820_; uint8_t v_isSharedCheck_3825_; 
v_a_3817_ = lean_ctor_get(v_x_3815_, 0);
v_isSharedCheck_3825_ = !lean_is_exclusive(v_x_3815_);
if (v_isSharedCheck_3825_ == 0)
{
v___x_3819_ = v_x_3815_;
v_isShared_3820_ = v_isSharedCheck_3825_;
goto v_resetjp_3818_;
}
else
{
lean_inc(v_a_3817_);
lean_dec(v_x_3815_);
v___x_3819_ = lean_box(0);
v_isShared_3820_ = v_isSharedCheck_3825_;
goto v_resetjp_3818_;
}
v_resetjp_3818_:
{
lean_object* v___x_3822_; 
if (v_isShared_3820_ == 0)
{
v___x_3822_ = v___x_3819_;
goto v_reusejp_3821_;
}
else
{
lean_object* v_reuseFailAlloc_3824_; 
v_reuseFailAlloc_3824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3824_, 0, v_a_3817_);
v___x_3822_ = v_reuseFailAlloc_3824_;
goto v_reusejp_3821_;
}
v_reusejp_3821_:
{
lean_object* v___x_3823_; 
v___x_3823_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3823_, 0, v___x_3822_);
return v___x_3823_;
}
}
}
else
{
lean_object* v_a_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3854_; 
v_a_3826_ = lean_ctor_get(v_x_3815_, 0);
v_isSharedCheck_3854_ = !lean_is_exclusive(v_x_3815_);
if (v_isSharedCheck_3854_ == 0)
{
v___x_3828_ = v_x_3815_;
v_isShared_3829_ = v_isSharedCheck_3854_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_a_3826_);
lean_dec(v_x_3815_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3854_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
lean_object* v_producers_3830_; lean_object* v_consumers_3831_; lean_object* v_capacity_3832_; lean_object* v_buf_3833_; lean_object* v_bufCount_3834_; lean_object* v_sendIdx_3835_; lean_object* v_recvIdx_3836_; uint8_t v_closed_3837_; lean_object* v___x_3838_; uint8_t v___x_3839_; 
v_producers_3830_ = lean_ctor_get(v_a_3826_, 0);
lean_inc_ref(v_producers_3830_);
v_consumers_3831_ = lean_ctor_get(v_a_3826_, 1);
lean_inc_ref(v_consumers_3831_);
v_capacity_3832_ = lean_ctor_get(v_a_3826_, 2);
lean_inc(v_capacity_3832_);
v_buf_3833_ = lean_ctor_get(v_a_3826_, 3);
lean_inc_ref(v_buf_3833_);
v_bufCount_3834_ = lean_ctor_get(v_a_3826_, 4);
lean_inc(v_bufCount_3834_);
v_sendIdx_3835_ = lean_ctor_get(v_a_3826_, 5);
lean_inc(v_sendIdx_3835_);
v_recvIdx_3836_ = lean_ctor_get(v_a_3826_, 6);
lean_inc(v_recvIdx_3836_);
v_closed_3837_ = lean_ctor_get_uint8(v_a_3826_, sizeof(void*)*7);
lean_dec(v_a_3826_);
v___x_3838_ = lean_unsigned_to_nat(0u);
v___x_3839_ = lean_nat_dec_eq(v_bufCount_3834_, v___x_3838_);
if (v___x_3839_ == 0)
{
uint8_t v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___f_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3849_; 
v___x_3840_ = 1;
v___x_3841_ = lean_box(v___x_3839_);
v___x_3842_ = lean_box(v_closed_3837_);
v___x_3843_ = lean_box(v___x_3840_);
lean_inc(v_recvIdx_3836_);
lean_inc(v_a_3814_);
lean_inc_ref(v_buf_3833_);
v___f_3844_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__3___boxed), 14, 12);
lean_closure_set(v___f_3844_, 0, v___x_3838_);
lean_closure_set(v___f_3844_, 1, v___x_3841_);
lean_closure_set(v___f_3844_, 2, v_bufCount_3834_);
lean_closure_set(v___f_3844_, 3, v_producers_3830_);
lean_closure_set(v___f_3844_, 4, v_consumers_3831_);
lean_closure_set(v___f_3844_, 5, v_capacity_3832_);
lean_closure_set(v___f_3844_, 6, v_buf_3833_);
lean_closure_set(v___f_3844_, 7, v_sendIdx_3835_);
lean_closure_set(v___f_3844_, 8, v___x_3842_);
lean_closure_set(v___f_3844_, 9, v_a_3814_);
lean_closure_set(v___f_3844_, 10, v___x_3843_);
lean_closure_set(v___f_3844_, 11, v_recvIdx_3836_);
v___x_3845_ = lean_array_fget(v_buf_3833_, v_recvIdx_3836_);
lean_dec(v_recvIdx_3836_);
lean_dec_ref(v_buf_3833_);
v___x_3846_ = lean_box(0);
v___x_3847_ = lean_st_ref_swap(v___x_3845_, v___x_3846_);
lean_dec(v___x_3845_);
if (v_isShared_3829_ == 0)
{
lean_ctor_set(v___x_3828_, 0, v___x_3847_);
v___x_3849_ = v___x_3828_;
goto v_reusejp_3848_;
}
else
{
lean_object* v_reuseFailAlloc_3852_; 
v_reuseFailAlloc_3852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3852_, 0, v___x_3847_);
v___x_3849_ = v_reuseFailAlloc_3852_;
goto v_reusejp_3848_;
}
v_reusejp_3848_:
{
lean_object* v___x_3850_; lean_object* v___x_3851_; 
v___x_3850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3850_, 0, v___x_3849_);
v___x_3851_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3838_, v___x_3839_, v___x_3850_, v___f_3844_);
return v___x_3851_;
}
}
else
{
lean_object* v___x_3853_; 
lean_dec(v_recvIdx_3836_);
lean_dec(v_sendIdx_3835_);
lean_dec(v_bufCount_3834_);
lean_dec_ref(v_buf_3833_);
lean_dec(v_capacity_3832_);
lean_dec_ref(v_consumers_3831_);
lean_dec_ref(v_producers_3830_);
lean_del_object(v___x_3828_);
v___x_3853_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__1));
return v___x_3853_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4___boxed(lean_object* v_a_3855_, lean_object* v_x_3856_, lean_object* v___y_3857_){
_start:
{
lean_object* v_res_3858_; 
v_res_3858_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4(v_a_3855_, v_x_3856_);
lean_dec(v_a_3855_);
return v_res_3858_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg(lean_object* v_a_3859_){
_start:
{
lean_object* v___f_3861_; lean_object* v___x_3862_; uint8_t v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; 
lean_inc(v_a_3859_);
v___f_3861_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___lam__4___boxed), 3, 1);
lean_closure_set(v___f_3861_, 0, v_a_3859_);
v___x_3862_ = lean_unsigned_to_nat(0u);
v___x_3863_ = 0;
v___x_3864_ = lean_st_ref_get(v_a_3859_);
v___x_3865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3865_, 0, v___x_3864_);
v___x_3866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3866_, 0, v___x_3865_);
v___x_3867_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3862_, v___x_3863_, v___x_3866_, v___f_3861_);
return v___x_3867_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg___boxed(lean_object* v_a_3868_, lean_object* v___y_3869_){
_start:
{
lean_object* v_res_3870_; 
v_res_3870_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg(v_a_3868_);
lean_dec(v_a_3868_);
return v_res_3870_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0(lean_object* v_00_u03b1_3871_, lean_object* v_a_3872_){
_start:
{
lean_object* v___x_3874_; 
v___x_3874_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg(v_a_3872_);
return v___x_3874_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_3875_, lean_object* v_a_3876_, lean_object* v___y_3877_){
_start:
{
lean_object* v_res_3878_; 
v_res_3878_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0(v_00_u03b1_3875_, v_a_3876_);
lean_dec(v_a_3876_);
return v_res_3878_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1(lean_object* v_ch_3879_, lean_object* v_x_3880_){
_start:
{
lean_object* v_val_3883_; lean_object* v___x_3885_; 
v___x_3885_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_registerAux___redArg(v_ch_3879_, v_x_3880_);
if (lean_ptr_tag(v___x_3885_) == 0)
{
lean_object* v_a_3886_; lean_object* v___x_3888_; uint8_t v_isShared_3889_; uint8_t v_isSharedCheck_3893_; 
v_a_3886_ = lean_ctor_get(v___x_3885_, 0);
v_isSharedCheck_3893_ = !lean_is_exclusive(v___x_3885_);
if (v_isSharedCheck_3893_ == 0)
{
v___x_3888_ = v___x_3885_;
v_isShared_3889_ = v_isSharedCheck_3893_;
goto v_resetjp_3887_;
}
else
{
lean_inc(v_a_3886_);
lean_dec(v___x_3885_);
v___x_3888_ = lean_box(0);
v_isShared_3889_ = v_isSharedCheck_3893_;
goto v_resetjp_3887_;
}
v_resetjp_3887_:
{
lean_object* v___x_3891_; 
if (v_isShared_3889_ == 0)
{
lean_ctor_set_tag(v___x_3888_, 1);
v___x_3891_ = v___x_3888_;
goto v_reusejp_3890_;
}
else
{
lean_object* v_reuseFailAlloc_3892_; 
v_reuseFailAlloc_3892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3892_, 0, v_a_3886_);
v___x_3891_ = v_reuseFailAlloc_3892_;
goto v_reusejp_3890_;
}
v_reusejp_3890_:
{
v_val_3883_ = v___x_3891_;
goto v___jp_3882_;
}
}
}
else
{
lean_object* v_a_3894_; lean_object* v___x_3896_; uint8_t v_isShared_3897_; uint8_t v_isSharedCheck_3901_; 
v_a_3894_ = lean_ctor_get(v___x_3885_, 0);
v_isSharedCheck_3901_ = !lean_is_exclusive(v___x_3885_);
if (v_isSharedCheck_3901_ == 0)
{
v___x_3896_ = v___x_3885_;
v_isShared_3897_ = v_isSharedCheck_3901_;
goto v_resetjp_3895_;
}
else
{
lean_inc(v_a_3894_);
lean_dec(v___x_3885_);
v___x_3896_ = lean_box(0);
v_isShared_3897_ = v_isSharedCheck_3901_;
goto v_resetjp_3895_;
}
v_resetjp_3895_:
{
lean_object* v___x_3899_; 
if (v_isShared_3897_ == 0)
{
lean_ctor_set_tag(v___x_3896_, 0);
v___x_3899_ = v___x_3896_;
goto v_reusejp_3898_;
}
else
{
lean_object* v_reuseFailAlloc_3900_; 
v_reuseFailAlloc_3900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3900_, 0, v_a_3894_);
v___x_3899_ = v_reuseFailAlloc_3900_;
goto v_reusejp_3898_;
}
v_reusejp_3898_:
{
v_val_3883_ = v___x_3899_;
goto v___jp_3882_;
}
}
}
v___jp_3882_:
{
lean_object* v___x_3884_; 
v___x_3884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3884_, 0, v_val_3883_);
return v___x_3884_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1___boxed(lean_object* v_ch_3902_, lean_object* v_x_3903_, lean_object* v___y_3904_){
_start:
{
lean_object* v_res_3905_; 
v_res_3905_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1(v_ch_3902_, v_x_3903_);
return v_res_3905_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0(lean_object* v___y_3906_, lean_object* v___f_3907_, lean_object* v_x_3908_){
_start:
{
if (lean_ptr_tag(v_x_3908_) == 0)
{
lean_object* v_a_3910_; lean_object* v___x_3912_; uint8_t v_isShared_3913_; uint8_t v_isSharedCheck_3918_; 
lean_dec_ref(v___f_3907_);
v_a_3910_ = lean_ctor_get(v_x_3908_, 0);
v_isSharedCheck_3918_ = !lean_is_exclusive(v_x_3908_);
if (v_isSharedCheck_3918_ == 0)
{
v___x_3912_ = v_x_3908_;
v_isShared_3913_ = v_isSharedCheck_3918_;
goto v_resetjp_3911_;
}
else
{
lean_inc(v_a_3910_);
lean_dec(v_x_3908_);
v___x_3912_ = lean_box(0);
v_isShared_3913_ = v_isSharedCheck_3918_;
goto v_resetjp_3911_;
}
v_resetjp_3911_:
{
lean_object* v___x_3915_; 
if (v_isShared_3913_ == 0)
{
v___x_3915_ = v___x_3912_;
goto v_reusejp_3914_;
}
else
{
lean_object* v_reuseFailAlloc_3917_; 
v_reuseFailAlloc_3917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3917_, 0, v_a_3910_);
v___x_3915_ = v_reuseFailAlloc_3917_;
goto v_reusejp_3914_;
}
v_reusejp_3914_:
{
lean_object* v___x_3916_; 
v___x_3916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3916_, 0, v___x_3915_);
return v___x_3916_;
}
}
}
else
{
lean_object* v_a_3919_; uint8_t v___x_3920_; 
v_a_3919_ = lean_ctor_get(v_x_3908_, 0);
lean_inc(v_a_3919_);
lean_dec_ref_known(v_x_3908_, 1);
v___x_3920_ = lean_unbox(v_a_3919_);
lean_dec(v_a_3919_);
if (v___x_3920_ == 0)
{
lean_object* v___x_3921_; 
lean_dec_ref(v___f_3907_);
v___x_3921_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg___lam__7___closed__1));
return v___x_3921_;
}
else
{
lean_object* v___x_3922_; uint8_t v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; 
v___x_3922_ = lean_unsigned_to_nat(0u);
v___x_3923_ = 0;
v___x_3924_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__0___redArg(v___y_3906_);
v___x_3925_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3922_, v___x_3923_, v___x_3924_, v___f_3907_);
return v___x_3925_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0___boxed(lean_object* v___y_3926_, lean_object* v___f_3927_, lean_object* v_x_3928_, lean_object* v___y_3929_){
_start:
{
lean_object* v_res_3930_; 
v_res_3930_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0(v___y_3926_, v___f_3927_, v_x_3928_);
lean_dec(v___y_3926_);
return v_res_3930_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__2(lean_object* v___x_3931_, lean_object* v_x_3932_){
_start:
{
uint8_t v___y_3935_; 
if (lean_ptr_tag(v_x_3932_) == 0)
{
lean_object* v_a_3939_; lean_object* v___x_3941_; uint8_t v_isShared_3942_; uint8_t v_isSharedCheck_3947_; 
v_a_3939_ = lean_ctor_get(v_x_3932_, 0);
v_isSharedCheck_3947_ = !lean_is_exclusive(v_x_3932_);
if (v_isSharedCheck_3947_ == 0)
{
v___x_3941_ = v_x_3932_;
v_isShared_3942_ = v_isSharedCheck_3947_;
goto v_resetjp_3940_;
}
else
{
lean_inc(v_a_3939_);
lean_dec(v_x_3932_);
v___x_3941_ = lean_box(0);
v_isShared_3942_ = v_isSharedCheck_3947_;
goto v_resetjp_3940_;
}
v_resetjp_3940_:
{
lean_object* v___x_3944_; 
if (v_isShared_3942_ == 0)
{
v___x_3944_ = v___x_3941_;
goto v_reusejp_3943_;
}
else
{
lean_object* v_reuseFailAlloc_3946_; 
v_reuseFailAlloc_3946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3946_, 0, v_a_3939_);
v___x_3944_ = v_reuseFailAlloc_3946_;
goto v_reusejp_3943_;
}
v_reusejp_3943_:
{
lean_object* v___x_3945_; 
v___x_3945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3945_, 0, v___x_3944_);
return v___x_3945_;
}
}
}
else
{
lean_object* v_a_3948_; lean_object* v_bufCount_3949_; uint8_t v_closed_3950_; uint8_t v___x_3951_; 
v_a_3948_ = lean_ctor_get(v_x_3932_, 0);
lean_inc(v_a_3948_);
lean_dec_ref_known(v_x_3932_, 1);
v_bufCount_3949_ = lean_ctor_get(v_a_3948_, 4);
lean_inc(v_bufCount_3949_);
v_closed_3950_ = lean_ctor_get_uint8(v_a_3948_, sizeof(void*)*7);
lean_dec(v_a_3948_);
v___x_3951_ = lean_nat_dec_eq(v_bufCount_3949_, v___x_3931_);
lean_dec(v_bufCount_3949_);
if (v___x_3951_ == 0)
{
uint8_t v___x_3952_; 
v___x_3952_ = 1;
v___y_3935_ = v___x_3952_;
goto v___jp_3934_;
}
else
{
v___y_3935_ = v_closed_3950_;
goto v___jp_3934_;
}
}
v___jp_3934_:
{
lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; 
v___x_3936_ = lean_box(v___y_3935_);
v___x_3937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3937_, 0, v___x_3936_);
v___x_3938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3938_, 0, v___x_3937_);
return v___x_3938_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__2___boxed(lean_object* v___x_3953_, lean_object* v_x_3954_, lean_object* v___y_3955_){
_start:
{
lean_object* v_res_3956_; 
v_res_3956_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__2(v___x_3953_, v_x_3954_);
lean_dec(v___x_3953_);
return v_res_3956_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3(lean_object* v___f_3959_, lean_object* v___y_3960_){
_start:
{
lean_object* v___f_3962_; lean_object* v___x_3963_; lean_object* v___f_3964_; uint8_t v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; 
lean_inc(v___y_3960_);
v___f_3962_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3962_, 0, v___y_3960_);
lean_closure_set(v___f_3962_, 1, v___f_3959_);
v___x_3963_ = lean_unsigned_to_nat(0u);
v___f_3964_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3___closed__0));
v___x_3965_ = 0;
v___x_3966_ = lean_st_ref_get(v___y_3960_);
v___x_3967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3967_, 0, v___x_3966_);
v___x_3968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3968_, 0, v___x_3967_);
v___x_3969_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3963_, v___x_3965_, v___x_3968_, v___f_3964_);
v___x_3970_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3963_, v___x_3965_, v___x_3969_, v___f_3962_);
return v___x_3970_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3___boxed(lean_object* v___f_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_){
_start:
{
lean_object* v_res_3974_; 
v_res_3974_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__3(v___f_3971_, v___y_3972_);
lean_dec(v___y_3972_);
return v_res_3974_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4(lean_object* v_producers_3975_, lean_object* v_capacity_3976_, lean_object* v_buf_3977_, lean_object* v_bufCount_3978_, lean_object* v_sendIdx_3979_, lean_object* v_recvIdx_3980_, uint8_t v_closed_3981_, lean_object* v___y_3982_, lean_object* v_x_3983_){
_start:
{
if (lean_ptr_tag(v_x_3983_) == 0)
{
lean_object* v_a_3985_; lean_object* v___x_3987_; uint8_t v_isShared_3988_; uint8_t v_isSharedCheck_3993_; 
lean_dec(v_recvIdx_3980_);
lean_dec(v_sendIdx_3979_);
lean_dec(v_bufCount_3978_);
lean_dec_ref(v_buf_3977_);
lean_dec(v_capacity_3976_);
lean_dec_ref(v_producers_3975_);
v_a_3985_ = lean_ctor_get(v_x_3983_, 0);
v_isSharedCheck_3993_ = !lean_is_exclusive(v_x_3983_);
if (v_isSharedCheck_3993_ == 0)
{
v___x_3987_ = v_x_3983_;
v_isShared_3988_ = v_isSharedCheck_3993_;
goto v_resetjp_3986_;
}
else
{
lean_inc(v_a_3985_);
lean_dec(v_x_3983_);
v___x_3987_ = lean_box(0);
v_isShared_3988_ = v_isSharedCheck_3993_;
goto v_resetjp_3986_;
}
v_resetjp_3986_:
{
lean_object* v___x_3990_; 
if (v_isShared_3988_ == 0)
{
v___x_3990_ = v___x_3987_;
goto v_reusejp_3989_;
}
else
{
lean_object* v_reuseFailAlloc_3992_; 
v_reuseFailAlloc_3992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3992_, 0, v_a_3985_);
v___x_3990_ = v_reuseFailAlloc_3992_;
goto v_reusejp_3989_;
}
v_reusejp_3989_:
{
lean_object* v___x_3991_; 
v___x_3991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3991_, 0, v___x_3990_);
return v___x_3991_;
}
}
}
else
{
lean_object* v_a_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; 
v_a_3994_ = lean_ctor_get(v_x_3983_, 0);
lean_inc(v_a_3994_);
lean_dec_ref_known(v_x_3983_, 1);
v___x_3995_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_3995_, 0, v_producers_3975_);
lean_ctor_set(v___x_3995_, 1, v_a_3994_);
lean_ctor_set(v___x_3995_, 2, v_capacity_3976_);
lean_ctor_set(v___x_3995_, 3, v_buf_3977_);
lean_ctor_set(v___x_3995_, 4, v_bufCount_3978_);
lean_ctor_set(v___x_3995_, 5, v_sendIdx_3979_);
lean_ctor_set(v___x_3995_, 6, v_recvIdx_3980_);
lean_ctor_set_uint8(v___x_3995_, sizeof(void*)*7, v_closed_3981_);
v___x_3996_ = lean_st_ref_swap(v___y_3982_, v___x_3995_);
lean_dec(v___x_3996_);
v___x_3997_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_3997_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4___boxed(lean_object* v_producers_3998_, lean_object* v_capacity_3999_, lean_object* v_buf_4000_, lean_object* v_bufCount_4001_, lean_object* v_sendIdx_4002_, lean_object* v_recvIdx_4003_, lean_object* v_closed_4004_, lean_object* v___y_4005_, lean_object* v_x_4006_, lean_object* v___y_4007_){
_start:
{
uint8_t v_closed_boxed_4008_; lean_object* v_res_4009_; 
v_closed_boxed_4008_ = lean_unbox(v_closed_4004_);
v_res_4009_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4(v_producers_3998_, v_capacity_3999_, v_buf_4000_, v_bufCount_4001_, v_sendIdx_4002_, v_recvIdx_4003_, v_closed_boxed_4008_, v___y_4005_, v_x_4006_);
lean_dec(v___y_4005_);
return v_res_4009_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v_tail_4010_, lean_object* v_x_4011_, lean_object* v_head_4012_, lean_object* v_x_4013_, lean_object* v___y_4014_){
_start:
{
lean_object* v_res_4015_; 
v_res_4015_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0(v_tail_4010_, v_x_4011_, v_head_4012_, v_x_4013_);
return v_res_4015_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(lean_object* v_x_4016_, lean_object* v_x_4017_){
_start:
{
if (!lean_is_scalar(v_x_4016_))
{
lean_object* v_head_4021_; lean_object* v_tail_4022_; lean_object* v_waiter_4023_; lean_object* v___f_4024_; lean_object* v___x_4025_; uint8_t v___x_4026_; 
v_head_4021_ = lean_ctor_get(v_x_4016_, 0);
lean_inc(v_head_4021_);
v_tail_4022_ = lean_ctor_get(v_x_4016_, 1);
lean_inc(v_tail_4022_);
lean_dec_ref_known(v_x_4016_, 2);
v_waiter_4023_ = lean_ctor_get(v_head_4021_, 1);
lean_inc(v_waiter_4023_);
v___f_4024_ = lean_alloc_closure((void*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4024_, 0, v_tail_4022_);
lean_closure_set(v___f_4024_, 1, v_x_4017_);
lean_closure_set(v___f_4024_, 2, v_head_4021_);
v___x_4025_ = lean_unsigned_to_nat(0u);
v___x_4026_ = 0;
if (!lean_is_scalar(v_waiter_4023_))
{
lean_object* v_val_4029_; lean_object* v___x_4031_; uint8_t v_isShared_4032_; uint8_t v_isSharedCheck_4042_; 
v_val_4029_ = lean_ctor_get(v_waiter_4023_, 0);
v_isSharedCheck_4042_ = !lean_is_exclusive(v_waiter_4023_);
if (v_isSharedCheck_4042_ == 0)
{
v___x_4031_ = v_waiter_4023_;
v_isShared_4032_ = v_isSharedCheck_4042_;
goto v_resetjp_4030_;
}
else
{
lean_inc(v_val_4029_);
lean_dec(v_waiter_4023_);
v___x_4031_ = lean_box(0);
v_isShared_4032_ = v_isSharedCheck_4042_;
goto v_resetjp_4030_;
}
v_resetjp_4030_:
{
lean_object* v_finished_4033_; lean_object* v___f_4034_; lean_object* v___x_4035_; lean_object* v___x_4037_; 
v_finished_4033_ = lean_ctor_get(v_val_4029_, 0);
lean_inc(v_finished_4033_);
lean_dec(v_val_4029_);
v___f_4034_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__2));
v___x_4035_ = lean_st_ref_get(v_finished_4033_);
lean_dec(v_finished_4033_);
if (v_isShared_4032_ == 0)
{
lean_ctor_set(v___x_4031_, 0, v___x_4035_);
v___x_4037_ = v___x_4031_;
goto v_reusejp_4036_;
}
else
{
lean_object* v_reuseFailAlloc_4041_; 
v_reuseFailAlloc_4041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4041_, 0, v___x_4035_);
v___x_4037_ = v_reuseFailAlloc_4041_;
goto v_reusejp_4036_;
}
v_reusejp_4036_:
{
lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; 
v___x_4038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4038_, 0, v___x_4037_);
v___x_4039_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4025_, v___x_4026_, v___x_4038_, v___f_4034_);
v___x_4040_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4025_, v___x_4026_, v___x_4039_, v___f_4024_);
return v___x_4040_;
}
}
}
else
{
lean_object* v___x_4027_; lean_object* v___x_4028_; 
v___x_4027_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__3_spec__3___redArg___closed__1));
v___x_4028_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4025_, v___x_4026_, v___x_4027_, v___f_4024_);
return v___x_4028_;
}
}
else
{
lean_object* v___x_4019_; lean_object* v___x_4020_; 
v___x_4019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4019_, 0, v_x_4017_);
v___x_4020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4020_, 0, v___x_4019_);
return v___x_4020_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___lam__0(lean_object* v_tail_4043_, lean_object* v_x_4044_, lean_object* v_head_4045_, lean_object* v_x_4046_){
_start:
{
if (lean_ptr_tag(v_x_4046_) == 0)
{
lean_object* v_a_4048_; lean_object* v___x_4050_; uint8_t v_isShared_4051_; uint8_t v_isSharedCheck_4056_; 
lean_dec_ref(v_head_4045_);
lean_dec(v_x_4044_);
lean_dec(v_tail_4043_);
v_a_4048_ = lean_ctor_get(v_x_4046_, 0);
v_isSharedCheck_4056_ = !lean_is_exclusive(v_x_4046_);
if (v_isSharedCheck_4056_ == 0)
{
v___x_4050_ = v_x_4046_;
v_isShared_4051_ = v_isSharedCheck_4056_;
goto v_resetjp_4049_;
}
else
{
lean_inc(v_a_4048_);
lean_dec(v_x_4046_);
v___x_4050_ = lean_box(0);
v_isShared_4051_ = v_isSharedCheck_4056_;
goto v_resetjp_4049_;
}
v_resetjp_4049_:
{
lean_object* v___x_4053_; 
if (v_isShared_4051_ == 0)
{
v___x_4053_ = v___x_4050_;
goto v_reusejp_4052_;
}
else
{
lean_object* v_reuseFailAlloc_4055_; 
v_reuseFailAlloc_4055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4055_, 0, v_a_4048_);
v___x_4053_ = v_reuseFailAlloc_4055_;
goto v_reusejp_4052_;
}
v_reusejp_4052_:
{
lean_object* v___x_4054_; 
v___x_4054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4054_, 0, v___x_4053_);
return v___x_4054_;
}
}
}
else
{
lean_object* v_a_4057_; uint8_t v___x_4058_; 
v_a_4057_ = lean_ctor_get(v_x_4046_, 0);
lean_inc(v_a_4057_);
lean_dec_ref_known(v_x_4046_, 1);
v___x_4058_ = lean_unbox(v_a_4057_);
lean_dec(v_a_4057_);
if (v___x_4058_ == 0)
{
lean_object* v___x_4059_; 
lean_dec_ref(v_head_4045_);
v___x_4059_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_tail_4043_, v_x_4044_);
return v___x_4059_;
}
else
{
lean_object* v___x_4060_; lean_object* v___x_4061_; 
v___x_4060_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4060_, 0, v_head_4045_);
lean_ctor_set(v___x_4060_, 1, v_x_4044_);
v___x_4061_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_tail_4043_, v___x_4060_);
return v___x_4061_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg___boxed(lean_object* v_x_4062_, lean_object* v_x_4063_, lean_object* v___y_4064_){
_start:
{
lean_object* v_res_4065_; 
v_res_4065_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_x_4062_, v_x_4063_);
return v_res_4065_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__0(lean_object* v_x_4066_){
_start:
{
if (lean_ptr_tag(v_x_4066_) == 0)
{
lean_object* v___x_4068_; 
v___x_4068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4068_, 0, v_x_4066_);
return v___x_4068_;
}
else
{
lean_object* v_a_4069_; lean_object* v___x_4071_; uint8_t v_isShared_4072_; uint8_t v_isSharedCheck_4078_; 
v_a_4069_ = lean_ctor_get(v_x_4066_, 0);
v_isSharedCheck_4078_ = !lean_is_exclusive(v_x_4066_);
if (v_isSharedCheck_4078_ == 0)
{
v___x_4071_ = v_x_4066_;
v_isShared_4072_ = v_isSharedCheck_4078_;
goto v_resetjp_4070_;
}
else
{
lean_inc(v_a_4069_);
lean_dec(v_x_4066_);
v___x_4071_ = lean_box(0);
v_isShared_4072_ = v_isSharedCheck_4078_;
goto v_resetjp_4070_;
}
v_resetjp_4070_:
{
lean_object* v___x_4073_; lean_object* v___x_4075_; 
v___x_4073_ = l_List_reverse___redArg(v_a_4069_);
if (v_isShared_4072_ == 0)
{
lean_ctor_set(v___x_4071_, 0, v___x_4073_);
v___x_4075_ = v___x_4071_;
goto v_reusejp_4074_;
}
else
{
lean_object* v_reuseFailAlloc_4077_; 
v_reuseFailAlloc_4077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4077_, 0, v___x_4073_);
v___x_4075_ = v_reuseFailAlloc_4077_;
goto v_reusejp_4074_;
}
v_reusejp_4074_:
{
lean_object* v___x_4076_; 
v___x_4076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4076_, 0, v___x_4075_);
return v___x_4076_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__0___boxed(lean_object* v_x_4079_, lean_object* v___y_4080_){
_start:
{
lean_object* v_res_4081_; 
v_res_4081_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__0(v_x_4079_);
return v_res_4081_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2(lean_object* v_a_4082_, lean_object* v___x_4083_, lean_object* v_x_4084_){
_start:
{
if (lean_ptr_tag(v_x_4084_) == 0)
{
lean_object* v_a_4086_; lean_object* v___x_4088_; uint8_t v_isShared_4089_; uint8_t v_isSharedCheck_4094_; 
lean_dec(v___x_4083_);
lean_dec(v_a_4082_);
v_a_4086_ = lean_ctor_get(v_x_4084_, 0);
v_isSharedCheck_4094_ = !lean_is_exclusive(v_x_4084_);
if (v_isSharedCheck_4094_ == 0)
{
v___x_4088_ = v_x_4084_;
v_isShared_4089_ = v_isSharedCheck_4094_;
goto v_resetjp_4087_;
}
else
{
lean_inc(v_a_4086_);
lean_dec(v_x_4084_);
v___x_4088_ = lean_box(0);
v_isShared_4089_ = v_isSharedCheck_4094_;
goto v_resetjp_4087_;
}
v_resetjp_4087_:
{
lean_object* v___x_4091_; 
if (v_isShared_4089_ == 0)
{
v___x_4091_ = v___x_4088_;
goto v_reusejp_4090_;
}
else
{
lean_object* v_reuseFailAlloc_4093_; 
v_reuseFailAlloc_4093_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4093_, 0, v_a_4086_);
v___x_4091_ = v_reuseFailAlloc_4093_;
goto v_reusejp_4090_;
}
v_reusejp_4090_:
{
lean_object* v___x_4092_; 
v___x_4092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4092_, 0, v___x_4091_);
return v___x_4092_;
}
}
}
else
{
lean_object* v_a_4095_; lean_object* v___x_4097_; uint8_t v_isShared_4098_; uint8_t v_isSharedCheck_4111_; 
v_a_4095_ = lean_ctor_get(v_x_4084_, 0);
v_isSharedCheck_4111_ = !lean_is_exclusive(v_x_4084_);
if (v_isSharedCheck_4111_ == 0)
{
v___x_4097_ = v_x_4084_;
v_isShared_4098_ = v_isSharedCheck_4111_;
goto v_resetjp_4096_;
}
else
{
lean_inc(v_a_4095_);
lean_dec(v_x_4084_);
v___x_4097_ = lean_box(0);
v_isShared_4098_ = v_isSharedCheck_4111_;
goto v_resetjp_4096_;
}
v_resetjp_4096_:
{
uint8_t v___x_4099_; 
v___x_4099_ = l_List_isEmpty___redArg(v_a_4082_);
if (v___x_4099_ == 0)
{
lean_object* v___x_4100_; lean_object* v___x_4102_; 
lean_dec(v___x_4083_);
v___x_4100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4100_, 0, v_a_4095_);
lean_ctor_set(v___x_4100_, 1, v_a_4082_);
if (v_isShared_4098_ == 0)
{
lean_ctor_set(v___x_4097_, 0, v___x_4100_);
v___x_4102_ = v___x_4097_;
goto v_reusejp_4101_;
}
else
{
lean_object* v_reuseFailAlloc_4104_; 
v_reuseFailAlloc_4104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4104_, 0, v___x_4100_);
v___x_4102_ = v_reuseFailAlloc_4104_;
goto v_reusejp_4101_;
}
v_reusejp_4101_:
{
lean_object* v___x_4103_; 
v___x_4103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4103_, 0, v___x_4102_);
return v___x_4103_;
}
}
else
{
lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4108_; 
lean_dec(v_a_4082_);
v___x_4105_ = l_List_reverse___redArg(v_a_4095_);
v___x_4106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4106_, 0, v___x_4083_);
lean_ctor_set(v___x_4106_, 1, v___x_4105_);
if (v_isShared_4098_ == 0)
{
lean_ctor_set(v___x_4097_, 0, v___x_4106_);
v___x_4108_ = v___x_4097_;
goto v_reusejp_4107_;
}
else
{
lean_object* v_reuseFailAlloc_4110_; 
v_reuseFailAlloc_4110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4110_, 0, v___x_4106_);
v___x_4108_ = v_reuseFailAlloc_4110_;
goto v_reusejp_4107_;
}
v_reusejp_4107_:
{
lean_object* v___x_4109_; 
v___x_4109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4109_, 0, v___x_4108_);
return v___x_4109_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2___boxed(lean_object* v_a_4112_, lean_object* v___x_4113_, lean_object* v_x_4114_, lean_object* v___y_4115_){
_start:
{
lean_object* v_res_4116_; 
v_res_4116_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2(v_a_4112_, v___x_4113_, v_x_4114_);
return v_res_4116_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1(lean_object* v___x_4117_, lean_object* v_eList_4118_, lean_object* v___f_4119_, lean_object* v_x_4120_){
_start:
{
if (lean_ptr_tag(v_x_4120_) == 0)
{
lean_object* v_a_4122_; lean_object* v___x_4124_; uint8_t v_isShared_4125_; uint8_t v_isSharedCheck_4130_; 
lean_dec_ref(v___f_4119_);
lean_dec(v_eList_4118_);
lean_dec(v___x_4117_);
v_a_4122_ = lean_ctor_get(v_x_4120_, 0);
v_isSharedCheck_4130_ = !lean_is_exclusive(v_x_4120_);
if (v_isSharedCheck_4130_ == 0)
{
v___x_4124_ = v_x_4120_;
v_isShared_4125_ = v_isSharedCheck_4130_;
goto v_resetjp_4123_;
}
else
{
lean_inc(v_a_4122_);
lean_dec(v_x_4120_);
v___x_4124_ = lean_box(0);
v_isShared_4125_ = v_isSharedCheck_4130_;
goto v_resetjp_4123_;
}
v_resetjp_4123_:
{
lean_object* v___x_4127_; 
if (v_isShared_4125_ == 0)
{
v___x_4127_ = v___x_4124_;
goto v_reusejp_4126_;
}
else
{
lean_object* v_reuseFailAlloc_4129_; 
v_reuseFailAlloc_4129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4129_, 0, v_a_4122_);
v___x_4127_ = v_reuseFailAlloc_4129_;
goto v_reusejp_4126_;
}
v_reusejp_4126_:
{
lean_object* v___x_4128_; 
v___x_4128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4128_, 0, v___x_4127_);
return v___x_4128_;
}
}
}
else
{
lean_object* v_a_4131_; lean_object* v___f_4132_; lean_object* v___x_4133_; uint8_t v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; 
v_a_4131_ = lean_ctor_get(v_x_4120_, 0);
lean_inc(v_a_4131_);
lean_dec_ref_known(v_x_4120_, 1);
lean_inc(v___x_4117_);
v___f_4132_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4132_, 0, v_a_4131_);
lean_closure_set(v___f_4132_, 1, v___x_4117_);
v___x_4133_ = lean_unsigned_to_nat(0u);
v___x_4134_ = 0;
v___x_4135_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_eList_4118_, v___x_4117_);
v___x_4136_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4133_, v___x_4134_, v___x_4135_, v___f_4119_);
v___x_4137_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4133_, v___x_4134_, v___x_4136_, v___f_4132_);
return v___x_4137_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1___boxed(lean_object* v___x_4138_, lean_object* v_eList_4139_, lean_object* v___f_4140_, lean_object* v_x_4141_, lean_object* v___y_4142_){
_start:
{
lean_object* v_res_4143_; 
v_res_4143_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1(v___x_4138_, v_eList_4139_, v___f_4140_, v_x_4141_);
return v_res_4143_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg(lean_object* v_q_4145_, lean_object* v___y_4146_){
_start:
{
lean_object* v_eList_4148_; lean_object* v_dList_4149_; lean_object* v___f_4150_; lean_object* v___x_4151_; lean_object* v___f_4152_; lean_object* v___x_4153_; uint8_t v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; 
v_eList_4148_ = lean_ctor_get(v_q_4145_, 0);
lean_inc(v_eList_4148_);
v_dList_4149_ = lean_ctor_get(v_q_4145_, 1);
lean_inc(v_dList_4149_);
lean_dec_ref(v_q_4145_);
v___f_4150_ = ((lean_object*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___closed__0));
v___x_4151_ = lean_box(0);
v___f_4152_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4152_, 0, v___x_4151_);
lean_closure_set(v___f_4152_, 1, v_eList_4148_);
lean_closure_set(v___f_4152_, 2, v___f_4150_);
v___x_4153_ = lean_unsigned_to_nat(0u);
v___x_4154_ = 0;
v___x_4155_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_dList_4149_, v___x_4151_);
v___x_4156_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4153_, v___x_4154_, v___x_4155_, v___f_4150_);
v___x_4157_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4153_, v___x_4154_, v___x_4156_, v___f_4152_);
return v___x_4157_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg___boxed(lean_object* v_q_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_){
_start:
{
lean_object* v_res_4161_; 
v_res_4161_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg(v_q_4158_, v___y_4159_);
lean_dec(v___y_4159_);
return v_res_4161_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5(lean_object* v___y_4162_, lean_object* v_x_4163_){
_start:
{
if (lean_ptr_tag(v_x_4163_) == 0)
{
lean_object* v_a_4165_; lean_object* v___x_4167_; uint8_t v_isShared_4168_; uint8_t v_isSharedCheck_4173_; 
v_a_4165_ = lean_ctor_get(v_x_4163_, 0);
v_isSharedCheck_4173_ = !lean_is_exclusive(v_x_4163_);
if (v_isSharedCheck_4173_ == 0)
{
v___x_4167_ = v_x_4163_;
v_isShared_4168_ = v_isSharedCheck_4173_;
goto v_resetjp_4166_;
}
else
{
lean_inc(v_a_4165_);
lean_dec(v_x_4163_);
v___x_4167_ = lean_box(0);
v_isShared_4168_ = v_isSharedCheck_4173_;
goto v_resetjp_4166_;
}
v_resetjp_4166_:
{
lean_object* v___x_4170_; 
if (v_isShared_4168_ == 0)
{
v___x_4170_ = v___x_4167_;
goto v_reusejp_4169_;
}
else
{
lean_object* v_reuseFailAlloc_4172_; 
v_reuseFailAlloc_4172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4172_, 0, v_a_4165_);
v___x_4170_ = v_reuseFailAlloc_4172_;
goto v_reusejp_4169_;
}
v_reusejp_4169_:
{
lean_object* v___x_4171_; 
v___x_4171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4171_, 0, v___x_4170_);
return v___x_4171_;
}
}
}
else
{
lean_object* v_a_4174_; lean_object* v_producers_4175_; lean_object* v_consumers_4176_; lean_object* v_capacity_4177_; lean_object* v_buf_4178_; lean_object* v_bufCount_4179_; lean_object* v_sendIdx_4180_; lean_object* v_recvIdx_4181_; uint8_t v_closed_4182_; lean_object* v___x_4183_; lean_object* v___f_4184_; lean_object* v___x_4185_; uint8_t v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; 
v_a_4174_ = lean_ctor_get(v_x_4163_, 0);
lean_inc(v_a_4174_);
lean_dec_ref_known(v_x_4163_, 1);
v_producers_4175_ = lean_ctor_get(v_a_4174_, 0);
lean_inc_ref(v_producers_4175_);
v_consumers_4176_ = lean_ctor_get(v_a_4174_, 1);
lean_inc_ref(v_consumers_4176_);
v_capacity_4177_ = lean_ctor_get(v_a_4174_, 2);
lean_inc(v_capacity_4177_);
v_buf_4178_ = lean_ctor_get(v_a_4174_, 3);
lean_inc_ref(v_buf_4178_);
v_bufCount_4179_ = lean_ctor_get(v_a_4174_, 4);
lean_inc(v_bufCount_4179_);
v_sendIdx_4180_ = lean_ctor_get(v_a_4174_, 5);
lean_inc(v_sendIdx_4180_);
v_recvIdx_4181_ = lean_ctor_get(v_a_4174_, 6);
lean_inc(v_recvIdx_4181_);
v_closed_4182_ = lean_ctor_get_uint8(v_a_4174_, sizeof(void*)*7);
lean_dec(v_a_4174_);
v___x_4183_ = lean_box(v_closed_4182_);
lean_inc(v___y_4162_);
v___f_4184_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__4___boxed), 10, 8);
lean_closure_set(v___f_4184_, 0, v_producers_4175_);
lean_closure_set(v___f_4184_, 1, v_capacity_4177_);
lean_closure_set(v___f_4184_, 2, v_buf_4178_);
lean_closure_set(v___f_4184_, 3, v_bufCount_4179_);
lean_closure_set(v___f_4184_, 4, v_sendIdx_4180_);
lean_closure_set(v___f_4184_, 5, v_recvIdx_4181_);
lean_closure_set(v___f_4184_, 6, v___x_4183_);
lean_closure_set(v___f_4184_, 7, v___y_4162_);
v___x_4185_ = lean_unsigned_to_nat(0u);
v___x_4186_ = 0;
v___x_4187_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg(v_consumers_4176_, v___y_4162_);
v___x_4188_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4185_, v___x_4186_, v___x_4187_, v___f_4184_);
return v___x_4188_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5___boxed(lean_object* v___y_4189_, lean_object* v_x_4190_, lean_object* v___y_4191_){
_start:
{
lean_object* v_res_4192_; 
v_res_4192_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5(v___y_4189_, v_x_4190_);
lean_dec(v___y_4189_);
return v_res_4192_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__6(lean_object* v___y_4193_){
_start:
{
lean_object* v___f_4195_; lean_object* v___x_4196_; uint8_t v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; lean_object* v___x_4201_; 
lean_inc(v___y_4193_);
v___f_4195_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__5___boxed), 3, 1);
lean_closure_set(v___f_4195_, 0, v___y_4193_);
v___x_4196_ = lean_unsigned_to_nat(0u);
v___x_4197_ = 0;
v___x_4198_ = lean_st_ref_get(v___y_4193_);
v___x_4199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4199_, 0, v___x_4198_);
v___x_4200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4200_, 0, v___x_4199_);
v___x_4201_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4196_, v___x_4197_, v___x_4200_, v___f_4195_);
return v___x_4201_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__6___boxed(lean_object* v___y_4202_, lean_object* v___y_4203_){
_start:
{
lean_object* v_res_4204_; 
v_res_4204_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__6(v___y_4202_);
lean_dec(v___y_4202_);
return v_res_4204_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg(lean_object* v_ch_4208_){
_start:
{
lean_object* v___f_4209_; lean_object* v___f_4210_; lean_object* v___f_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; 
lean_inc_ref_n(v_ch_4208_, 2);
v___f_4209_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4209_, 0, v_ch_4208_);
v___f_4210_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__0));
v___f_4211_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg___closed__1));
v___x_4212_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_4212_, 0, lean_box(0));
lean_closure_set(v___x_4212_, 1, lean_box(0));
lean_closure_set(v___x_4212_, 2, v_ch_4208_);
lean_closure_set(v___x_4212_, 3, v___f_4210_);
v___x_4213_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_4213_, 0, lean_box(0));
lean_closure_set(v___x_4213_, 1, lean_box(0));
lean_closure_set(v___x_4213_, 2, v_ch_4208_);
lean_closure_set(v___x_4213_, 3, v___f_4211_);
v___x_4214_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4214_, 0, v___x_4212_);
lean_ctor_set(v___x_4214_, 1, v___f_4209_);
lean_ctor_set(v___x_4214_, 2, v___x_4213_);
return v___x_4214_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector(lean_object* v_00_u03b1_4215_, lean_object* v_ch_4216_){
_start:
{
lean_object* v___x_4217_; 
v___x_4217_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg(v_ch_4216_);
return v___x_4217_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1(lean_object* v_00_u03b1_4218_, lean_object* v_q_4219_, lean_object* v___y_4220_){
_start:
{
lean_object* v___x_4222_; 
v___x_4222_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___redArg(v_q_4219_, v___y_4220_);
return v___x_4222_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1___boxed(lean_object* v_00_u03b1_4223_, lean_object* v_q_4224_, lean_object* v___y_4225_, lean_object* v___y_4226_){
_start:
{
lean_object* v_res_4227_; 
v_res_4227_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1(v_00_u03b1_4223_, v_q_4224_, v___y_4225_);
lean_dec(v___y_4225_);
return v_res_4227_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1(lean_object* v_00_u03b1_4228_, lean_object* v_x_4229_, lean_object* v_x_4230_, lean_object* v___y_4231_){
_start:
{
lean_object* v___x_4233_; 
v___x_4233_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___redArg(v_x_4229_, v_x_4230_);
return v___x_4233_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1___boxed(lean_object* v_00_u03b1_4234_, lean_object* v_x_4235_, lean_object* v_x_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector_spec__1_spec__1(v_00_u03b1_4234_, v_x_4235_, v_x_4236_, v___y_4237_);
lean_dec(v___y_4237_);
return v_res_4239_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl___redArg(lean_object* v_x_4240_){
_start:
{
lean_object* v___x_4241_; 
v___x_4241_ = lean_obj_tag_nat(v_x_4240_);
return v___x_4241_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl___redArg___boxed(lean_object* v_x_4242_){
_start:
{
lean_object* v_res_4243_; 
v_res_4243_ = l_Std_CloseableChannel_Flavors_ctorIdx___impl___redArg(v_x_4242_);
lean_dec_ref(v_x_4242_);
return v_res_4243_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl(lean_object* v_00_u03b1_4244_, lean_object* v_x_4245_){
_start:
{
lean_object* v___x_4246_; 
v___x_4246_ = lean_obj_tag_nat(v_x_4245_);
return v___x_4246_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorIdx___impl___boxed(lean_object* v_00_u03b1_4247_, lean_object* v_x_4248_){
_start:
{
lean_object* v_res_4249_; 
v_res_4249_ = l_Std_CloseableChannel_Flavors_ctorIdx___impl(v_00_u03b1_4247_, v_x_4248_);
lean_dec_ref(v_x_4248_);
return v_res_4249_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorElim___redArg(lean_object* v_t_4250_, lean_object* v_k_4251_){
_start:
{
lean_object* v_ch_4252_; lean_object* v___x_4253_; 
v_ch_4252_ = lean_ctor_get(v_t_4250_, 0);
lean_inc_ref(v_ch_4252_);
lean_dec_ref(v_t_4250_);
v___x_4253_ = lean_apply_1(v_k_4251_, v_ch_4252_);
return v___x_4253_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorElim(lean_object* v_00_u03b1_4254_, lean_object* v_motive_4255_, lean_object* v_ctorIdx_4256_, lean_object* v_t_4257_, lean_object* v_h_4258_, lean_object* v_k_4259_){
_start:
{
lean_object* v___x_4260_; 
v___x_4260_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4257_, v_k_4259_);
return v___x_4260_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_ctorElim___boxed(lean_object* v_00_u03b1_4261_, lean_object* v_motive_4262_, lean_object* v_ctorIdx_4263_, lean_object* v_t_4264_, lean_object* v_h_4265_, lean_object* v_k_4266_){
_start:
{
lean_object* v_res_4267_; 
v_res_4267_ = l_Std_CloseableChannel_Flavors_ctorElim(v_00_u03b1_4261_, v_motive_4262_, v_ctorIdx_4263_, v_t_4264_, v_h_4265_, v_k_4266_);
lean_dec(v_ctorIdx_4263_);
return v_res_4267_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_unbounded_elim___redArg(lean_object* v_t_4268_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_unbounded_4269_){
_start:
{
lean_object* v___x_4270_; 
v___x_4270_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4268_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_unbounded_4269_);
return v___x_4270_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_unbounded_elim(lean_object* v_00_u03b1_4271_, lean_object* v_motive_4272_, lean_object* v_t_4273_, lean_object* v_h_4274_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_unbounded_4275_){
_start:
{
lean_object* v___x_4276_; 
v___x_4276_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4273_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_unbounded_4275_);
return v___x_4276_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_zero_elim___redArg(lean_object* v_t_4277_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_zero_4278_){
_start:
{
lean_object* v___x_4279_; 
v___x_4279_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4277_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_zero_4278_);
return v___x_4279_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_zero_elim(lean_object* v_00_u03b1_4280_, lean_object* v_motive_4281_, lean_object* v_t_4282_, lean_object* v_h_4283_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_zero_4284_){
_start:
{
lean_object* v___x_4285_; 
v___x_4285_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4282_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_zero_4284_);
return v___x_4285_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_bounded_elim___redArg(lean_object* v_t_4286_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_bounded_4287_){
_start:
{
lean_object* v___x_4288_; 
v___x_4288_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4286_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_bounded_4287_);
return v___x_4288_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Flavors_bounded_elim(lean_object* v_00_u03b1_4289_, lean_object* v_motive_4290_, lean_object* v_t_4291_, lean_object* v_h_4292_, lean_object* v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_bounded_4293_){
_start:
{
lean_object* v___x_4294_; 
v___x_4294_ = l_Std_CloseableChannel_Flavors_ctorElim___redArg(v_t_4291_, v___private_Std_Sync_Channel_0__Std_CloseableChannel_Flavors_bounded_4293_);
return v___x_4294_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new___redArg(lean_object* v_capacity_4295_){
_start:
{
if (!lean_is_scalar(v_capacity_4295_))
{
lean_object* v_val_4299_; lean_object* v___x_4301_; uint8_t v_isShared_4302_; uint8_t v_isSharedCheck_4316_; 
v_val_4299_ = lean_ctor_get(v_capacity_4295_, 0);
v_isSharedCheck_4316_ = !lean_is_exclusive(v_capacity_4295_);
if (v_isSharedCheck_4316_ == 0)
{
v___x_4301_ = v_capacity_4295_;
v_isShared_4302_ = v_isSharedCheck_4316_;
goto v_resetjp_4300_;
}
else
{
lean_inc(v_val_4299_);
lean_dec(v_capacity_4295_);
v___x_4301_ = lean_box(0);
v_isShared_4302_ = v_isSharedCheck_4316_;
goto v_resetjp_4300_;
}
v_resetjp_4300_:
{
lean_object* v_zero_4303_; uint8_t v_isZero_4304_; 
v_zero_4303_ = lean_unsigned_to_nat(0u);
v_isZero_4304_ = lean_nat_dec_eq(v_val_4299_, v_zero_4303_);
if (v_isZero_4304_ == 1)
{
lean_object* v___x_4305_; lean_object* v___x_4307_; 
lean_dec(v_val_4299_);
v___x_4305_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_new___redArg();
if (v_isShared_4302_ == 0)
{
lean_ctor_set(v___x_4301_, 0, v___x_4305_);
v___x_4307_ = v___x_4301_;
goto v_reusejp_4306_;
}
else
{
lean_object* v_reuseFailAlloc_4308_; 
v_reuseFailAlloc_4308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4308_, 0, v___x_4305_);
v___x_4307_ = v_reuseFailAlloc_4308_;
goto v_reusejp_4306_;
}
v_reusejp_4306_:
{
return v___x_4307_;
}
}
else
{
lean_object* v_one_4309_; lean_object* v_n_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4314_; 
v_one_4309_ = lean_unsigned_to_nat(1u);
v_n_4310_ = lean_nat_sub(v_val_4299_, v_one_4309_);
lean_dec(v_val_4299_);
v___x_4311_ = lean_nat_add(v_n_4310_, v_one_4309_);
lean_dec(v_n_4310_);
v___x_4312_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_new___redArg(v___x_4311_);
if (v_isShared_4302_ == 0)
{
lean_ctor_set_tag(v___x_4301_, 2);
lean_ctor_set(v___x_4301_, 0, v___x_4312_);
v___x_4314_ = v___x_4301_;
goto v_reusejp_4313_;
}
else
{
lean_object* v_reuseFailAlloc_4315_; 
v_reuseFailAlloc_4315_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4315_, 0, v___x_4312_);
v___x_4314_ = v_reuseFailAlloc_4315_;
goto v_reusejp_4313_;
}
v_reusejp_4313_:
{
return v___x_4314_;
}
}
}
}
else
{
lean_object* v___x_4297_; lean_object* v___x_4298_; 
v___x_4297_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_new___redArg();
v___x_4298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4297_);
return v___x_4298_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new___redArg___boxed(lean_object* v_capacity_4317_, lean_object* v_a_4318_){
_start:
{
lean_object* v_res_4319_; 
v_res_4319_ = l_Std_CloseableChannel_new___redArg(v_capacity_4317_);
return v_res_4319_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new(lean_object* v_00_u03b1_4320_, lean_object* v_capacity_4321_){
_start:
{
lean_object* v___x_4323_; 
v___x_4323_ = l_Std_CloseableChannel_new___redArg(v_capacity_4321_);
return v___x_4323_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_new___boxed(lean_object* v_00_u03b1_4324_, lean_object* v_capacity_4325_, lean_object* v_a_4326_){
_start:
{
lean_object* v_res_4327_; 
v_res_4327_ = l_Std_CloseableChannel_new(v_00_u03b1_4324_, v_capacity_4325_);
return v_res_4327_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_trySend___redArg(lean_object* v_ch_4328_, lean_object* v_v_4329_){
_start:
{
switch(lean_ptr_tag(v_ch_4328_))
{
case 0:
{
lean_object* v_ch_4331_; uint8_t v___x_4332_; 
v_ch_4331_ = lean_ctor_get(v_ch_4328_, 0);
lean_inc_ref(v_ch_4331_);
lean_dec_ref_known(v_ch_4328_, 1);
v___x_4332_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_trySend___redArg(v_ch_4331_, v_v_4329_);
return v___x_4332_;
}
case 1:
{
lean_object* v_ch_4333_; lean_object* v___x_4334_; uint8_t v___x_4335_; 
v_ch_4333_ = lean_ctor_get(v_ch_4328_, 0);
lean_inc_ref(v_ch_4333_);
lean_dec_ref_known(v_ch_4328_, 1);
v___x_4334_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_trySend___redArg(v_ch_4333_, v_v_4329_);
v___x_4335_ = lean_unbox(v___x_4334_);
lean_dec(v___x_4334_);
return v___x_4335_;
}
case 2:
{
lean_object* v_ch_4336_; lean_object* v___x_4337_; uint8_t v___x_4338_; 
v_ch_4336_ = lean_ctor_get(v_ch_4328_, 0);
lean_inc_ref(v_ch_4336_);
lean_dec_ref_known(v_ch_4328_, 1);
v___x_4337_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_trySend___redArg(v_ch_4336_, v_v_4329_);
v___x_4338_ = lean_unbox(v___x_4337_);
lean_dec(v___x_4337_);
return v___x_4338_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_trySend___redArg___boxed(lean_object* v_ch_4339_, lean_object* v_v_4340_, lean_object* v_a_4341_){
_start:
{
uint8_t v_res_4342_; lean_object* v_r_4343_; 
v_res_4342_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4339_, v_v_4340_);
v_r_4343_ = lean_box(v_res_4342_);
return v_r_4343_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_trySend(lean_object* v_00_u03b1_4344_, lean_object* v_ch_4345_, lean_object* v_v_4346_){
_start:
{
uint8_t v___x_4348_; 
v___x_4348_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4345_, v_v_4346_);
return v___x_4348_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_trySend___boxed(lean_object* v_00_u03b1_4349_, lean_object* v_ch_4350_, lean_object* v_v_4351_, lean_object* v_a_4352_){
_start:
{
uint8_t v_res_4353_; lean_object* v_r_4354_; 
v_res_4353_ = l_Std_CloseableChannel_trySend(v_00_u03b1_4349_, v_ch_4350_, v_v_4351_);
v_r_4354_ = lean_box(v_res_4353_);
return v_r_4354_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send___redArg(lean_object* v_ch_4355_, lean_object* v_v_4356_){
_start:
{
switch(lean_ptr_tag(v_ch_4355_))
{
case 0:
{
lean_object* v_ch_4358_; lean_object* v___x_4359_; 
v_ch_4358_ = lean_ctor_get(v_ch_4355_, 0);
lean_inc_ref(v_ch_4358_);
lean_dec_ref_known(v_ch_4355_, 1);
v___x_4359_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_send___redArg(v_ch_4358_, v_v_4356_);
return v___x_4359_;
}
case 1:
{
lean_object* v_ch_4360_; lean_object* v___x_4361_; 
v_ch_4360_ = lean_ctor_get(v_ch_4355_, 0);
lean_inc_ref(v_ch_4360_);
lean_dec_ref_known(v_ch_4355_, 1);
v___x_4361_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_send___redArg(v_ch_4360_, v_v_4356_);
return v___x_4361_;
}
case 2:
{
lean_object* v_ch_4362_; lean_object* v___x_4363_; 
v_ch_4362_ = lean_ctor_get(v_ch_4355_, 0);
lean_inc_ref(v_ch_4362_);
lean_dec_ref_known(v_ch_4355_, 1);
v___x_4363_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_send___redArg(v_ch_4362_, v_v_4356_);
return v___x_4363_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send___redArg___boxed(lean_object* v_ch_4364_, lean_object* v_v_4365_, lean_object* v_a_4366_){
_start:
{
lean_object* v_res_4367_; 
v_res_4367_ = l_Std_CloseableChannel_send___redArg(v_ch_4364_, v_v_4365_);
return v_res_4367_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send(lean_object* v_00_u03b1_4368_, lean_object* v_ch_4369_, lean_object* v_v_4370_){
_start:
{
lean_object* v___x_4372_; 
v___x_4372_ = l_Std_CloseableChannel_send___redArg(v_ch_4369_, v_v_4370_);
return v___x_4372_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_send___boxed(lean_object* v_00_u03b1_4373_, lean_object* v_ch_4374_, lean_object* v_v_4375_, lean_object* v_a_4376_){
_start:
{
lean_object* v_res_4377_; 
v_res_4377_ = l_Std_CloseableChannel_send(v_00_u03b1_4373_, v_ch_4374_, v_v_4375_);
return v_res_4377_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close___redArg(lean_object* v_ch_4378_){
_start:
{
switch(lean_ptr_tag(v_ch_4378_))
{
case 0:
{
lean_object* v_ch_4380_; lean_object* v___x_4381_; 
v_ch_4380_ = lean_ctor_get(v_ch_4378_, 0);
lean_inc_ref(v_ch_4380_);
lean_dec_ref_known(v_ch_4378_, 1);
v___x_4381_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_close___redArg(v_ch_4380_);
return v___x_4381_;
}
case 1:
{
lean_object* v_ch_4382_; lean_object* v___x_4383_; 
v_ch_4382_ = lean_ctor_get(v_ch_4378_, 0);
lean_inc_ref(v_ch_4382_);
lean_dec_ref_known(v_ch_4378_, 1);
v___x_4383_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_close___redArg(v_ch_4382_);
return v___x_4383_;
}
case 2:
{
lean_object* v_ch_4384_; lean_object* v___x_4385_; 
v_ch_4384_ = lean_ctor_get(v_ch_4378_, 0);
lean_inc_ref(v_ch_4384_);
lean_dec_ref_known(v_ch_4378_, 1);
v___x_4385_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_close___redArg(v_ch_4384_);
return v___x_4385_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close___redArg___boxed(lean_object* v_ch_4386_, lean_object* v_a_4387_){
_start:
{
lean_object* v_res_4388_; 
v_res_4388_ = l_Std_CloseableChannel_close___redArg(v_ch_4386_);
return v_res_4388_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close(lean_object* v_00_u03b1_4389_, lean_object* v_ch_4390_){
_start:
{
lean_object* v___x_4392_; 
v___x_4392_ = l_Std_CloseableChannel_close___redArg(v_ch_4390_);
return v___x_4392_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_close___boxed(lean_object* v_00_u03b1_4393_, lean_object* v_ch_4394_, lean_object* v_a_4395_){
_start:
{
lean_object* v_res_4396_; 
v_res_4396_ = l_Std_CloseableChannel_close(v_00_u03b1_4393_, v_ch_4394_);
return v_res_4396_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_isClosed___redArg(lean_object* v_ch_4397_){
_start:
{
switch(lean_ptr_tag(v_ch_4397_))
{
case 0:
{
lean_object* v_ch_4399_; lean_object* v___x_4400_; uint8_t v___x_4401_; 
v_ch_4399_ = lean_ctor_get(v_ch_4397_, 0);
lean_inc_ref(v_ch_4399_);
lean_dec_ref_known(v_ch_4397_, 1);
v___x_4400_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_isClosed___redArg(v_ch_4399_);
v___x_4401_ = lean_unbox(v___x_4400_);
lean_dec(v___x_4400_);
return v___x_4401_;
}
case 1:
{
lean_object* v_ch_4402_; lean_object* v___x_4403_; uint8_t v___x_4404_; 
v_ch_4402_ = lean_ctor_get(v_ch_4397_, 0);
lean_inc_ref(v_ch_4402_);
lean_dec_ref_known(v_ch_4397_, 1);
v___x_4403_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_isClosed___redArg(v_ch_4402_);
v___x_4404_ = lean_unbox(v___x_4403_);
lean_dec(v___x_4403_);
return v___x_4404_;
}
case 2:
{
lean_object* v_ch_4405_; lean_object* v___x_4406_; uint8_t v___x_4407_; 
v_ch_4405_ = lean_ctor_get(v_ch_4397_, 0);
lean_inc_ref(v_ch_4405_);
lean_dec_ref_known(v_ch_4397_, 1);
v___x_4406_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_isClosed___redArg(v_ch_4405_);
v___x_4407_ = lean_unbox(v___x_4406_);
lean_dec(v___x_4406_);
return v___x_4407_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_isClosed___redArg___boxed(lean_object* v_ch_4408_, lean_object* v_a_4409_){
_start:
{
uint8_t v_res_4410_; lean_object* v_r_4411_; 
v_res_4410_ = l_Std_CloseableChannel_isClosed___redArg(v_ch_4408_);
v_r_4411_ = lean_box(v_res_4410_);
return v_r_4411_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_isClosed(lean_object* v_00_u03b1_4412_, lean_object* v_ch_4413_){
_start:
{
uint8_t v___x_4415_; 
v___x_4415_ = l_Std_CloseableChannel_isClosed___redArg(v_ch_4413_);
return v___x_4415_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_isClosed___boxed(lean_object* v_00_u03b1_4416_, lean_object* v_ch_4417_, lean_object* v_a_4418_){
_start:
{
uint8_t v_res_4419_; lean_object* v_r_4420_; 
v_res_4419_ = l_Std_CloseableChannel_isClosed(v_00_u03b1_4416_, v_ch_4417_);
v_r_4420_ = lean_box(v_res_4419_);
return v_r_4420_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv___redArg(lean_object* v_ch_4421_){
_start:
{
switch(lean_ptr_tag(v_ch_4421_))
{
case 0:
{
lean_object* v_ch_4423_; lean_object* v___x_4424_; 
v_ch_4423_ = lean_ctor_get(v_ch_4421_, 0);
lean_inc_ref(v_ch_4423_);
lean_dec_ref_known(v_ch_4421_, 1);
v___x_4424_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv___redArg(v_ch_4423_);
return v___x_4424_;
}
case 1:
{
lean_object* v_ch_4425_; lean_object* v___x_4426_; 
v_ch_4425_ = lean_ctor_get(v_ch_4421_, 0);
lean_inc_ref(v_ch_4425_);
lean_dec_ref_known(v_ch_4421_, 1);
v___x_4426_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_tryRecv___redArg(v_ch_4425_);
return v___x_4426_;
}
case 2:
{
lean_object* v_ch_4427_; lean_object* v___x_4428_; 
v_ch_4427_ = lean_ctor_get(v_ch_4421_, 0);
lean_inc_ref(v_ch_4427_);
lean_dec_ref_known(v_ch_4421_, 1);
v___x_4428_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_tryRecv___redArg(v_ch_4427_);
return v___x_4428_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv___redArg___boxed(lean_object* v_ch_4429_, lean_object* v_a_4430_){
_start:
{
lean_object* v_res_4431_; 
v_res_4431_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4429_);
return v_res_4431_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv(lean_object* v_00_u03b1_4432_, lean_object* v_ch_4433_){
_start:
{
lean_object* v___x_4435_; 
v___x_4435_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4433_);
return v___x_4435_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_tryRecv___boxed(lean_object* v_00_u03b1_4436_, lean_object* v_ch_4437_, lean_object* v_a_4438_){
_start:
{
lean_object* v_res_4439_; 
v_res_4439_ = l_Std_CloseableChannel_tryRecv(v_00_u03b1_4436_, v_ch_4437_);
return v_res_4439_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv___redArg(lean_object* v_ch_4440_){
_start:
{
switch(lean_ptr_tag(v_ch_4440_))
{
case 0:
{
lean_object* v_ch_4442_; lean_object* v___x_4443_; 
v_ch_4442_ = lean_ctor_get(v_ch_4440_, 0);
lean_inc_ref(v_ch_4442_);
lean_dec_ref_known(v_ch_4440_, 1);
v___x_4443_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recv___redArg(v_ch_4442_);
return v___x_4443_;
}
case 1:
{
lean_object* v_ch_4444_; lean_object* v___x_4445_; 
v_ch_4444_ = lean_ctor_get(v_ch_4440_, 0);
lean_inc_ref(v_ch_4444_);
lean_dec_ref_known(v_ch_4440_, 1);
v___x_4445_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recv___redArg(v_ch_4444_);
return v___x_4445_;
}
case 2:
{
lean_object* v_ch_4446_; lean_object* v___x_4447_; 
v_ch_4446_ = lean_ctor_get(v_ch_4440_, 0);
lean_inc_ref(v_ch_4446_);
lean_dec_ref_known(v_ch_4440_, 1);
v___x_4447_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recv___redArg(v_ch_4446_);
return v___x_4447_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv___redArg___boxed(lean_object* v_ch_4448_, lean_object* v_a_4449_){
_start:
{
lean_object* v_res_4450_; 
v_res_4450_ = l_Std_CloseableChannel_recv___redArg(v_ch_4448_);
return v_res_4450_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv(lean_object* v_00_u03b1_4451_, lean_object* v_ch_4452_){
_start:
{
lean_object* v___x_4454_; 
v___x_4454_ = l_Std_CloseableChannel_recv___redArg(v_ch_4452_);
return v___x_4454_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recv___boxed(lean_object* v_00_u03b1_4455_, lean_object* v_ch_4456_, lean_object* v_a_4457_){
_start:
{
lean_object* v_res_4458_; 
v_res_4458_ = l_Std_CloseableChannel_recv(v_00_u03b1_4455_, v_ch_4456_);
return v_res_4458_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recvSelector___redArg(lean_object* v_ch_4459_){
_start:
{
switch(lean_ptr_tag(v_ch_4459_))
{
case 0:
{
lean_object* v_ch_4460_; lean_object* v___x_4461_; 
v_ch_4460_ = lean_ctor_get(v_ch_4459_, 0);
lean_inc_ref(v_ch_4460_);
lean_dec_ref_known(v_ch_4459_, 1);
v___x_4461_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector___redArg(v_ch_4460_);
return v___x_4461_;
}
case 1:
{
lean_object* v_ch_4462_; lean_object* v___x_4463_; 
v_ch_4462_ = lean_ctor_get(v_ch_4459_, 0);
lean_inc_ref(v_ch_4462_);
lean_dec_ref_known(v_ch_4459_, 1);
v___x_4463_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Zero_recvSelector___redArg(v_ch_4462_);
return v___x_4463_;
}
case 2:
{
lean_object* v_ch_4464_; lean_object* v___x_4465_; 
v_ch_4464_ = lean_ctor_get(v_ch_4459_, 0);
lean_inc_ref(v_ch_4464_);
lean_dec_ref_known(v_ch_4459_, 1);
v___x_4465_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Bounded_recvSelector___redArg(v_ch_4464_);
return v___x_4465_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_recvSelector(lean_object* v_00_u03b1_4466_, lean_object* v_ch_4467_){
_start:
{
lean_object* v___x_4468_; 
v___x_4468_ = l_Std_CloseableChannel_recvSelector___redArg(v_ch_4467_);
return v___x_4468_;
}
}
static lean_object* _init_l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_4469_; lean_object* v___x_4470_; 
v___x_4469_ = lean_box(0);
v___x_4470_ = lean_task_pure(v___x_4469_);
return v___x_4470_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg___lam__0(lean_object* v_f_4471_, lean_object* v_ch_4472_, lean_object* v_prio_4473_, lean_object* v_x_4474_){
_start:
{
if (!lean_is_scalar(v_x_4474_))
{
lean_object* v_val_4477_; lean_object* v___x_4478_; lean_object* v___x_4479_; 
v_val_4477_ = lean_ctor_get(v_x_4474_, 0);
lean_inc(v_val_4477_);
lean_dec_ref_known(v_x_4474_, 1);
lean_inc_ref(v_f_4471_);
v___x_4478_ = lean_apply_2(v_f_4471_, v_val_4477_, lean_box(0));
v___x_4479_ = l_Std_CloseableChannel_forAsync___redArg(v_f_4471_, v_ch_4472_, v_prio_4473_);
return v___x_4479_;
}
else
{
lean_object* v___x_4476_; 
lean_dec(v_prio_4473_);
lean_dec_ref(v_ch_4472_);
lean_dec_ref(v_f_4471_);
v___x_4476_ = lean_obj_once(&l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0, &l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0_once, _init_l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0);
return v___x_4476_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg___lam__0___boxed(lean_object* v_f_4480_, lean_object* v_ch_4481_, lean_object* v_prio_4482_, lean_object* v_x_4483_, lean_object* v___y_4484_){
_start:
{
lean_object* v_res_4485_; 
v_res_4485_ = l_Std_CloseableChannel_forAsync___redArg___lam__0(v_f_4480_, v_ch_4481_, v_prio_4482_, v_x_4483_);
return v_res_4485_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg(lean_object* v_f_4486_, lean_object* v_ch_4487_, lean_object* v_prio_4488_){
_start:
{
lean_object* v___f_4490_; lean_object* v___x_4491_; uint8_t v___x_4492_; lean_object* v___x_4493_; 
lean_inc(v_prio_4488_);
lean_inc_ref(v_ch_4487_);
v___f_4490_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_forAsync___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4490_, 0, v_f_4486_);
lean_closure_set(v___f_4490_, 1, v_ch_4487_);
lean_closure_set(v___f_4490_, 2, v_prio_4488_);
v___x_4491_ = l_Std_CloseableChannel_recv___redArg(v_ch_4487_);
v___x_4492_ = 0;
v___x_4493_ = lean_io_bind_task(v___x_4491_, v___f_4490_, v_prio_4488_, v___x_4492_);
return v___x_4493_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___redArg___boxed(lean_object* v_f_4494_, lean_object* v_ch_4495_, lean_object* v_prio_4496_, lean_object* v_a_4497_){
_start:
{
lean_object* v_res_4498_; 
v_res_4498_ = l_Std_CloseableChannel_forAsync___redArg(v_f_4494_, v_ch_4495_, v_prio_4496_);
return v_res_4498_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync(lean_object* v_00_u03b1_4499_, lean_object* v_f_4500_, lean_object* v_ch_4501_, lean_object* v_prio_4502_){
_start:
{
lean_object* v___x_4504_; 
v___x_4504_ = l_Std_CloseableChannel_forAsync___redArg(v_f_4500_, v_ch_4501_, v_prio_4502_);
return v___x_4504_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_forAsync___boxed(lean_object* v_00_u03b1_4505_, lean_object* v_f_4506_, lean_object* v_ch_4507_, lean_object* v_prio_4508_, lean_object* v_a_4509_){
_start:
{
lean_object* v_res_4510_; 
v_res_4510_ = l_Std_CloseableChannel_forAsync(v_00_u03b1_4505_, v_f_4506_, v_ch_4507_, v_prio_4508_);
return v_res_4510_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0(lean_object* v_x_4511_){
_start:
{
lean_object* v___x_4513_; lean_object* v___x_4514_; 
v___x_4513_ = lean_box(0);
v___x_4514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4514_, 0, v___x_4513_);
return v___x_4514_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0___boxed(lean_object* v_x_4515_, lean_object* v___y_4516_){
_start:
{
lean_object* v_res_4517_; 
v_res_4517_ = l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___lam__0(v_x_4515_);
lean_dec_ref(v_x_4515_);
return v_res_4517_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg(){
_start:
{
lean_object* v___x_4524_; 
v___x_4524_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__2));
return v___x_4524_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___boxed(lean_object* v___dummy_4525_){
_start:
{
lean_object* v_res_4526_; 
v_res_4526_ = l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg();
return v_res_4526_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_4527_; 
v___x_4527_ = l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg();
return v___x_4527_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited(lean_object* v_00_u03b1_4528_, lean_object* v_inst_4529_){
_start:
{
lean_object* v___x_4530_; 
v___x_4530_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0, &l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0_once, _init_l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___closed__0);
return v___x_4530_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___boxed(lean_object* v_00_u03b1_4531_, lean_object* v_inst_4532_){
_start:
{
lean_object* v_res_4533_; 
v_res_4533_ = l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited(v_00_u03b1_4531_, v_inst_4532_);
lean_dec(v_inst_4532_);
return v_res_4533_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__0(lean_object* v_a_4534_){
_start:
{
lean_object* v___x_4535_; 
v___x_4535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4535_, 0, v_a_4534_);
return v___x_4535_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1(lean_object* v___f_4536_, lean_object* v_x_4537_){
_start:
{
if (lean_ptr_tag(v_x_4537_) == 0)
{
lean_object* v_a_4539_; lean_object* v___x_4541_; uint8_t v_isShared_4542_; uint8_t v_isSharedCheck_4547_; 
lean_dec_ref(v___f_4536_);
v_a_4539_ = lean_ctor_get(v_x_4537_, 0);
v_isSharedCheck_4547_ = !lean_is_exclusive(v_x_4537_);
if (v_isSharedCheck_4547_ == 0)
{
v___x_4541_ = v_x_4537_;
v_isShared_4542_ = v_isSharedCheck_4547_;
goto v_resetjp_4540_;
}
else
{
lean_inc(v_a_4539_);
lean_dec(v_x_4537_);
v___x_4541_ = lean_box(0);
v_isShared_4542_ = v_isSharedCheck_4547_;
goto v_resetjp_4540_;
}
v_resetjp_4540_:
{
lean_object* v___x_4544_; 
if (v_isShared_4542_ == 0)
{
v___x_4544_ = v___x_4541_;
goto v_reusejp_4543_;
}
else
{
lean_object* v_reuseFailAlloc_4546_; 
v_reuseFailAlloc_4546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4546_, 0, v_a_4539_);
v___x_4544_ = v_reuseFailAlloc_4546_;
goto v_reusejp_4543_;
}
v_reusejp_4543_:
{
lean_object* v___x_4545_; 
v___x_4545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4545_, 0, v___x_4544_);
return v___x_4545_;
}
}
}
else
{
lean_object* v_a_4548_; 
v_a_4548_ = lean_ctor_get(v_x_4537_, 0);
lean_inc(v_a_4548_);
lean_dec_ref_known(v_x_4537_, 1);
if (lean_obj_tag(v_a_4548_) == 0)
{
lean_object* v_a_4549_; lean_object* v___x_4551_; uint8_t v_isShared_4552_; uint8_t v_isSharedCheck_4557_; 
lean_dec_ref(v___f_4536_);
v_a_4549_ = lean_ctor_get(v_a_4548_, 0);
v_isSharedCheck_4557_ = !lean_is_exclusive(v_a_4548_);
if (v_isSharedCheck_4557_ == 0)
{
v___x_4551_ = v_a_4548_;
v_isShared_4552_ = v_isSharedCheck_4557_;
goto v_resetjp_4550_;
}
else
{
lean_inc(v_a_4549_);
lean_dec(v_a_4548_);
v___x_4551_ = lean_box(0);
v_isShared_4552_ = v_isSharedCheck_4557_;
goto v_resetjp_4550_;
}
v_resetjp_4550_:
{
lean_object* v___x_4554_; 
if (v_isShared_4552_ == 0)
{
v___x_4554_ = v___x_4551_;
goto v_reusejp_4553_;
}
else
{
lean_object* v_reuseFailAlloc_4556_; 
v_reuseFailAlloc_4556_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4556_, 0, v_a_4549_);
v___x_4554_ = v_reuseFailAlloc_4556_;
goto v_reusejp_4553_;
}
v_reusejp_4553_:
{
lean_object* v___x_4555_; 
v___x_4555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4555_, 0, v___x_4554_);
return v___x_4555_;
}
}
}
else
{
lean_object* v_a_4558_; lean_object* v___x_4559_; uint8_t v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; 
v_a_4558_ = lean_ctor_get(v_a_4548_, 0);
lean_inc(v_a_4558_);
lean_dec_ref_known(v_a_4548_, 1);
v___x_4559_ = lean_unsigned_to_nat(0u);
v___x_4560_ = 1;
v___x_4561_ = lean_task_map(v___f_4536_, v_a_4558_, v___x_4559_, v___x_4560_);
v___x_4562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4562_, 0, v___x_4561_);
return v___x_4562_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed(lean_object* v___f_4563_, lean_object* v_x_4564_, lean_object* v___y_4565_){
_start:
{
lean_object* v_res_4566_; 
v_res_4566_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__1(v___f_4563_, v_x_4564_);
return v_res_4566_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2(lean_object* v___f_4567_, lean_object* v_receiver_4568_){
_start:
{
lean_object* v___x_4570_; uint8_t v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; 
v___x_4570_ = lean_unsigned_to_nat(0u);
v___x_4571_ = 0;
v___x_4572_ = l_Std_CloseableChannel_recv___redArg(v_receiver_4568_);
v___x_4573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4573_, 0, v___x_4572_);
v___x_4574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4574_, 0, v___x_4573_);
v___x_4575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4575_, 0, v___x_4574_);
v___x_4576_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4570_, v___x_4571_, v___x_4575_, v___f_4567_);
return v___x_4576_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed(lean_object* v___f_4577_, lean_object* v_receiver_4578_, lean_object* v___y_4579_){
_start:
{
lean_object* v_res_4580_; 
v_res_4580_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___lam__2(v___f_4577_, v_receiver_4578_);
return v_res_4580_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg(){
_start:
{
lean_object* v___f_4587_; 
v___f_4587_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___closed__2));
return v___f_4587_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg___boxed(lean_object* v___dummy_4588_){
_start:
{
lean_object* v_res_4589_; 
v_res_4589_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg();
return v_res_4589_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_4590_; 
v___x_4590_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___redArg();
return v___x_4590_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited(lean_object* v_00_u03b1_4591_, lean_object* v_inst_4592_){
_start:
{
lean_object* v___x_4593_; 
v___x_4593_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0, &l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0_once, _init_l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___closed__0);
return v___x_4593_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncReadOptionOfInhabited___boxed(lean_object* v_00_u03b1_4594_, lean_object* v_inst_4595_){
_start:
{
lean_object* v_res_4596_; 
v_res_4596_ = l_Std_CloseableChannel_instAsyncReadOptionOfInhabited(v_00_u03b1_4594_, v_inst_4595_);
lean_dec(v_inst_4595_);
return v_res_4596_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1(lean_object* v___f_4598_, lean_object* v_x_4599_){
_start:
{
if (lean_ptr_tag(v_x_4599_) == 0)
{
lean_object* v_a_4601_; lean_object* v___x_4603_; uint8_t v_isShared_4604_; uint8_t v_isSharedCheck_4609_; 
lean_dec_ref(v___f_4598_);
v_a_4601_ = lean_ctor_get(v_x_4599_, 0);
v_isSharedCheck_4609_ = !lean_is_exclusive(v_x_4599_);
if (v_isSharedCheck_4609_ == 0)
{
v___x_4603_ = v_x_4599_;
v_isShared_4604_ = v_isSharedCheck_4609_;
goto v_resetjp_4602_;
}
else
{
lean_inc(v_a_4601_);
lean_dec(v_x_4599_);
v___x_4603_ = lean_box(0);
v_isShared_4604_ = v_isSharedCheck_4609_;
goto v_resetjp_4602_;
}
v_resetjp_4602_:
{
lean_object* v___x_4606_; 
if (v_isShared_4604_ == 0)
{
v___x_4606_ = v___x_4603_;
goto v_reusejp_4605_;
}
else
{
lean_object* v_reuseFailAlloc_4608_; 
v_reuseFailAlloc_4608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4608_, 0, v_a_4601_);
v___x_4606_ = v_reuseFailAlloc_4608_;
goto v_reusejp_4605_;
}
v_reusejp_4605_:
{
lean_object* v___x_4607_; 
v___x_4607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4607_, 0, v___x_4606_);
return v___x_4607_;
}
}
}
else
{
lean_object* v_a_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; uint8_t v___x_4615_; lean_object* v___x_4616_; lean_object* v___x_4617_; 
v_a_4610_ = lean_ctor_get(v_x_4599_, 0);
lean_inc(v_a_4610_);
lean_dec_ref_known(v_x_4599_, 1);
v___x_4611_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1___closed__0));
v___x_4612_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_4612_, 0, lean_box(0));
lean_closure_set(v___x_4612_, 1, lean_box(0));
lean_closure_set(v___x_4612_, 2, lean_box(0));
lean_closure_set(v___x_4612_, 3, v___x_4611_);
lean_closure_set(v___x_4612_, 4, v___f_4598_);
v___x_4613_ = lean_alloc_closure((void*)(l_Except_mapError), 5, 4);
lean_closure_set(v___x_4613_, 0, lean_box(0));
lean_closure_set(v___x_4613_, 1, lean_box(0));
lean_closure_set(v___x_4613_, 2, lean_box(0));
lean_closure_set(v___x_4613_, 3, v___x_4612_);
v___x_4614_ = lean_unsigned_to_nat(0u);
v___x_4615_ = 1;
v___x_4616_ = lean_task_map(v___x_4613_, v_a_4610_, v___x_4614_, v___x_4615_);
v___x_4617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4617_, 0, v___x_4616_);
return v___x_4617_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object* v___f_4618_, lean_object* v_x_4619_, lean_object* v___y_4620_){
_start:
{
lean_object* v_res_4621_; 
v_res_4621_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__1(v___f_4618_, v_x_4619_);
return v_res_4621_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__0(lean_object* v___f_4622_, lean_object* v_receiver_4623_, lean_object* v_x_4624_){
_start:
{
lean_object* v___x_4626_; uint8_t v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; 
v___x_4626_ = lean_unsigned_to_nat(0u);
v___x_4627_ = 0;
v___x_4628_ = l_Std_CloseableChannel_send___redArg(v_receiver_4623_, v_x_4624_);
v___x_4629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4629_, 0, v___x_4628_);
v___x_4630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4630_, 0, v___x_4629_);
v___x_4631_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4626_, v___x_4627_, v___x_4630_, v___f_4622_);
return v___x_4631_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__0___boxed(lean_object* v___f_4632_, lean_object* v_receiver_4633_, lean_object* v_x_4634_, lean_object* v___y_4635_){
_start:
{
lean_object* v_res_4636_; 
v_res_4636_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__0(v___f_4632_, v_receiver_4633_, v_x_4634_);
return v_res_4636_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__2(lean_object* v_x_4637_){
_start:
{
lean_object* v___x_4639_; 
v___x_4639_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_4639_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object* v_x_4640_, lean_object* v___y_4641_){
_start:
{
lean_object* v_res_4642_; 
v_res_4642_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__2(v_x_4640_);
lean_dec_ref(v_x_4640_);
return v_res_4642_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3(lean_object* v___f_4643_, lean_object* v_socket_4644_, lean_object* v_x_4645_, lean_object* v___y_4646_){
_start:
{
lean_object* v___x_4648_; 
v___x_4648_ = lean_apply_3(v___f_4643_, v_socket_4644_, v___y_4646_, lean_box(0));
return v___x_4648_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3___boxed(lean_object* v___f_4649_, lean_object* v_socket_4650_, lean_object* v_x_4651_, lean_object* v___y_4652_, lean_object* v___y_4653_){
_start:
{
lean_object* v_res_4654_; 
v_res_4654_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3(v___f_4649_, v_socket_4650_, v_x_4651_, v___y_4652_);
return v_res_4654_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4(lean_object* v___f_4655_, lean_object* v___x_4656_, lean_object* v_socket_4657_, lean_object* v_data_4658_){
_start:
{
lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; uint8_t v___x_4663_; 
v___x_4660_ = lean_unsigned_to_nat(0u);
v___x_4661_ = lean_array_get_size(v_data_4658_);
v___x_4662_ = lean_box(0);
v___x_4663_ = lean_nat_dec_lt(v___x_4660_, v___x_4661_);
if (v___x_4663_ == 0)
{
lean_object* v___x_4664_; 
lean_dec_ref(v_data_4658_);
lean_dec_ref(v_socket_4657_);
lean_dec_ref(v___x_4656_);
lean_dec_ref(v___f_4655_);
v___x_4664_ = ((lean_object*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_tryRecv_x27___at___00__private_Std_Sync_Channel_0__Std_CloseableChannel_Unbounded_recvSelector_spec__0___redArg___lam__1___closed__3));
return v___x_4664_;
}
else
{
lean_object* v___f_4665_; size_t v___x_4666_; size_t v___x_4667_; lean_object* v___x_346__overap_4668_; lean_object* v___x_4669_; 
v___f_4665_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__3___boxed), 5, 2);
lean_closure_set(v___f_4665_, 0, v___f_4655_);
lean_closure_set(v___f_4665_, 1, v_socket_4657_);
v___x_4666_ = ((size_t)0ULL);
v___x_4667_ = lean_usize_of_nat(v___x_4661_);
v___x_346__overap_4668_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4656_, v___f_4665_, v_data_4658_, v___x_4666_, v___x_4667_, v___x_4662_);
v___x_4669_ = lean_apply_1(v___x_346__overap_4668_, lean_box(0));
return v___x_4669_;
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4___boxed(lean_object* v___f_4670_, lean_object* v___x_4671_, lean_object* v_socket_4672_, lean_object* v_data_4673_, lean_object* v___y_4674_){
_start:
{
lean_object* v_res_4675_; 
v_res_4675_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4(v___f_4670_, v___x_4671_, v_socket_4672_, v_data_4673_);
return v_res_4675_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3(void){
_start:
{
lean_object* v___x_4681_; 
v___x_4681_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_4681_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4(void){
_start:
{
lean_object* v___x_4682_; lean_object* v___f_4683_; lean_object* v___f_4684_; 
v___x_4682_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3);
v___f_4683_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__1));
v___f_4684_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4___boxed), 5, 2);
lean_closure_set(v___f_4684_, 0, v___f_4683_);
lean_closure_set(v___f_4684_, 1, v___x_4682_);
return v___f_4684_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5(void){
_start:
{
lean_object* v___f_4685_; lean_object* v___f_4686_; lean_object* v___f_4687_; lean_object* v___x_4688_; 
v___f_4685_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__2));
v___f_4686_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__4);
v___f_4687_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__1));
v___x_4688_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4688_, 0, v___f_4687_);
lean_ctor_set(v___x_4688_, 1, v___f_4686_);
lean_ctor_set(v___x_4688_, 2, v___f_4685_);
return v___x_4688_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg(){
_start:
{
lean_object* v___x_4690_; 
v___x_4690_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__5);
return v___x_4690_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___boxed(lean_object* v___dummy_4691_){
_start:
{
lean_object* v_res_4692_; 
v_res_4692_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg();
return v_res_4692_;
}
}
static lean_object* _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_4693_; 
v___x_4693_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg();
return v___x_4693_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited(lean_object* v_00_u03b1_4694_, lean_object* v_inst_4695_){
_start:
{
lean_object* v___x_4696_; 
v___x_4696_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___closed__0);
return v___x_4696_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_instAsyncWriteOfInhabited___boxed(lean_object* v_00_u03b1_4697_, lean_object* v_inst_4698_){
_start:
{
lean_object* v_res_4699_; 
v_res_4699_ = l_Std_CloseableChannel_instAsyncWriteOfInhabited(v_00_u03b1_4697_, v_inst_4698_);
lean_dec(v_inst_4698_);
return v_res_4699_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync___redArg(lean_object* v_ch_4700_){
_start:
{
lean_inc_ref(v_ch_4700_);
return v_ch_4700_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync___redArg___boxed(lean_object* v_ch_4701_){
_start:
{
lean_object* v_res_4702_; 
v_res_4702_ = l_Std_CloseableChannel_sync___redArg(v_ch_4701_);
lean_dec_ref(v_ch_4701_);
return v_res_4702_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync(lean_object* v_00_u03b1_4703_, lean_object* v_ch_4704_){
_start:
{
lean_inc_ref(v_ch_4704_);
return v_ch_4704_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_sync___boxed(lean_object* v_00_u03b1_4705_, lean_object* v_ch_4706_){
_start:
{
lean_object* v_res_4707_; 
v_res_4707_ = l_Std_CloseableChannel_sync(v_00_u03b1_4705_, v_ch_4706_);
lean_dec_ref(v_ch_4706_);
return v_res_4707_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new___redArg(lean_object* v_capacity_4708_){
_start:
{
lean_object* v___x_4710_; 
v___x_4710_ = l_Std_CloseableChannel_new___redArg(v_capacity_4708_);
return v___x_4710_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new___redArg___boxed(lean_object* v_capacity_4711_, lean_object* v_a_4712_){
_start:
{
lean_object* v_res_4713_; 
v_res_4713_ = l_Std_CloseableChannel_Sync_new___redArg(v_capacity_4711_);
return v_res_4713_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new(lean_object* v_00_u03b1_4714_, lean_object* v_capacity_4715_){
_start:
{
lean_object* v___x_4717_; 
v___x_4717_ = l_Std_CloseableChannel_new___redArg(v_capacity_4715_);
return v___x_4717_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_new___boxed(lean_object* v_00_u03b1_4718_, lean_object* v_capacity_4719_, lean_object* v_a_4720_){
_start:
{
lean_object* v_res_4721_; 
v_res_4721_ = l_Std_CloseableChannel_Sync_new(v_00_u03b1_4718_, v_capacity_4719_);
return v_res_4721_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_trySend___redArg(lean_object* v_ch_4722_, lean_object* v_v_4723_){
_start:
{
uint8_t v___x_4725_; 
v___x_4725_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4722_, v_v_4723_);
return v___x_4725_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_trySend___redArg___boxed(lean_object* v_ch_4726_, lean_object* v_v_4727_, lean_object* v_a_4728_){
_start:
{
uint8_t v_res_4729_; lean_object* v_r_4730_; 
v_res_4729_ = l_Std_CloseableChannel_Sync_trySend___redArg(v_ch_4726_, v_v_4727_);
v_r_4730_ = lean_box(v_res_4729_);
return v_r_4730_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_trySend(lean_object* v_00_u03b1_4731_, lean_object* v_ch_4732_, lean_object* v_v_4733_){
_start:
{
uint8_t v___x_4735_; 
v___x_4735_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4732_, v_v_4733_);
return v___x_4735_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_trySend___boxed(lean_object* v_00_u03b1_4736_, lean_object* v_ch_4737_, lean_object* v_v_4738_, lean_object* v_a_4739_){
_start:
{
uint8_t v_res_4740_; lean_object* v_r_4741_; 
v_res_4740_ = l_Std_CloseableChannel_Sync_trySend(v_00_u03b1_4736_, v_ch_4737_, v_v_4738_);
v_r_4741_ = lean_box(v_res_4740_);
return v_r_4741_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___redArg(lean_object* v_ch_4742_, lean_object* v_v_4743_){
_start:
{
lean_object* v___x_4745_; lean_object* v___x_4746_; 
v___x_4745_ = l_Std_CloseableChannel_send___redArg(v_ch_4742_, v_v_4743_);
v___x_4746_ = lean_io_wait(v___x_4745_);
if (lean_obj_tag(v___x_4746_) == 0)
{
lean_object* v_a_4747_; lean_object* v___x_4749_; uint8_t v_isShared_4750_; uint8_t v_isSharedCheck_4754_; 
v_a_4747_ = lean_ctor_get(v___x_4746_, 0);
v_isSharedCheck_4754_ = !lean_is_exclusive(v___x_4746_);
if (v_isSharedCheck_4754_ == 0)
{
v___x_4749_ = v___x_4746_;
v_isShared_4750_ = v_isSharedCheck_4754_;
goto v_resetjp_4748_;
}
else
{
lean_inc(v_a_4747_);
lean_dec(v___x_4746_);
v___x_4749_ = lean_box(0);
v_isShared_4750_ = v_isSharedCheck_4754_;
goto v_resetjp_4748_;
}
v_resetjp_4748_:
{
lean_object* v___x_4752_; 
if (v_isShared_4750_ == 0)
{
lean_ctor_set_tag(v___x_4749_, 1);
v___x_4752_ = v___x_4749_;
goto v_reusejp_4751_;
}
else
{
lean_object* v_reuseFailAlloc_4753_; 
v_reuseFailAlloc_4753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4753_, 0, v_a_4747_);
v___x_4752_ = v_reuseFailAlloc_4753_;
goto v_reusejp_4751_;
}
v_reusejp_4751_:
{
return v___x_4752_;
}
}
}
else
{
lean_object* v_a_4755_; lean_object* v___x_4757_; uint8_t v_isShared_4758_; uint8_t v_isSharedCheck_4762_; 
v_a_4755_ = lean_ctor_get(v___x_4746_, 0);
v_isSharedCheck_4762_ = !lean_is_exclusive(v___x_4746_);
if (v_isSharedCheck_4762_ == 0)
{
v___x_4757_ = v___x_4746_;
v_isShared_4758_ = v_isSharedCheck_4762_;
goto v_resetjp_4756_;
}
else
{
lean_inc(v_a_4755_);
lean_dec(v___x_4746_);
v___x_4757_ = lean_box(0);
v_isShared_4758_ = v_isSharedCheck_4762_;
goto v_resetjp_4756_;
}
v_resetjp_4756_:
{
lean_object* v___x_4760_; 
if (v_isShared_4758_ == 0)
{
lean_ctor_set_tag(v___x_4757_, 0);
v___x_4760_ = v___x_4757_;
goto v_reusejp_4759_;
}
else
{
lean_object* v_reuseFailAlloc_4761_; 
v_reuseFailAlloc_4761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4761_, 0, v_a_4755_);
v___x_4760_ = v_reuseFailAlloc_4761_;
goto v_reusejp_4759_;
}
v_reusejp_4759_:
{
return v___x_4760_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___redArg___boxed(lean_object* v_ch_4763_, lean_object* v_v_4764_, lean_object* v_a_4765_){
_start:
{
lean_object* v_res_4766_; 
v_res_4766_ = l_Std_CloseableChannel_Sync_send___redArg(v_ch_4763_, v_v_4764_);
return v_res_4766_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send(lean_object* v_00_u03b1_4767_, lean_object* v_ch_4768_, lean_object* v_v_4769_){
_start:
{
lean_object* v___x_4771_; 
v___x_4771_ = l_Std_CloseableChannel_Sync_send___redArg(v_ch_4768_, v_v_4769_);
return v___x_4771_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_send___boxed(lean_object* v_00_u03b1_4772_, lean_object* v_ch_4773_, lean_object* v_v_4774_, lean_object* v_a_4775_){
_start:
{
lean_object* v_res_4776_; 
v_res_4776_ = l_Std_CloseableChannel_Sync_send(v_00_u03b1_4772_, v_ch_4773_, v_v_4774_);
return v_res_4776_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close___redArg(lean_object* v_ch_4777_){
_start:
{
lean_object* v___x_4779_; 
v___x_4779_ = l_Std_CloseableChannel_close___redArg(v_ch_4777_);
return v___x_4779_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close___redArg___boxed(lean_object* v_ch_4780_, lean_object* v_a_4781_){
_start:
{
lean_object* v_res_4782_; 
v_res_4782_ = l_Std_CloseableChannel_Sync_close___redArg(v_ch_4780_);
return v_res_4782_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close(lean_object* v_00_u03b1_4783_, lean_object* v_ch_4784_){
_start:
{
lean_object* v___x_4786_; 
v___x_4786_ = l_Std_CloseableChannel_close___redArg(v_ch_4784_);
return v___x_4786_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_close___boxed(lean_object* v_00_u03b1_4787_, lean_object* v_ch_4788_, lean_object* v_a_4789_){
_start:
{
lean_object* v_res_4790_; 
v_res_4790_ = l_Std_CloseableChannel_Sync_close(v_00_u03b1_4787_, v_ch_4788_);
return v_res_4790_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_isClosed___redArg(lean_object* v_ch_4791_){
_start:
{
uint8_t v___x_4793_; 
v___x_4793_ = l_Std_CloseableChannel_isClosed___redArg(v_ch_4791_);
return v___x_4793_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_isClosed___redArg___boxed(lean_object* v_ch_4794_, lean_object* v_a_4795_){
_start:
{
uint8_t v_res_4796_; lean_object* v_r_4797_; 
v_res_4796_ = l_Std_CloseableChannel_Sync_isClosed___redArg(v_ch_4794_);
v_r_4797_ = lean_box(v_res_4796_);
return v_r_4797_;
}
}
LEAN_EXPORT uint8_t l_Std_CloseableChannel_Sync_isClosed(lean_object* v_00_u03b1_4798_, lean_object* v_ch_4799_){
_start:
{
uint8_t v___x_4801_; 
v___x_4801_ = l_Std_CloseableChannel_isClosed___redArg(v_ch_4799_);
return v___x_4801_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_isClosed___boxed(lean_object* v_00_u03b1_4802_, lean_object* v_ch_4803_, lean_object* v_a_4804_){
_start:
{
uint8_t v_res_4805_; lean_object* v_r_4806_; 
v_res_4805_ = l_Std_CloseableChannel_Sync_isClosed(v_00_u03b1_4802_, v_ch_4803_);
v_r_4806_ = lean_box(v_res_4805_);
return v_r_4806_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv___redArg(lean_object* v_ch_4807_){
_start:
{
lean_object* v___x_4809_; 
v___x_4809_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4807_);
return v___x_4809_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv___redArg___boxed(lean_object* v_ch_4810_, lean_object* v_a_4811_){
_start:
{
lean_object* v_res_4812_; 
v_res_4812_ = l_Std_CloseableChannel_Sync_tryRecv___redArg(v_ch_4810_);
return v_res_4812_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv(lean_object* v_00_u03b1_4813_, lean_object* v_ch_4814_){
_start:
{
lean_object* v___x_4816_; 
v___x_4816_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4814_);
return v___x_4816_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_tryRecv___boxed(lean_object* v_00_u03b1_4817_, lean_object* v_ch_4818_, lean_object* v_a_4819_){
_start:
{
lean_object* v_res_4820_; 
v_res_4820_ = l_Std_CloseableChannel_Sync_tryRecv(v_00_u03b1_4817_, v_ch_4818_);
return v_res_4820_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv___redArg(lean_object* v_ch_4821_){
_start:
{
lean_object* v___x_4823_; lean_object* v___x_4824_; 
v___x_4823_ = l_Std_CloseableChannel_recv___redArg(v_ch_4821_);
v___x_4824_ = lean_io_wait(v___x_4823_);
return v___x_4824_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv___redArg___boxed(lean_object* v_ch_4825_, lean_object* v_a_4826_){
_start:
{
lean_object* v_res_4827_; 
v_res_4827_ = l_Std_CloseableChannel_Sync_recv___redArg(v_ch_4825_);
return v_res_4827_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv(lean_object* v_00_u03b1_4828_, lean_object* v_ch_4829_){
_start:
{
lean_object* v___x_4831_; 
v___x_4831_ = l_Std_CloseableChannel_Sync_recv___redArg(v_ch_4829_);
return v___x_4831_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_recv___boxed(lean_object* v_00_u03b1_4832_, lean_object* v_ch_4833_, lean_object* v_a_4834_){
_start:
{
lean_object* v_res_4835_; 
v_res_4835_ = l_Std_CloseableChannel_Sync_recv(v_00_u03b1_4832_, v_ch_4833_);
return v_res_4835_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__1(lean_object* v_toPure_4836_, lean_object* v_b_4837_, lean_object* v_f_4838_, lean_object* v_toBind_4839_, lean_object* v___f_4840_, lean_object* v_____do__lift_4841_){
_start:
{
if (!lean_is_scalar(v_____do__lift_4841_))
{
lean_object* v_val_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; 
lean_dec(v_toPure_4836_);
v_val_4843_ = lean_ctor_get(v_____do__lift_4841_, 0);
lean_inc(v_val_4843_);
lean_dec_ref_known(v_____do__lift_4841_, 1);
v___x_4844_ = lean_apply_2(v_f_4838_, v_val_4843_, v_b_4837_);
v___x_4845_ = lean_apply_4(v_toBind_4839_, lean_box(0), lean_box(0), v___x_4844_, v___f_4840_);
return v___x_4845_;
}
else
{
lean_object* v___x_4842_; 
lean_dec(v___f_4840_);
lean_dec(v_toBind_4839_);
lean_dec(v_f_4838_);
v___x_4842_ = lean_apply_2(v_toPure_4836_, lean_box(0), v_b_4837_);
return v___x_4842_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(lean_object* v_inst_4846_, lean_object* v_inst_4847_, lean_object* v_ch_4848_, lean_object* v_f_4849_, lean_object* v_b_4850_){
_start:
{
lean_object* v_toApplicative_4851_; lean_object* v_toBind_4852_; lean_object* v_toPure_4853_; lean_object* v___x_4854_; lean_object* v___x_4855_; lean_object* v___f_4856_; lean_object* v___f_4857_; lean_object* v___x_4858_; 
v_toApplicative_4851_ = lean_ctor_get(v_inst_4846_, 0);
v_toBind_4852_ = lean_ctor_get(v_inst_4846_, 1);
lean_inc_n(v_toBind_4852_, 2);
v_toPure_4853_ = lean_ctor_get(v_toApplicative_4851_, 1);
lean_inc_n(v_toPure_4853_, 2);
lean_inc_ref(v_ch_4848_);
v___x_4854_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_Sync_recv___boxed), 3, 2);
lean_closure_set(v___x_4854_, 0, lean_box(0));
lean_closure_set(v___x_4854_, 1, v_ch_4848_);
lean_inc(v_inst_4847_);
v___x_4855_ = lean_apply_2(v_inst_4847_, lean_box(0), v___x_4854_);
lean_inc(v_f_4849_);
v___f_4856_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_4856_, 0, v_toPure_4853_);
lean_closure_set(v___f_4856_, 1, v_inst_4846_);
lean_closure_set(v___f_4856_, 2, v_inst_4847_);
lean_closure_set(v___f_4856_, 3, v_ch_4848_);
lean_closure_set(v___f_4856_, 4, v_f_4849_);
v___f_4857_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__1), 6, 5);
lean_closure_set(v___f_4857_, 0, v_toPure_4853_);
lean_closure_set(v___f_4857_, 1, v_b_4850_);
lean_closure_set(v___f_4857_, 2, v_f_4849_);
lean_closure_set(v___f_4857_, 3, v_toBind_4852_);
lean_closure_set(v___f_4857_, 4, v___f_4856_);
v___x_4858_ = lean_apply_4(v_toBind_4852_, lean_box(0), lean_box(0), v___x_4855_, v___f_4857_);
return v___x_4858_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg___lam__0(lean_object* v_toPure_4859_, lean_object* v_inst_4860_, lean_object* v_inst_4861_, lean_object* v_ch_4862_, lean_object* v_f_4863_, lean_object* v_____do__lift_4864_){
_start:
{
if (lean_ptr_tag(v_____do__lift_4864_) == 0)
{
lean_object* v_a_4865_; lean_object* v___x_4866_; 
lean_dec(v_f_4863_);
lean_dec_ref(v_ch_4862_);
lean_dec(v_inst_4861_);
lean_dec_ref(v_inst_4860_);
v_a_4865_ = lean_ctor_get(v_____do__lift_4864_, 0);
lean_inc(v_a_4865_);
lean_dec_ref_known(v_____do__lift_4864_, 1);
v___x_4866_ = lean_apply_2(v_toPure_4859_, lean_box(0), v_a_4865_);
return v___x_4866_;
}
else
{
lean_object* v_a_4867_; lean_object* v___x_4868_; 
lean_dec(v_toPure_4859_);
v_a_4867_ = lean_ctor_get(v_____do__lift_4864_, 0);
lean_inc(v_a_4867_);
lean_dec_ref_known(v_____do__lift_4864_, 1);
v___x_4868_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4860_, v_inst_4861_, v_ch_4862_, v_f_4863_, v_a_4867_);
return v___x_4868_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn(lean_object* v_m_4869_, lean_object* v_00_u03b1_4870_, lean_object* v_00_u03b2_4871_, lean_object* v_inst_4872_, lean_object* v_inst_4873_, lean_object* v_ch_4874_, lean_object* v_f_4875_, lean_object* v_b_4876_){
_start:
{
lean_object* v___x_4877_; 
v___x_4877_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4872_, v_inst_4873_, v_ch_4874_, v_f_4875_, v_b_4876_);
return v___x_4877_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___private__1___redArg(lean_object* v_inst_4878_, lean_object* v_inst_4879_, lean_object* v_ch_4880_, lean_object* v_b_4881_, lean_object* v_f_4882_){
_start:
{
lean_object* v___x_4883_; 
v___x_4883_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4878_, v_inst_4879_, v_ch_4880_, v_f_4882_, v_b_4881_);
return v___x_4883_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___private__1(lean_object* v_m_4884_, lean_object* v_00_u03b1_4885_, lean_object* v_inst_4886_, lean_object* v_inst_4887_, lean_object* v_00_u03b2_4888_, lean_object* v_ch_4889_, lean_object* v_b_4890_, lean_object* v_f_4891_){
_start:
{
lean_object* v___x_4892_; 
v___x_4892_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4886_, v_inst_4887_, v_ch_4889_, v_f_4891_, v_b_4890_);
return v___x_4892_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object* v_inst_4893_, lean_object* v_inst_4894_, lean_object* v_00_u03b2_4895_, lean_object* v_ch_4896_, lean_object* v_b_4897_, lean_object* v_f_4898_){
_start:
{
lean_object* v___x_4899_; 
v___x_4899_ = l___private_Std_Sync_Channel_0__Std_CloseableChannel_Sync_forIn___redArg(v_inst_4893_, v_inst_4894_, v_ch_4896_, v_f_4898_, v_b_4897_);
return v___x_4899_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg(lean_object* v_inst_4900_, lean_object* v_inst_4901_){
_start:
{
lean_object* v___f_4902_; 
v___f_4902_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 6, 2);
lean_closure_set(v___f_4902_, 0, v_inst_4900_);
lean_closure_set(v___f_4902_, 1, v_inst_4901_);
return v___f_4902_;
}
}
LEAN_EXPORT lean_object* l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO(lean_object* v_m_4903_, lean_object* v_00_u03b1_4904_, lean_object* v_inst_4905_, lean_object* v_inst_4906_){
_start:
{
lean_object* v___f_4907_; 
v___f_4907_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_Sync_instForInOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 6, 2);
lean_closure_set(v___f_4907_, 0, v_inst_4905_);
lean_closure_set(v___f_4907_, 1, v_inst_4906_);
return v___f_4907_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_new___redArg(lean_object* v_capacity_4908_){
_start:
{
lean_object* v___x_4910_; 
v___x_4910_ = l_Std_CloseableChannel_new___redArg(v_capacity_4908_);
return v___x_4910_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_new___redArg___boxed(lean_object* v_capacity_4911_, lean_object* v_a_4912_){
_start:
{
lean_object* v_res_4913_; 
v_res_4913_ = l_Std_Channel_new___redArg(v_capacity_4911_);
return v_res_4913_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_new(lean_object* v_00_u03b1_4914_, lean_object* v_capacity_4915_){
_start:
{
lean_object* v___x_4917_; 
v___x_4917_ = l_Std_CloseableChannel_new___redArg(v_capacity_4915_);
return v___x_4917_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_new___boxed(lean_object* v_00_u03b1_4918_, lean_object* v_capacity_4919_, lean_object* v_a_4920_){
_start:
{
lean_object* v_res_4921_; 
v_res_4921_ = l_Std_Channel_new(v_00_u03b1_4918_, v_capacity_4919_);
return v_res_4921_;
}
}
LEAN_EXPORT uint8_t l_Std_Channel_trySend___redArg(lean_object* v_ch_4922_, lean_object* v_v_4923_){
_start:
{
uint8_t v___x_4925_; 
v___x_4925_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4922_, v_v_4923_);
return v___x_4925_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_trySend___redArg___boxed(lean_object* v_ch_4926_, lean_object* v_v_4927_, lean_object* v_a_4928_){
_start:
{
uint8_t v_res_4929_; lean_object* v_r_4930_; 
v_res_4929_ = l_Std_Channel_trySend___redArg(v_ch_4926_, v_v_4927_);
v_r_4930_ = lean_box(v_res_4929_);
return v_r_4930_;
}
}
LEAN_EXPORT uint8_t l_Std_Channel_trySend(lean_object* v_00_u03b1_4931_, lean_object* v_ch_4932_, lean_object* v_v_4933_){
_start:
{
uint8_t v___x_4935_; 
v___x_4935_ = l_Std_CloseableChannel_trySend___redArg(v_ch_4932_, v_v_4933_);
return v___x_4935_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_trySend___boxed(lean_object* v_00_u03b1_4936_, lean_object* v_ch_4937_, lean_object* v_v_4938_, lean_object* v_a_4939_){
_start:
{
uint8_t v_res_4940_; lean_object* v_r_4941_; 
v_res_4940_ = l_Std_Channel_trySend(v_00_u03b1_4936_, v_ch_4937_, v_v_4938_);
v_r_4941_ = lean_box(v_res_4940_);
return v_r_4941_;
}
}
static lean_object* _init_l_panic___at___00Std_Channel_send_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4942_; lean_object* v___x_4943_; 
v___x_4942_ = lean_box(0);
v___x_4943_ = lean_task_pure(v___x_4942_);
return v___x_4943_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Channel_send_spec__0(lean_object* v_msg_4944_){
_start:
{
lean_object* v___x_4946_; lean_object* v___x_4947_; lean_object* v___x_4948_; lean_object* v___x_119__overap_4949_; lean_object* v___x_4950_; 
v___x_4946_ = l_instMonadBaseIO;
v___x_4947_ = lean_obj_once(&l_panic___at___00Std_Channel_send_spec__0___closed__0, &l_panic___at___00Std_Channel_send_spec__0___closed__0_once, _init_l_panic___at___00Std_Channel_send_spec__0___closed__0);
v___x_4948_ = l_instInhabitedOfMonad___redArg(v___x_4946_, v___x_4947_);
v___x_119__overap_4949_ = lean_panic_fn_borrowed(v___x_4948_, v_msg_4944_);
lean_dec(v___x_4948_);
v___x_4950_ = lean_apply_1(v___x_119__overap_4949_, lean_box(0));
return v___x_4950_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Channel_send_spec__0___boxed(lean_object* v_msg_4951_, lean_object* v___y_4952_){
_start:
{
lean_object* v_res_4953_; 
v_res_4953_ = l_panic___at___00Std_Channel_send_spec__0(v_msg_4951_);
return v_res_4953_;
}
}
static lean_object* _init_l_Std_Channel_send___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; lean_object* v___x_4960_; lean_object* v___x_4961_; lean_object* v___x_4962_; 
v___x_4957_ = ((lean_object*)(l_Std_Channel_send___redArg___lam__0___closed__2));
v___x_4958_ = lean_unsigned_to_nat(21u);
v___x_4959_ = lean_unsigned_to_nat(872u);
v___x_4960_ = ((lean_object*)(l_Std_Channel_send___redArg___lam__0___closed__1));
v___x_4961_ = ((lean_object*)(l_Std_Channel_send___redArg___lam__0___closed__0));
v___x_4962_ = l_mkPanicMessageWithDecl(v___x_4961_, v___x_4960_, v___x_4959_, v___x_4958_, v___x_4957_);
return v___x_4962_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___lam__0(lean_object* v_x_4963_){
_start:
{
if (lean_ptr_tag(v_x_4963_) == 0)
{
lean_object* v___x_4965_; lean_object* v___x_4966_; 
v___x_4965_ = lean_obj_once(&l_Std_Channel_send___redArg___lam__0___closed__3, &l_Std_Channel_send___redArg___lam__0___closed__3_once, _init_l_Std_Channel_send___redArg___lam__0___closed__3);
v___x_4966_ = l_panic___at___00Std_Channel_send_spec__0(v___x_4965_);
return v___x_4966_;
}
else
{
lean_object* v___x_4967_; 
v___x_4967_ = lean_obj_once(&l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0, &l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0_once, _init_l_Std_CloseableChannel_forAsync___redArg___lam__0___closed__0);
return v___x_4967_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___lam__0___boxed(lean_object* v_x_4968_, lean_object* v___y_4969_){
_start:
{
lean_object* v_res_4970_; 
v_res_4970_ = l_Std_Channel_send___redArg___lam__0(v_x_4968_);
lean_dec_ref(v_x_4968_);
return v_res_4970_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg(lean_object* v_ch_4972_, lean_object* v_v_4973_){
_start:
{
lean_object* v___f_4975_; lean_object* v___x_4976_; lean_object* v___x_4977_; uint8_t v___x_4978_; lean_object* v___x_4979_; 
v___f_4975_ = ((lean_object*)(l_Std_Channel_send___redArg___closed__0));
v___x_4976_ = l_Std_CloseableChannel_send___redArg(v_ch_4972_, v_v_4973_);
v___x_4977_ = lean_unsigned_to_nat(0u);
v___x_4978_ = 1;
v___x_4979_ = lean_io_bind_task(v___x_4976_, v___f_4975_, v___x_4977_, v___x_4978_);
return v___x_4979_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___redArg___boxed(lean_object* v_ch_4980_, lean_object* v_v_4981_, lean_object* v_a_4982_){
_start:
{
lean_object* v_res_4983_; 
v_res_4983_ = l_Std_Channel_send___redArg(v_ch_4980_, v_v_4981_);
return v_res_4983_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send(lean_object* v_00_u03b1_4984_, lean_object* v_ch_4985_, lean_object* v_v_4986_){
_start:
{
lean_object* v___x_4988_; 
v___x_4988_ = l_Std_Channel_send___redArg(v_ch_4985_, v_v_4986_);
return v___x_4988_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_send___boxed(lean_object* v_00_u03b1_4989_, lean_object* v_ch_4990_, lean_object* v_v_4991_, lean_object* v_a_4992_){
_start:
{
lean_object* v_res_4993_; 
v_res_4993_ = l_Std_Channel_send(v_00_u03b1_4989_, v_ch_4990_, v_v_4991_);
return v_res_4993_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___redArg(lean_object* v_ch_4994_){
_start:
{
lean_object* v___x_4996_; 
v___x_4996_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_4994_);
return v___x_4996_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___redArg___boxed(lean_object* v_ch_4997_, lean_object* v_a_4998_){
_start:
{
lean_object* v_res_4999_; 
v_res_4999_ = l_Std_Channel_tryRecv___redArg(v_ch_4997_);
return v_res_4999_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv(lean_object* v_00_u03b1_5000_, lean_object* v_ch_5001_){
_start:
{
lean_object* v___x_5003_; 
v___x_5003_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_5001_);
return v___x_5003_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_tryRecv___boxed(lean_object* v_00_u03b1_5004_, lean_object* v_ch_5005_, lean_object* v_a_5006_){
_start:
{
lean_object* v_res_5007_; 
v_res_5007_ = l_Std_Channel_tryRecv(v_00_u03b1_5004_, v_ch_5005_);
return v_res_5007_;
}
}
static lean_object* _init_l_Std_Channel_recv___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_5009_; lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; lean_object* v___x_5014_; 
v___x_5009_ = ((lean_object*)(l_Std_Channel_send___redArg___lam__0___closed__2));
v___x_5010_ = lean_unsigned_to_nat(16u);
v___x_5011_ = lean_unsigned_to_nat(883u);
v___x_5012_ = ((lean_object*)(l_Std_Channel_recv___redArg___lam__0___closed__0));
v___x_5013_ = ((lean_object*)(l_Std_Channel_send___redArg___lam__0___closed__0));
v___x_5014_ = l_mkPanicMessageWithDecl(v___x_5013_, v___x_5012_, v___x_5011_, v___x_5010_, v___x_5009_);
return v___x_5014_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___lam__0(lean_object* v___x_5015_, lean_object* v_x_5016_){
_start:
{
if (!lean_is_scalar(v_x_5016_))
{
lean_object* v_val_5021_; lean_object* v___x_5022_; 
v_val_5021_ = lean_ctor_get(v_x_5016_, 0);
lean_inc(v_val_5021_);
lean_dec_ref_known(v_x_5016_, 1);
v___x_5022_ = lean_task_pure(v_val_5021_);
return v___x_5022_;
}
else
{
lean_object* v___x_5018_; lean_object* v___x_121__overap_5019_; lean_object* v___x_5020_; 
v___x_5018_ = lean_obj_once(&l_Std_Channel_recv___redArg___lam__0___closed__1, &l_Std_Channel_recv___redArg___lam__0___closed__1_once, _init_l_Std_Channel_recv___redArg___lam__0___closed__1);
v___x_121__overap_5019_ = l_panic___redArg(v___x_5015_, v___x_5018_);
v___x_5020_ = lean_apply_1(v___x_121__overap_5019_, lean_box(0));
return v___x_5020_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___lam__0___boxed(lean_object* v___x_5023_, lean_object* v_x_5024_, lean_object* v___y_5025_){
_start:
{
lean_object* v_res_5026_; 
v_res_5026_ = l_Std_Channel_recv___redArg___lam__0(v___x_5023_, v_x_5024_);
lean_dec(v___x_5023_);
return v_res_5026_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg(lean_object* v_inst_5027_, lean_object* v_ch_5028_){
_start:
{
lean_object* v___x_5030_; lean_object* v___x_5031_; lean_object* v___x_5032_; lean_object* v___f_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; uint8_t v___x_5036_; lean_object* v___x_5037_; 
v___x_5030_ = l_instMonadBaseIO;
v___x_5031_ = lean_task_pure(v_inst_5027_);
v___x_5032_ = l_instInhabitedOfMonad___redArg(v___x_5030_, v___x_5031_);
v___f_5033_ = lean_alloc_closure((void*)(l_Std_Channel_recv___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_5033_, 0, v___x_5032_);
v___x_5034_ = l_Std_CloseableChannel_recv___redArg(v_ch_5028_);
v___x_5035_ = lean_unsigned_to_nat(0u);
v___x_5036_ = 1;
v___x_5037_ = lean_io_bind_task(v___x_5034_, v___f_5033_, v___x_5035_, v___x_5036_);
return v___x_5037_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___redArg___boxed(lean_object* v_inst_5038_, lean_object* v_ch_5039_, lean_object* v_a_5040_){
_start:
{
lean_object* v_res_5041_; 
v_res_5041_ = l_Std_Channel_recv___redArg(v_inst_5038_, v_ch_5039_);
return v_res_5041_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv(lean_object* v_00_u03b1_5042_, lean_object* v_inst_5043_, lean_object* v_ch_5044_){
_start:
{
lean_object* v___x_5046_; 
v___x_5046_ = l_Std_Channel_recv___redArg(v_inst_5043_, v_ch_5044_);
return v___x_5046_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recv___boxed(lean_object* v_00_u03b1_5047_, lean_object* v_inst_5048_, lean_object* v_ch_5049_, lean_object* v_a_5050_){
_start:
{
lean_object* v_res_5051_; 
v_res_5051_ = l_Std_Channel_recv(v_00_u03b1_5047_, v_inst_5048_, v_ch_5049_);
return v_res_5051_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__0(lean_object* v_ch_5052_){
_start:
{
lean_object* v___x_5054_; lean_object* v___x_5055_; lean_object* v___x_5056_; 
v___x_5054_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_5052_);
v___x_5055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5055_, 0, v___x_5054_);
v___x_5056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5056_, 0, v___x_5055_);
return v___x_5056_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__0___boxed(lean_object* v_ch_5057_, lean_object* v___y_5058_){
_start:
{
lean_object* v_res_5059_; 
v_res_5059_ = l_Std_Channel_recvSelector___redArg___lam__0(v_ch_5057_);
return v_res_5059_;
}
}
static lean_object* _init_l_Std_Channel_recvSelector___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_5063_; lean_object* v___x_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___x_5068_; 
v___x_5063_ = ((lean_object*)(l_Std_Channel_recvSelector___redArg___lam__1___closed__2));
v___x_5064_ = lean_unsigned_to_nat(14u);
v___x_5065_ = lean_unsigned_to_nat(22u);
v___x_5066_ = ((lean_object*)(l_Std_Channel_recvSelector___redArg___lam__1___closed__1));
v___x_5067_ = ((lean_object*)(l_Std_Channel_recvSelector___redArg___lam__1___closed__0));
v___x_5068_ = l_mkPanicMessageWithDecl(v___x_5067_, v___x_5066_, v___x_5065_, v___x_5064_, v___x_5063_);
return v___x_5068_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__1(lean_object* v_promise_5069_, lean_object* v_inst_5070_, lean_object* v_x_5071_){
_start:
{
lean_object* v___y_5074_; lean_object* v___y_5078_; 
if (!lean_is_scalar(v_x_5071_))
{
lean_object* v_val_5082_; 
v_val_5082_ = lean_ctor_get(v_x_5071_, 0);
lean_inc(v_val_5082_);
lean_dec_ref_known(v_x_5071_, 1);
if (lean_obj_tag(v_val_5082_) == 0)
{
lean_object* v_a_5083_; lean_object* v___x_5085_; uint8_t v_isShared_5086_; uint8_t v_isSharedCheck_5090_; 
v_a_5083_ = lean_ctor_get(v_val_5082_, 0);
v_isSharedCheck_5090_ = !lean_is_exclusive(v_val_5082_);
if (v_isSharedCheck_5090_ == 0)
{
v___x_5085_ = v_val_5082_;
v_isShared_5086_ = v_isSharedCheck_5090_;
goto v_resetjp_5084_;
}
else
{
lean_inc(v_a_5083_);
lean_dec(v_val_5082_);
v___x_5085_ = lean_box(0);
v_isShared_5086_ = v_isSharedCheck_5090_;
goto v_resetjp_5084_;
}
v_resetjp_5084_:
{
lean_object* v___x_5088_; 
if (v_isShared_5086_ == 0)
{
v___x_5088_ = v___x_5085_;
goto v_reusejp_5087_;
}
else
{
lean_object* v_reuseFailAlloc_5089_; 
v_reuseFailAlloc_5089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5089_, 0, v_a_5083_);
v___x_5088_ = v_reuseFailAlloc_5089_;
goto v_reusejp_5087_;
}
v_reusejp_5087_:
{
v___y_5074_ = v___x_5088_;
goto v___jp_5073_;
}
}
}
else
{
lean_object* v_a_5091_; 
v_a_5091_ = lean_ctor_get(v_val_5082_, 0);
lean_inc(v_a_5091_);
lean_dec_ref_known(v_val_5082_, 1);
if (!lean_is_scalar(v_a_5091_))
{
lean_object* v_val_5094_; 
v_val_5094_ = lean_ctor_get(v_a_5091_, 0);
lean_inc(v_val_5094_);
lean_dec_ref_known(v_a_5091_, 1);
v___y_5078_ = v_val_5094_;
goto v___jp_5077_;
}
else
{
lean_object* v___x_5092_; lean_object* v___x_5093_; 
v___x_5092_ = lean_obj_once(&l_Std_Channel_recvSelector___redArg___lam__1___closed__3, &l_Std_Channel_recvSelector___redArg___lam__1___closed__3_once, _init_l_Std_Channel_recvSelector___redArg___lam__1___closed__3);
v___x_5093_ = l_panic___redArg(v_inst_5070_, v___x_5092_);
v___y_5078_ = v___x_5093_;
goto v___jp_5077_;
}
}
}
else
{
lean_object* v___x_5080_; lean_object* v___x_5081_; 
v___x_5080_ = lean_box(0);
v___x_5081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5081_, 0, v___x_5080_);
return v___x_5081_;
}
v___jp_5073_:
{
lean_object* v___x_5075_; lean_object* v___x_5076_; 
v___x_5075_ = lean_io_promise_resolve(v___y_5074_, v_promise_5069_);
v___x_5076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5076_, 0, v___x_5075_);
return v___x_5076_;
}
v___jp_5077_:
{
lean_object* v___x_5079_; 
v___x_5079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5079_, 0, v___y_5078_);
v___y_5074_ = v___x_5079_;
goto v___jp_5073_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__1___boxed(lean_object* v_promise_5095_, lean_object* v_inst_5096_, lean_object* v_x_5097_, lean_object* v___y_5098_){
_start:
{
lean_object* v_res_5099_; 
v_res_5099_ = l_Std_Channel_recvSelector___redArg___lam__1(v_promise_5095_, v_inst_5096_, v_x_5097_);
lean_dec(v_inst_5096_);
lean_dec(v_promise_5095_);
return v_res_5099_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__2(lean_object* v_a_5100_, lean_object* v___f_5101_, lean_object* v_x_5102_){
_start:
{
lean_object* v_val_5105_; 
if (lean_ptr_tag(v_x_5102_) == 0)
{
lean_object* v___x_5107_; 
lean_dec_ref(v___f_5101_);
v___x_5107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5107_, 0, v_x_5102_);
return v___x_5107_;
}
else
{
lean_object* v___x_5109_; uint8_t v_isShared_5110_; uint8_t v_isSharedCheck_5123_; 
v_isSharedCheck_5123_ = !lean_is_exclusive(v_x_5102_);
if (v_isSharedCheck_5123_ == 0)
{
lean_object* v_unused_5124_; 
v_unused_5124_ = lean_ctor_get(v_x_5102_, 0);
lean_dec(v_unused_5124_);
v___x_5109_ = v_x_5102_;
v_isShared_5110_ = v_isSharedCheck_5123_;
goto v_resetjp_5108_;
}
else
{
lean_dec(v_x_5102_);
v___x_5109_ = lean_box(0);
v_isShared_5110_ = v_isSharedCheck_5123_;
goto v_resetjp_5108_;
}
v_resetjp_5108_:
{
lean_object* v___x_5111_; lean_object* v___x_5112_; uint8_t v___x_5113_; lean_object* v___x_5114_; 
v___x_5111_ = lean_io_promise_result_opt(v_a_5100_);
v___x_5112_ = lean_unsigned_to_nat(0u);
v___x_5113_ = 1;
v___x_5114_ = l_EIO_chainTask___redArg(v___x_5111_, v___f_5101_, v___x_5112_, v___x_5113_);
if (lean_ptr_tag(v___x_5114_) == 0)
{
lean_object* v_a_5115_; lean_object* v___x_5117_; 
v_a_5115_ = lean_ctor_get(v___x_5114_, 0);
lean_inc(v_a_5115_);
lean_dec_ref_known(v___x_5114_, 1);
if (v_isShared_5110_ == 0)
{
lean_ctor_set(v___x_5109_, 0, v_a_5115_);
v___x_5117_ = v___x_5109_;
goto v_reusejp_5116_;
}
else
{
lean_object* v_reuseFailAlloc_5118_; 
v_reuseFailAlloc_5118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5118_, 0, v_a_5115_);
v___x_5117_ = v_reuseFailAlloc_5118_;
goto v_reusejp_5116_;
}
v_reusejp_5116_:
{
v_val_5105_ = v___x_5117_;
goto v___jp_5104_;
}
}
else
{
lean_object* v_a_5119_; lean_object* v___x_5121_; 
v_a_5119_ = lean_ctor_get(v___x_5114_, 0);
lean_inc(v_a_5119_);
lean_dec_ref_known(v___x_5114_, 1);
if (v_isShared_5110_ == 0)
{
lean_ctor_set_tag(v___x_5109_, 0);
lean_ctor_set(v___x_5109_, 0, v_a_5119_);
v___x_5121_ = v___x_5109_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v_a_5119_);
v___x_5121_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
v_val_5105_ = v___x_5121_;
goto v___jp_5104_;
}
}
}
}
v___jp_5104_:
{
lean_object* v___x_5106_; 
v___x_5106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5106_, 0, v_val_5105_);
return v___x_5106_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__2___boxed(lean_object* v_a_5125_, lean_object* v___f_5126_, lean_object* v_x_5127_, lean_object* v___y_5128_){
_start:
{
lean_object* v_res_5129_; 
v_res_5129_ = l_Std_Channel_recvSelector___redArg___lam__2(v_a_5125_, v___f_5126_, v_x_5127_);
lean_dec(v_a_5125_);
return v_res_5129_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__3(lean_object* v___f_5130_, lean_object* v_finished_5131_, lean_object* v_registerFn_5132_, lean_object* v_x_5133_){
_start:
{
if (lean_ptr_tag(v_x_5133_) == 0)
{
lean_object* v_a_5135_; lean_object* v___x_5137_; uint8_t v_isShared_5138_; uint8_t v_isSharedCheck_5143_; 
lean_dec_ref(v_registerFn_5132_);
lean_dec(v_finished_5131_);
lean_dec_ref(v___f_5130_);
v_a_5135_ = lean_ctor_get(v_x_5133_, 0);
v_isSharedCheck_5143_ = !lean_is_exclusive(v_x_5133_);
if (v_isSharedCheck_5143_ == 0)
{
v___x_5137_ = v_x_5133_;
v_isShared_5138_ = v_isSharedCheck_5143_;
goto v_resetjp_5136_;
}
else
{
lean_inc(v_a_5135_);
lean_dec(v_x_5133_);
v___x_5137_ = lean_box(0);
v_isShared_5138_ = v_isSharedCheck_5143_;
goto v_resetjp_5136_;
}
v_resetjp_5136_:
{
lean_object* v___x_5140_; 
if (v_isShared_5138_ == 0)
{
v___x_5140_ = v___x_5137_;
goto v_reusejp_5139_;
}
else
{
lean_object* v_reuseFailAlloc_5142_; 
v_reuseFailAlloc_5142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5142_, 0, v_a_5135_);
v___x_5140_ = v_reuseFailAlloc_5142_;
goto v_reusejp_5139_;
}
v_reusejp_5139_:
{
lean_object* v___x_5141_; 
v___x_5141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5141_, 0, v___x_5140_);
return v___x_5141_;
}
}
}
else
{
lean_object* v_a_5144_; lean_object* v___f_5145_; lean_object* v___x_5146_; lean_object* v___x_5147_; uint8_t v___x_5148_; lean_object* v___x_5149_; lean_object* v___x_5150_; 
v_a_5144_ = lean_ctor_get(v_x_5133_, 0);
lean_inc_n(v_a_5144_, 2);
lean_dec_ref_known(v_x_5133_, 1);
v___f_5145_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_5145_, 0, v_a_5144_);
lean_closure_set(v___f_5145_, 1, v___f_5130_);
v___x_5146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5146_, 0, v_finished_5131_);
lean_ctor_set(v___x_5146_, 1, v_a_5144_);
v___x_5147_ = lean_unsigned_to_nat(0u);
v___x_5148_ = 0;
v___x_5149_ = lean_apply_2(v_registerFn_5132_, v___x_5146_, lean_box(0));
v___x_5150_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5147_, v___x_5148_, v___x_5149_, v___f_5145_);
return v___x_5150_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__3___boxed(lean_object* v___f_5151_, lean_object* v_finished_5152_, lean_object* v_registerFn_5153_, lean_object* v_x_5154_, lean_object* v___y_5155_){
_start:
{
lean_object* v_res_5156_; 
v_res_5156_ = l_Std_Channel_recvSelector___redArg___lam__3(v___f_5151_, v_finished_5152_, v_registerFn_5153_, v_x_5154_);
return v_res_5156_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__4(lean_object* v_inst_5157_, lean_object* v_registerFn_5158_, lean_object* v_waiter_5159_){
_start:
{
lean_object* v_finished_5161_; lean_object* v_promise_5162_; lean_object* v___f_5163_; lean_object* v___f_5164_; lean_object* v___x_5165_; uint8_t v___x_5166_; lean_object* v___x_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; 
v_finished_5161_ = lean_ctor_get(v_waiter_5159_, 0);
lean_inc(v_finished_5161_);
v_promise_5162_ = lean_ctor_get(v_waiter_5159_, 1);
lean_inc(v_promise_5162_);
lean_dec_ref(v_waiter_5159_);
v___f_5163_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_5163_, 0, v_promise_5162_);
lean_closure_set(v___f_5163_, 1, v_inst_5157_);
v___f_5164_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_5164_, 0, v___f_5163_);
lean_closure_set(v___f_5164_, 1, v_finished_5161_);
lean_closure_set(v___f_5164_, 2, v_registerFn_5158_);
v___x_5165_ = lean_unsigned_to_nat(0u);
v___x_5166_ = 0;
v___x_5167_ = lean_io_promise_new();
v___x_5168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5168_, 0, v___x_5167_);
v___x_5169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5169_, 0, v___x_5168_);
v___x_5170_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5165_, v___x_5166_, v___x_5169_, v___f_5164_);
return v___x_5170_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg___lam__4___boxed(lean_object* v_inst_5171_, lean_object* v_registerFn_5172_, lean_object* v_waiter_5173_, lean_object* v___y_5174_){
_start:
{
lean_object* v_res_5175_; 
v_res_5175_ = l_Std_Channel_recvSelector___redArg___lam__4(v_inst_5171_, v_registerFn_5172_, v_waiter_5173_);
return v_res_5175_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector___redArg(lean_object* v_inst_5176_, lean_object* v_ch_5177_){
_start:
{
lean_object* v_sel_5178_; lean_object* v_registerFn_5179_; lean_object* v_unregisterFn_5180_; lean_object* v___x_5182_; uint8_t v_isShared_5183_; uint8_t v_isSharedCheck_5189_; 
lean_inc_ref(v_ch_5177_);
v_sel_5178_ = l_Std_CloseableChannel_recvSelector___redArg(v_ch_5177_);
v_registerFn_5179_ = lean_ctor_get(v_sel_5178_, 1);
v_unregisterFn_5180_ = lean_ctor_get(v_sel_5178_, 2);
v_isSharedCheck_5189_ = !lean_is_exclusive(v_sel_5178_);
if (v_isSharedCheck_5189_ == 0)
{
lean_object* v_unused_5190_; 
v_unused_5190_ = lean_ctor_get(v_sel_5178_, 0);
lean_dec(v_unused_5190_);
v___x_5182_ = v_sel_5178_;
v_isShared_5183_ = v_isSharedCheck_5189_;
goto v_resetjp_5181_;
}
else
{
lean_inc(v_unregisterFn_5180_);
lean_inc(v_registerFn_5179_);
lean_dec(v_sel_5178_);
v___x_5182_ = lean_box(0);
v_isShared_5183_ = v_isSharedCheck_5189_;
goto v_resetjp_5181_;
}
v_resetjp_5181_:
{
lean_object* v___f_5184_; lean_object* v___f_5185_; lean_object* v___x_5187_; 
v___f_5184_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5184_, 0, v_ch_5177_);
v___f_5185_ = lean_alloc_closure((void*)(l_Std_Channel_recvSelector___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_5185_, 0, v_inst_5176_);
lean_closure_set(v___f_5185_, 1, v_registerFn_5179_);
if (v_isShared_5183_ == 0)
{
lean_ctor_set(v___x_5182_, 1, v___f_5185_);
lean_ctor_set(v___x_5182_, 0, v___f_5184_);
v___x_5187_ = v___x_5182_;
goto v_reusejp_5186_;
}
else
{
lean_object* v_reuseFailAlloc_5188_; 
v_reuseFailAlloc_5188_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5188_, 0, v___f_5184_);
lean_ctor_set(v_reuseFailAlloc_5188_, 1, v___f_5185_);
lean_ctor_set(v_reuseFailAlloc_5188_, 2, v_unregisterFn_5180_);
v___x_5187_ = v_reuseFailAlloc_5188_;
goto v_reusejp_5186_;
}
v_reusejp_5186_:
{
return v___x_5187_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_recvSelector(lean_object* v_00_u03b1_5191_, lean_object* v_inst_5192_, lean_object* v_ch_5193_){
_start:
{
lean_object* v___x_5194_; 
v___x_5194_ = l_Std_Channel_recvSelector___redArg(v_inst_5192_, v_ch_5193_);
return v___x_5194_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___lam__0___boxed(lean_object* v_f_5195_, lean_object* v_inst_5196_, lean_object* v_ch_5197_, lean_object* v_prio_5198_, lean_object* v_v_5199_, lean_object* v___y_5200_){
_start:
{
lean_object* v_res_5201_; 
v_res_5201_ = l_Std_Channel_forAsync___redArg___lam__0(v_f_5195_, v_inst_5196_, v_ch_5197_, v_prio_5198_, v_v_5199_);
return v_res_5201_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg(lean_object* v_inst_5202_, lean_object* v_f_5203_, lean_object* v_ch_5204_, lean_object* v_prio_5205_){
_start:
{
lean_object* v___f_5207_; lean_object* v___x_5208_; uint8_t v___x_5209_; lean_object* v___x_5210_; 
lean_inc(v_prio_5205_);
lean_inc_ref(v_ch_5204_);
lean_inc(v_inst_5202_);
v___f_5207_ = lean_alloc_closure((void*)(l_Std_Channel_forAsync___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_5207_, 0, v_f_5203_);
lean_closure_set(v___f_5207_, 1, v_inst_5202_);
lean_closure_set(v___f_5207_, 2, v_ch_5204_);
lean_closure_set(v___f_5207_, 3, v_prio_5205_);
v___x_5208_ = l_Std_Channel_recv___redArg(v_inst_5202_, v_ch_5204_);
v___x_5209_ = 0;
v___x_5210_ = lean_io_bind_task(v___x_5208_, v___f_5207_, v_prio_5205_, v___x_5209_);
return v___x_5210_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___lam__0(lean_object* v_f_5211_, lean_object* v_inst_5212_, lean_object* v_ch_5213_, lean_object* v_prio_5214_, lean_object* v_v_5215_){
_start:
{
lean_object* v___x_5217_; lean_object* v___x_5218_; 
lean_inc_ref(v_f_5211_);
v___x_5217_ = lean_apply_2(v_f_5211_, v_v_5215_, lean_box(0));
v___x_5218_ = l_Std_Channel_forAsync___redArg(v_inst_5212_, v_f_5211_, v_ch_5213_, v_prio_5214_);
return v___x_5218_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___redArg___boxed(lean_object* v_inst_5219_, lean_object* v_f_5220_, lean_object* v_ch_5221_, lean_object* v_prio_5222_, lean_object* v_a_5223_){
_start:
{
lean_object* v_res_5224_; 
v_res_5224_ = l_Std_Channel_forAsync___redArg(v_inst_5219_, v_f_5220_, v_ch_5221_, v_prio_5222_);
return v_res_5224_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync(lean_object* v_00_u03b1_5225_, lean_object* v_inst_5226_, lean_object* v_f_5227_, lean_object* v_ch_5228_, lean_object* v_prio_5229_){
_start:
{
lean_object* v___x_5231_; 
v___x_5231_ = l_Std_Channel_forAsync___redArg(v_inst_5226_, v_f_5227_, v_ch_5228_, v_prio_5229_);
return v___x_5231_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_forAsync___boxed(lean_object* v_00_u03b1_5232_, lean_object* v_inst_5233_, lean_object* v_f_5234_, lean_object* v_ch_5235_, lean_object* v_prio_5236_, lean_object* v_a_5237_){
_start:
{
lean_object* v_res_5238_; 
v_res_5238_ = l_Std_Channel_forAsync(v_00_u03b1_5232_, v_inst_5233_, v_f_5234_, v_ch_5235_, v_prio_5236_);
return v_res_5238_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited___redArg___lam__0(lean_object* v_inst_5239_, lean_object* v_channel_5240_){
_start:
{
lean_object* v___x_5241_; 
v___x_5241_ = l_Std_Channel_recvSelector___redArg(v_inst_5239_, v_channel_5240_);
return v___x_5241_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited___redArg(lean_object* v_inst_5242_){
_start:
{
lean_object* v___f_5243_; lean_object* v___f_5244_; lean_object* v___x_5245_; 
v___f_5243_ = lean_alloc_closure((void*)(l_Std_Channel_instAsyncStreamOfInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5243_, 0, v_inst_5242_);
v___f_5244_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncStreamOptionOfInhabited___redArg___closed__1));
v___x_5245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5245_, 0, v___f_5243_);
lean_ctor_set(v___x_5245_, 1, v___f_5244_);
return v___x_5245_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncStreamOfInhabited(lean_object* v_00_u03b1_5246_, lean_object* v_inst_5247_){
_start:
{
lean_object* v___x_5248_; 
v___x_5248_ = l_Std_Channel_instAsyncStreamOfInhabited___redArg(v_inst_5247_);
return v___x_5248_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__0(lean_object* v_a_5249_){
_start:
{
lean_object* v___x_5250_; 
v___x_5250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5250_, 0, v_a_5249_);
return v___x_5250_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1(lean_object* v___f_5251_, lean_object* v_x_5252_){
_start:
{
if (lean_ptr_tag(v_x_5252_) == 0)
{
lean_object* v_a_5254_; lean_object* v___x_5256_; uint8_t v_isShared_5257_; uint8_t v_isSharedCheck_5262_; 
lean_dec_ref(v___f_5251_);
v_a_5254_ = lean_ctor_get(v_x_5252_, 0);
v_isSharedCheck_5262_ = !lean_is_exclusive(v_x_5252_);
if (v_isSharedCheck_5262_ == 0)
{
v___x_5256_ = v_x_5252_;
v_isShared_5257_ = v_isSharedCheck_5262_;
goto v_resetjp_5255_;
}
else
{
lean_inc(v_a_5254_);
lean_dec(v_x_5252_);
v___x_5256_ = lean_box(0);
v_isShared_5257_ = v_isSharedCheck_5262_;
goto v_resetjp_5255_;
}
v_resetjp_5255_:
{
lean_object* v___x_5259_; 
if (v_isShared_5257_ == 0)
{
v___x_5259_ = v___x_5256_;
goto v_reusejp_5258_;
}
else
{
lean_object* v_reuseFailAlloc_5261_; 
v_reuseFailAlloc_5261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5261_, 0, v_a_5254_);
v___x_5259_ = v_reuseFailAlloc_5261_;
goto v_reusejp_5258_;
}
v_reusejp_5258_:
{
lean_object* v___x_5260_; 
v___x_5260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5260_, 0, v___x_5259_);
return v___x_5260_;
}
}
}
else
{
lean_object* v_a_5263_; 
v_a_5263_ = lean_ctor_get(v_x_5252_, 0);
lean_inc(v_a_5263_);
lean_dec_ref_known(v_x_5252_, 1);
if (lean_obj_tag(v_a_5263_) == 0)
{
lean_object* v_a_5264_; lean_object* v___x_5266_; uint8_t v_isShared_5267_; uint8_t v_isSharedCheck_5272_; 
lean_dec_ref(v___f_5251_);
v_a_5264_ = lean_ctor_get(v_a_5263_, 0);
v_isSharedCheck_5272_ = !lean_is_exclusive(v_a_5263_);
if (v_isSharedCheck_5272_ == 0)
{
v___x_5266_ = v_a_5263_;
v_isShared_5267_ = v_isSharedCheck_5272_;
goto v_resetjp_5265_;
}
else
{
lean_inc(v_a_5264_);
lean_dec(v_a_5263_);
v___x_5266_ = lean_box(0);
v_isShared_5267_ = v_isSharedCheck_5272_;
goto v_resetjp_5265_;
}
v_resetjp_5265_:
{
lean_object* v___x_5269_; 
if (v_isShared_5267_ == 0)
{
v___x_5269_ = v___x_5266_;
goto v_reusejp_5268_;
}
else
{
lean_object* v_reuseFailAlloc_5271_; 
v_reuseFailAlloc_5271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5271_, 0, v_a_5264_);
v___x_5269_ = v_reuseFailAlloc_5271_;
goto v_reusejp_5268_;
}
v_reusejp_5268_:
{
lean_object* v___x_5270_; 
v___x_5270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5270_, 0, v___x_5269_);
return v___x_5270_;
}
}
}
else
{
lean_object* v_a_5273_; lean_object* v___x_5274_; uint8_t v___x_5275_; lean_object* v___x_5276_; lean_object* v___x_5277_; 
v_a_5273_ = lean_ctor_get(v_a_5263_, 0);
lean_inc(v_a_5273_);
lean_dec_ref_known(v_a_5263_, 1);
v___x_5274_ = lean_unsigned_to_nat(0u);
v___x_5275_ = 1;
v___x_5276_ = lean_task_map(v___f_5251_, v_a_5273_, v___x_5274_, v___x_5275_);
v___x_5277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5277_, 0, v___x_5276_);
return v___x_5277_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1___boxed(lean_object* v___f_5278_, lean_object* v_x_5279_, lean_object* v___y_5280_){
_start:
{
lean_object* v_res_5281_; 
v_res_5281_ = l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__1(v___f_5278_, v_x_5279_);
return v_res_5281_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2(lean_object* v_inst_5282_, lean_object* v___f_5283_, lean_object* v_receiver_5284_){
_start:
{
lean_object* v___x_5286_; uint8_t v___x_5287_; lean_object* v___x_5288_; lean_object* v___x_5289_; lean_object* v___x_5290_; lean_object* v___x_5291_; lean_object* v___x_5292_; 
v___x_5286_ = lean_unsigned_to_nat(0u);
v___x_5287_ = 0;
v___x_5288_ = l_Std_Channel_recv___redArg(v_inst_5282_, v_receiver_5284_);
v___x_5289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5289_, 0, v___x_5288_);
v___x_5290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5290_, 0, v___x_5289_);
v___x_5291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5291_, 0, v___x_5290_);
v___x_5292_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5286_, v___x_5287_, v___x_5291_, v___f_5283_);
return v___x_5292_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2___boxed(lean_object* v_inst_5293_, lean_object* v___f_5294_, lean_object* v_receiver_5295_, lean_object* v___y_5296_){
_start:
{
lean_object* v_res_5297_; 
v_res_5297_ = l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2(v_inst_5293_, v___f_5294_, v_receiver_5295_);
return v_res_5297_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited___redArg(lean_object* v_inst_5301_){
_start:
{
lean_object* v___f_5302_; lean_object* v___f_5303_; 
v___f_5302_ = ((lean_object*)(l_Std_Channel_instAsyncReadOfInhabited___redArg___closed__1));
v___f_5303_ = lean_alloc_closure((void*)(l_Std_Channel_instAsyncReadOfInhabited___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_5303_, 0, v_inst_5301_);
lean_closure_set(v___f_5303_, 1, v___f_5302_);
return v___f_5303_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncReadOfInhabited(lean_object* v_00_u03b1_5304_, lean_object* v_inst_5305_){
_start:
{
lean_object* v___x_5306_; 
v___x_5306_ = l_Std_Channel_instAsyncReadOfInhabited___redArg(v_inst_5305_);
return v___x_5306_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__0(lean_object* v_a_5307_){
_start:
{
lean_object* v___x_5308_; 
v___x_5308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5308_, 0, v_a_5307_);
return v___x_5308_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1(lean_object* v___f_5309_, lean_object* v_x_5310_){
_start:
{
if (lean_ptr_tag(v_x_5310_) == 0)
{
lean_object* v_a_5312_; lean_object* v___x_5314_; uint8_t v_isShared_5315_; uint8_t v_isSharedCheck_5320_; 
lean_dec_ref(v___f_5309_);
v_a_5312_ = lean_ctor_get(v_x_5310_, 0);
v_isSharedCheck_5320_ = !lean_is_exclusive(v_x_5310_);
if (v_isSharedCheck_5320_ == 0)
{
v___x_5314_ = v_x_5310_;
v_isShared_5315_ = v_isSharedCheck_5320_;
goto v_resetjp_5313_;
}
else
{
lean_inc(v_a_5312_);
lean_dec(v_x_5310_);
v___x_5314_ = lean_box(0);
v_isShared_5315_ = v_isSharedCheck_5320_;
goto v_resetjp_5313_;
}
v_resetjp_5313_:
{
lean_object* v___x_5317_; 
if (v_isShared_5315_ == 0)
{
v___x_5317_ = v___x_5314_;
goto v_reusejp_5316_;
}
else
{
lean_object* v_reuseFailAlloc_5319_; 
v_reuseFailAlloc_5319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5319_, 0, v_a_5312_);
v___x_5317_ = v_reuseFailAlloc_5319_;
goto v_reusejp_5316_;
}
v_reusejp_5316_:
{
lean_object* v___x_5318_; 
v___x_5318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5318_, 0, v___x_5317_);
return v___x_5318_;
}
}
}
else
{
lean_object* v_a_5321_; lean_object* v___x_5322_; uint8_t v___x_5323_; lean_object* v___x_5324_; lean_object* v___x_5325_; 
v_a_5321_ = lean_ctor_get(v_x_5310_, 0);
lean_inc(v_a_5321_);
lean_dec_ref_known(v_x_5310_, 1);
v___x_5322_ = lean_unsigned_to_nat(0u);
v___x_5323_ = 1;
v___x_5324_ = lean_task_map(v___f_5309_, v_a_5321_, v___x_5322_, v___x_5323_);
v___x_5325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5325_, 0, v___x_5324_);
return v___x_5325_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object* v___f_5326_, lean_object* v_x_5327_, lean_object* v___y_5328_){
_start:
{
lean_object* v_res_5329_; 
v_res_5329_ = l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__1(v___f_5326_, v_x_5327_);
return v_res_5329_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2(lean_object* v___f_5330_, lean_object* v_receiver_5331_, lean_object* v_x_5332_){
_start:
{
lean_object* v___x_5334_; uint8_t v___x_5335_; lean_object* v___x_5336_; lean_object* v___x_5337_; lean_object* v___x_5338_; lean_object* v___x_5339_; 
v___x_5334_ = lean_unsigned_to_nat(0u);
v___x_5335_ = 0;
v___x_5336_ = l_Std_Channel_send___redArg(v_receiver_5331_, v_x_5332_);
v___x_5337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5337_, 0, v___x_5336_);
v___x_5338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5338_, 0, v___x_5337_);
v___x_5339_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5334_, v___x_5335_, v___x_5338_, v___f_5330_);
return v___x_5339_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object* v___f_5340_, lean_object* v_receiver_5341_, lean_object* v_x_5342_, lean_object* v___y_5343_){
_start:
{
lean_object* v_res_5344_; 
v_res_5344_ = l_Std_Channel_instAsyncWriteOfInhabited___redArg___lam__2(v___f_5340_, v_receiver_5341_, v_x_5342_);
return v_res_5344_;
}
}
static lean_object* _init_l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3(void){
_start:
{
lean_object* v___x_5350_; lean_object* v___f_5351_; lean_object* v___f_5352_; 
v___x_5350_ = lean_obj_once(&l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3, &l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3_once, _init_l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__3);
v___f_5351_ = ((lean_object*)(l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__2));
v___f_5352_ = lean_alloc_closure((void*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___lam__4___boxed), 5, 2);
lean_closure_set(v___f_5352_, 0, v___f_5351_);
lean_closure_set(v___f_5352_, 1, v___x_5350_);
return v___f_5352_;
}
}
static lean_object* _init_l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4(void){
_start:
{
lean_object* v___f_5353_; lean_object* v___f_5354_; lean_object* v___f_5355_; lean_object* v___x_5356_; 
v___f_5353_ = ((lean_object*)(l_Std_CloseableChannel_instAsyncWriteOfInhabited___redArg___closed__2));
v___f_5354_ = lean_obj_once(&l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3, &l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3_once, _init_l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__3);
v___f_5355_ = ((lean_object*)(l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__2));
v___x_5356_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5356_, 0, v___f_5355_);
lean_ctor_set(v___x_5356_, 1, v___f_5354_);
lean_ctor_set(v___x_5356_, 2, v___f_5353_);
return v___x_5356_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg(){
_start:
{
lean_object* v___x_5358_; 
v___x_5358_ = lean_obj_once(&l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4, &l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4_once, _init_l_Std_Channel_instAsyncWriteOfInhabited___redArg___closed__4);
return v___x_5358_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___redArg___boxed(lean_object* v___dummy_5359_){
_start:
{
lean_object* v_res_5360_; 
v_res_5360_ = l_Std_Channel_instAsyncWriteOfInhabited___redArg();
return v_res_5360_;
}
}
static lean_object* _init_l_Std_Channel_instAsyncWriteOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5361_; 
v___x_5361_ = l_Std_Channel_instAsyncWriteOfInhabited___redArg();
return v___x_5361_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited(lean_object* v_00_u03b1_5362_, lean_object* v_inst_5363_){
_start:
{
lean_object* v___x_5364_; 
v___x_5364_ = lean_obj_once(&l_Std_Channel_instAsyncWriteOfInhabited___closed__0, &l_Std_Channel_instAsyncWriteOfInhabited___closed__0_once, _init_l_Std_Channel_instAsyncWriteOfInhabited___closed__0);
return v___x_5364_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_instAsyncWriteOfInhabited___boxed(lean_object* v_00_u03b1_5365_, lean_object* v_inst_5366_){
_start:
{
lean_object* v_res_5367_; 
v_res_5367_ = l_Std_Channel_instAsyncWriteOfInhabited(v_00_u03b1_5365_, v_inst_5366_);
lean_dec(v_inst_5366_);
return v_res_5367_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_sync___redArg(lean_object* v_ch_5368_){
_start:
{
lean_inc_ref(v_ch_5368_);
return v_ch_5368_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_sync___redArg___boxed(lean_object* v_ch_5369_){
_start:
{
lean_object* v_res_5370_; 
v_res_5370_ = l_Std_Channel_sync___redArg(v_ch_5369_);
lean_dec_ref(v_ch_5369_);
return v_res_5370_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_sync(lean_object* v_00_u03b1_5371_, lean_object* v_ch_5372_){
_start:
{
lean_inc_ref(v_ch_5372_);
return v_ch_5372_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_sync___boxed(lean_object* v_00_u03b1_5373_, lean_object* v_ch_5374_){
_start:
{
lean_object* v_res_5375_; 
v_res_5375_ = l_Std_Channel_sync(v_00_u03b1_5373_, v_ch_5374_);
lean_dec_ref(v_ch_5374_);
return v_res_5375_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new___redArg(lean_object* v_capacity_5376_){
_start:
{
lean_object* v___x_5378_; 
v___x_5378_ = l_Std_CloseableChannel_new___redArg(v_capacity_5376_);
return v___x_5378_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new___redArg___boxed(lean_object* v_capacity_5379_, lean_object* v_a_5380_){
_start:
{
lean_object* v_res_5381_; 
v_res_5381_ = l_Std_Channel_Sync_new___redArg(v_capacity_5379_);
return v_res_5381_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new(lean_object* v_00_u03b1_5382_, lean_object* v_capacity_5383_){
_start:
{
lean_object* v___x_5385_; 
v___x_5385_ = l_Std_CloseableChannel_new___redArg(v_capacity_5383_);
return v___x_5385_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_new___boxed(lean_object* v_00_u03b1_5386_, lean_object* v_capacity_5387_, lean_object* v_a_5388_){
_start:
{
lean_object* v_res_5389_; 
v_res_5389_ = l_Std_Channel_Sync_new(v_00_u03b1_5386_, v_capacity_5387_);
return v_res_5389_;
}
}
LEAN_EXPORT uint8_t l_Std_Channel_Sync_trySend___redArg(lean_object* v_ch_5390_, lean_object* v_v_5391_){
_start:
{
uint8_t v___x_5393_; 
v___x_5393_ = l_Std_CloseableChannel_trySend___redArg(v_ch_5390_, v_v_5391_);
return v___x_5393_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_trySend___redArg___boxed(lean_object* v_ch_5394_, lean_object* v_v_5395_, lean_object* v_a_5396_){
_start:
{
uint8_t v_res_5397_; lean_object* v_r_5398_; 
v_res_5397_ = l_Std_Channel_Sync_trySend___redArg(v_ch_5394_, v_v_5395_);
v_r_5398_ = lean_box(v_res_5397_);
return v_r_5398_;
}
}
LEAN_EXPORT uint8_t l_Std_Channel_Sync_trySend(lean_object* v_00_u03b1_5399_, lean_object* v_ch_5400_, lean_object* v_v_5401_){
_start:
{
uint8_t v___x_5403_; 
v___x_5403_ = l_Std_CloseableChannel_trySend___redArg(v_ch_5400_, v_v_5401_);
return v___x_5403_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_trySend___boxed(lean_object* v_00_u03b1_5404_, lean_object* v_ch_5405_, lean_object* v_v_5406_, lean_object* v_a_5407_){
_start:
{
uint8_t v_res_5408_; lean_object* v_r_5409_; 
v_res_5408_ = l_Std_Channel_Sync_trySend(v_00_u03b1_5404_, v_ch_5405_, v_v_5406_);
v_r_5409_ = lean_box(v_res_5408_);
return v_r_5409_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send___redArg(lean_object* v_ch_5410_, lean_object* v_v_5411_){
_start:
{
lean_object* v___x_5413_; lean_object* v___x_5414_; 
v___x_5413_ = l_Std_Channel_send___redArg(v_ch_5410_, v_v_5411_);
v___x_5414_ = lean_io_wait(v___x_5413_);
return v___x_5414_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send___redArg___boxed(lean_object* v_ch_5415_, lean_object* v_v_5416_, lean_object* v_a_5417_){
_start:
{
lean_object* v_res_5418_; 
v_res_5418_ = l_Std_Channel_Sync_send___redArg(v_ch_5415_, v_v_5416_);
return v_res_5418_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send(lean_object* v_00_u03b1_5419_, lean_object* v_ch_5420_, lean_object* v_v_5421_){
_start:
{
lean_object* v___x_5423_; 
v___x_5423_ = l_Std_Channel_Sync_send___redArg(v_ch_5420_, v_v_5421_);
return v___x_5423_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_send___boxed(lean_object* v_00_u03b1_5424_, lean_object* v_ch_5425_, lean_object* v_v_5426_, lean_object* v_a_5427_){
_start:
{
lean_object* v_res_5428_; 
v_res_5428_ = l_Std_Channel_Sync_send(v_00_u03b1_5424_, v_ch_5425_, v_v_5426_);
return v_res_5428_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv___redArg(lean_object* v_ch_5429_){
_start:
{
lean_object* v___x_5431_; 
v___x_5431_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_5429_);
return v___x_5431_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv___redArg___boxed(lean_object* v_ch_5432_, lean_object* v_a_5433_){
_start:
{
lean_object* v_res_5434_; 
v_res_5434_ = l_Std_Channel_Sync_tryRecv___redArg(v_ch_5432_);
return v_res_5434_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv(lean_object* v_00_u03b1_5435_, lean_object* v_ch_5436_){
_start:
{
lean_object* v___x_5438_; 
v___x_5438_ = l_Std_CloseableChannel_tryRecv___redArg(v_ch_5436_);
return v___x_5438_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_tryRecv___boxed(lean_object* v_00_u03b1_5439_, lean_object* v_ch_5440_, lean_object* v_a_5441_){
_start:
{
lean_object* v_res_5442_; 
v_res_5442_ = l_Std_Channel_Sync_tryRecv(v_00_u03b1_5439_, v_ch_5440_);
return v_res_5442_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___redArg(lean_object* v_inst_5443_, lean_object* v_ch_5444_){
_start:
{
lean_object* v___x_5446_; lean_object* v___x_5447_; 
v___x_5446_ = l_Std_Channel_recv___redArg(v_inst_5443_, v_ch_5444_);
v___x_5447_ = lean_io_wait(v___x_5446_);
return v___x_5447_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___redArg___boxed(lean_object* v_inst_5448_, lean_object* v_ch_5449_, lean_object* v_a_5450_){
_start:
{
lean_object* v_res_5451_; 
v_res_5451_ = l_Std_Channel_Sync_recv___redArg(v_inst_5448_, v_ch_5449_);
return v_res_5451_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv(lean_object* v_00_u03b1_5452_, lean_object* v_inst_5453_, lean_object* v_ch_5454_){
_start:
{
lean_object* v___x_5456_; 
v___x_5456_ = l_Std_Channel_Sync_recv___redArg(v_inst_5453_, v_ch_5454_);
return v___x_5456_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_recv___boxed(lean_object* v_00_u03b1_5457_, lean_object* v_inst_5458_, lean_object* v_ch_5459_, lean_object* v_a_5460_){
_start:
{
lean_object* v_res_5461_; 
v_res_5461_ = l_Std_Channel_Sync_recv(v_00_u03b1_5457_, v_inst_5458_, v_ch_5459_);
return v_res_5461_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__1(lean_object* v_f_5462_, lean_object* v_b_5463_, lean_object* v_toBind_5464_, lean_object* v___f_5465_, lean_object* v_a_5466_){
_start:
{
lean_object* v___x_5467_; lean_object* v___x_5468_; 
v___x_5467_ = lean_apply_2(v_f_5462_, v_a_5466_, v_b_5463_);
v___x_5468_ = lean_apply_4(v_toBind_5464_, lean_box(0), lean_box(0), v___x_5467_, v___f_5465_);
return v___x_5468_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(lean_object* v_inst_5469_, lean_object* v_inst_5470_, lean_object* v_inst_5471_, lean_object* v_ch_5472_, lean_object* v_f_5473_, lean_object* v_b_5474_){
_start:
{
lean_object* v_toApplicative_5475_; lean_object* v_toBind_5476_; lean_object* v_toPure_5477_; lean_object* v___x_5478_; lean_object* v___x_5479_; lean_object* v___f_5480_; lean_object* v___f_5481_; lean_object* v___x_5482_; 
v_toApplicative_5475_ = lean_ctor_get(v_inst_5470_, 0);
v_toBind_5476_ = lean_ctor_get(v_inst_5470_, 1);
lean_inc_n(v_toBind_5476_, 2);
v_toPure_5477_ = lean_ctor_get(v_toApplicative_5475_, 1);
lean_inc(v_toPure_5477_);
lean_inc_ref(v_ch_5472_);
lean_inc(v_inst_5469_);
v___x_5478_ = lean_alloc_closure((void*)(l_Std_Channel_Sync_recv___boxed), 4, 3);
lean_closure_set(v___x_5478_, 0, lean_box(0));
lean_closure_set(v___x_5478_, 1, v_inst_5469_);
lean_closure_set(v___x_5478_, 2, v_ch_5472_);
lean_inc(v_inst_5471_);
v___x_5479_ = lean_apply_2(v_inst_5471_, lean_box(0), v___x_5478_);
lean_inc(v_f_5473_);
v___f_5480_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__0), 7, 6);
lean_closure_set(v___f_5480_, 0, v_toPure_5477_);
lean_closure_set(v___f_5480_, 1, v_inst_5469_);
lean_closure_set(v___f_5480_, 2, v_inst_5470_);
lean_closure_set(v___f_5480_, 3, v_inst_5471_);
lean_closure_set(v___f_5480_, 4, v_ch_5472_);
lean_closure_set(v___f_5480_, 5, v_f_5473_);
v___f_5481_ = lean_alloc_closure((void*)(l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__1), 5, 4);
lean_closure_set(v___f_5481_, 0, v_f_5473_);
lean_closure_set(v___f_5481_, 1, v_b_5474_);
lean_closure_set(v___f_5481_, 2, v_toBind_5476_);
lean_closure_set(v___f_5481_, 3, v___f_5480_);
v___x_5482_ = lean_apply_4(v_toBind_5476_, lean_box(0), lean_box(0), v___x_5479_, v___f_5481_);
return v___x_5482_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg___lam__0(lean_object* v_toPure_5483_, lean_object* v_inst_5484_, lean_object* v_inst_5485_, lean_object* v_inst_5486_, lean_object* v_ch_5487_, lean_object* v_f_5488_, lean_object* v_____do__lift_5489_){
_start:
{
if (lean_ptr_tag(v_____do__lift_5489_) == 0)
{
lean_object* v_a_5490_; lean_object* v___x_5491_; 
lean_dec(v_f_5488_);
lean_dec_ref(v_ch_5487_);
lean_dec(v_inst_5486_);
lean_dec_ref(v_inst_5485_);
lean_dec(v_inst_5484_);
v_a_5490_ = lean_ctor_get(v_____do__lift_5489_, 0);
lean_inc(v_a_5490_);
lean_dec_ref_known(v_____do__lift_5489_, 1);
v___x_5491_ = lean_apply_2(v_toPure_5483_, lean_box(0), v_a_5490_);
return v___x_5491_;
}
else
{
lean_object* v_a_5492_; lean_object* v___x_5493_; 
lean_dec(v_toPure_5483_);
v_a_5492_ = lean_ctor_get(v_____do__lift_5489_, 0);
lean_inc(v_a_5492_);
lean_dec_ref_known(v_____do__lift_5489_, 1);
v___x_5493_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5484_, v_inst_5485_, v_inst_5486_, v_ch_5487_, v_f_5488_, v_a_5492_);
return v___x_5493_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn(lean_object* v_00_u03b1_5494_, lean_object* v_m_5495_, lean_object* v_00_u03b2_5496_, lean_object* v_inst_5497_, lean_object* v_inst_5498_, lean_object* v_inst_5499_, lean_object* v_ch_5500_, lean_object* v_f_5501_, lean_object* v_b_5502_){
_start:
{
lean_object* v___x_5503_; 
v___x_5503_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5497_, v_inst_5498_, v_inst_5499_, v_ch_5500_, v_f_5501_, v_b_5502_);
return v___x_5503_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___private__1___redArg(lean_object* v_inst_5504_, lean_object* v_inst_5505_, lean_object* v_inst_5506_, lean_object* v_ch_5507_, lean_object* v_b_5508_, lean_object* v_f_5509_){
_start:
{
lean_object* v___x_5510_; 
v___x_5510_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5504_, v_inst_5505_, v_inst_5506_, v_ch_5507_, v_f_5509_, v_b_5508_);
return v___x_5510_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___private__1(lean_object* v_00_u03b1_5511_, lean_object* v_m_5512_, lean_object* v_inst_5513_, lean_object* v_inst_5514_, lean_object* v_inst_5515_, lean_object* v_00_u03b2_5516_, lean_object* v_ch_5517_, lean_object* v_b_5518_, lean_object* v_f_5519_){
_start:
{
lean_object* v___x_5520_; 
v___x_5520_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5513_, v_inst_5514_, v_inst_5515_, v_ch_5517_, v_f_5519_, v_b_5518_);
return v___x_5520_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object* v_inst_5521_, lean_object* v_inst_5522_, lean_object* v_inst_5523_, lean_object* v_00_u03b2_5524_, lean_object* v_ch_5525_, lean_object* v_b_5526_, lean_object* v_f_5527_){
_start:
{
lean_object* v___x_5528_; 
v___x_5528_ = l___private_Std_Sync_Channel_0__Std_Channel_Sync_forIn___redArg(v_inst_5521_, v_inst_5522_, v_inst_5523_, v_ch_5525_, v_f_5527_, v_b_5526_);
return v___x_5528_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg(lean_object* v_inst_5529_, lean_object* v_inst_5530_, lean_object* v_inst_5531_){
_start:
{
lean_object* v___f_5532_; 
v___f_5532_ = lean_alloc_closure((void*)(l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5532_, 0, v_inst_5529_);
lean_closure_set(v___f_5532_, 1, v_inst_5530_);
lean_closure_set(v___f_5532_, 2, v_inst_5531_);
return v___f_5532_;
}
}
LEAN_EXPORT lean_object* l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO(lean_object* v_00_u03b1_5533_, lean_object* v_m_5534_, lean_object* v_inst_5535_, lean_object* v_inst_5536_, lean_object* v_inst_5537_){
_start:
{
lean_object* v___f_5538_; 
v___f_5538_ = lean_alloc_closure((void*)(l_Std_Channel_Sync_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5538_, 0, v_inst_5535_);
lean_closure_set(v___f_5538_, 1, v_inst_5536_);
lean_closure_set(v___f_5538_, 2, v_inst_5537_);
return v___f_5538_;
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
