// Lean compiler output
// Module: Std.Sync.Broadcast
// Imports: public import Std.Data public import Init.Data.Queue public import Init.Data.Vector public import Std.Sync.Mutex public import Std.Async.IO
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
lean_object* lean_task_pure(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_Queue_dequeue_x3f___redArg(lean_object*);
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* lean_io_promise_new();
lean_object* l_Std_Queue_enqueue___redArg(lean_object*, lean_object*);
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* lean_io_bind_task(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_io_basemutex_lock(lean_object*);
lean_object* lean_io_basemutex_unlock(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Std_Queue_empty___redArg();
lean_object* l_Std_Queue_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_io_wait(lean_object*);
lean_object* l_IO_ofExcept___redArg(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Std_Mutex_new___redArg(lean_object*);
lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_EIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_set___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Option_repr___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_IO_Promise_resolve___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_modifyGetUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* l_Std_Async_EAsync_instMonad___redArg();
lean_object* l_Function_const___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_closed_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_closed_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_closed_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_closed_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_alreadyClosed_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_alreadyClosed_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_alreadyClosed_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_alreadyClosed_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_notSubscribed_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_notSubscribed_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_notSubscribed_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_notSubscribed_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Broadcast_instReprError_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Std.Broadcast.Error.closed"};
static const lean_object* l_Std_Broadcast_instReprError_repr___closed__0 = (const lean_object*)&l_Std_Broadcast_instReprError_repr___closed__0_value;
static const lean_ctor_object l_Std_Broadcast_instReprError_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Broadcast_instReprError_repr___closed__0_value)}};
static const lean_object* l_Std_Broadcast_instReprError_repr___closed__1 = (const lean_object*)&l_Std_Broadcast_instReprError_repr___closed__1_value;
static const lean_string_object l_Std_Broadcast_instReprError_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Std.Broadcast.Error.alreadyClosed"};
static const lean_object* l_Std_Broadcast_instReprError_repr___closed__2 = (const lean_object*)&l_Std_Broadcast_instReprError_repr___closed__2_value;
static const lean_ctor_object l_Std_Broadcast_instReprError_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Broadcast_instReprError_repr___closed__2_value)}};
static const lean_object* l_Std_Broadcast_instReprError_repr___closed__3 = (const lean_object*)&l_Std_Broadcast_instReprError_repr___closed__3_value;
static const lean_string_object l_Std_Broadcast_instReprError_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Std.Broadcast.Error.notSubscribed"};
static const lean_object* l_Std_Broadcast_instReprError_repr___closed__4 = (const lean_object*)&l_Std_Broadcast_instReprError_repr___closed__4_value;
static const lean_ctor_object l_Std_Broadcast_instReprError_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Broadcast_instReprError_repr___closed__4_value)}};
static const lean_object* l_Std_Broadcast_instReprError_repr___closed__5 = (const lean_object*)&l_Std_Broadcast_instReprError_repr___closed__5_value;
static lean_once_cell_t l_Std_Broadcast_instReprError_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Broadcast_instReprError_repr___closed__6;
static lean_once_cell_t l_Std_Broadcast_instReprError_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Broadcast_instReprError_repr___closed__7;
LEAN_EXPORT lean_object* l_Std_Broadcast_instReprError_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_instReprError_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Broadcast_instReprError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_instReprError_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Broadcast_instReprError___closed__0 = (const lean_object*)&l_Std_Broadcast_instReprError___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Broadcast_instReprError = (const lean_object*)&l_Std_Broadcast_instReprError___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Broadcast_Error_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Broadcast_instDecidableEqError(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Broadcast_instDecidableEqError___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Broadcast_instHashableError_hash(uint8_t);
LEAN_EXPORT lean_object* l_Std_Broadcast_instHashableError_hash___boxed(lean_object*);
static const lean_closure_object l_Std_Broadcast_instHashableError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_instHashableError_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Broadcast_instHashableError___closed__0 = (const lean_object*)&l_Std_Broadcast_instHashableError___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Broadcast_instHashableError = (const lean_object*)&l_Std_Broadcast_instHashableError___closed__0_value;
static const lean_string_object l_Std_instToStringBroadcastError___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "attempted to send on an already closed channel"};
static const lean_object* l_Std_instToStringBroadcastError___lam__0___closed__0 = (const lean_object*)&l_Std_instToStringBroadcastError___lam__0___closed__0_value;
static const lean_string_object l_Std_instToStringBroadcastError___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "attempted to close an already closed broadcast channel"};
static const lean_object* l_Std_instToStringBroadcastError___lam__0___closed__1 = (const lean_object*)&l_Std_instToStringBroadcastError___lam__0___closed__1_value;
static const lean_string_object l_Std_instToStringBroadcastError___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "receiver not subscribed in a broadcast channel"};
static const lean_object* l_Std_instToStringBroadcastError___lam__0___closed__2 = (const lean_object*)&l_Std_instToStringBroadcastError___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Std_instToStringBroadcastError___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Std_instToStringBroadcastError___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_instToStringBroadcastError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_instToStringBroadcastError___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_instToStringBroadcastError___closed__0 = (const lean_object*)&l_Std_instToStringBroadcastError___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_instToStringBroadcastError = (const lean_object*)&l_Std_instToStringBroadcastError___closed__0_value;
static const lean_ctor_object l_Std_instMonadLiftBroadcastIO___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_instToStringBroadcastError___lam__0___closed__0_value)}};
static const lean_object* l_Std_instMonadLiftBroadcastIO___lam__0___closed__0 = (const lean_object*)&l_Std_instMonadLiftBroadcastIO___lam__0___closed__0_value;
static const lean_ctor_object l_Std_instMonadLiftBroadcastIO___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_instToStringBroadcastError___lam__0___closed__1_value)}};
static const lean_object* l_Std_instMonadLiftBroadcastIO___lam__0___closed__1 = (const lean_object*)&l_Std_instMonadLiftBroadcastIO___lam__0___closed__1_value;
static const lean_ctor_object l_Std_instMonadLiftBroadcastIO___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_instToStringBroadcastError___lam__0___closed__2_value)}};
static const lean_object* l_Std_instMonadLiftBroadcastIO___lam__0___closed__2 = (const lean_object*)&l_Std_instMonadLiftBroadcastIO___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Std_instMonadLiftBroadcastIO___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_instMonadLiftBroadcastIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_instMonadLiftBroadcastIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_instMonadLiftBroadcastIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_instMonadLiftBroadcastIO___closed__0 = (const lean_object*)&l_Std_instMonadLiftBroadcastIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_instMonadLiftBroadcastIO = (const lean_object*)&l_Std_instMonadLiftBroadcastIO___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_instInhabitedSlot_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_instInhabitedSlot_default___redArg___closed__0 = (const lean_object*)&l_Std_instInhabitedSlot_default___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_instInhabitedSlot_default___redArg();
LEAN_EXPORT lean_object* l_Std_instInhabitedSlot_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_instInhabitedSlot_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_instInhabitedSlot_default___closed__0;
LEAN_EXPORT lean_object* l_Std_instInhabitedSlot_default(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot___redArg();
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot(lean_object*);
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__0_value;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "value"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__1 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__1_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__1_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__2 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__2_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__2_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__3 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__3_value;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__4 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__4_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__4_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__5 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__5_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__3_value),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__5_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__6 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__6_value;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__8 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__8_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__8_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__9 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__9_value;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "pos"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__10 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__10_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__10_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__11 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__11_value;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "remaining"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__13 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__13_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__13_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__14 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__14_value;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__16 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__16_value;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__0_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__19 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__19_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__16_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__20 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__20_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__0_value;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__1 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__1_value;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__2 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__2_value;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__3 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__3_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4_value_aux_0),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4_value_aux_1),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4_value_aux_2),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4_value;
static const lean_array_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5_value;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__6 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__6_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7_value_aux_0),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7_value_aux_1),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7_value_aux_2),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7_value;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__8 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__8_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__9 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__9_value;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__10 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__10_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11_value_aux_0),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11_value_aux_1),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11_value_aux_2),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(53, 158, 1, 232, 101, 200, 191, 197)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11_value;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13;
static const lean_string_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__14 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__14_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15_value_aux_0),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15_value_aux_1),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15_value_aux_2),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__9_value),((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__16 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__16_value;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__0_value;
static const lean_array_object l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__1 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__1_value;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__0_value;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__2 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__2_value;
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__1 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___closed__0 = (const lean_object*)&l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___closed__0 = (const lean_object*)&l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__0_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__0 = (const lean_object*)&l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__0_value;
static const lean_ctor_object l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__0_value)}};
static const lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1 = (const lean_object*)&l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1_value;
static const lean_closure_object l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__2 = (const lean_object*)&l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___closed__0 = (const lean_object*)&l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___closed__0_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__0_value;
static const lean_ctor_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__0_value)}};
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__1 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__0 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__1 = (const lean_object*)&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_new___auto__1;
LEAN_EXPORT lean_object* l_Std_Broadcast_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_new___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_new(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_close___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_close___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_close(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_close___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Broadcast_send___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_send___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Broadcast_send___redArg___closed__0 = (const lean_object*)&l_Std_Broadcast_send___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__0 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__1 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__1_value;
static const lean_ctor_object l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__0_value),((lean_object*)&l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__1_value)}};
static const lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__2 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__0 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__0_value)} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__1 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__1_value;
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__1_value)} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__2 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_const___boxed, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__0_value;
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__0_value)} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__1 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__0 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2___boxed, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_Broadcast_send___redArg___closed__0_value),((lean_object*)&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__0_value)} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__1 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__1_value;
static const lean_closure_object l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__2 = (const lean_object*)&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__2_value;
static lean_once_cell_t l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3;
static lean_once_cell_t l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4;
static lean_once_cell_t l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5;
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___auto__3;
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Broadcast_Sync_send___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lean_io_error_to_string, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Broadcast_Sync_send___redArg___closed__0 = (const lean_object*)&l_Std_Broadcast_Sync_send___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Std_Broadcast_Error_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Std_Broadcast_Error_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Std_Broadcast_Error_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_closed_elim___redArg(lean_object* v_closed_22_){
_start:
{
lean_inc(v_closed_22_);
return v_closed_22_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_closed_elim___redArg___boxed(lean_object* v_closed_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Std_Broadcast_Error_closed_elim___redArg(v_closed_23_);
lean_dec(v_closed_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_closed_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_closed_28_){
_start:
{
lean_inc(v_closed_28_);
return v_closed_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_closed_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_closed_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Std_Broadcast_Error_closed_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_closed_32_);
lean_dec(v_closed_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_alreadyClosed_elim___redArg(lean_object* v_alreadyClosed_35_){
_start:
{
lean_inc(v_alreadyClosed_35_);
return v_alreadyClosed_35_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_alreadyClosed_elim___redArg___boxed(lean_object* v_alreadyClosed_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Std_Broadcast_Error_alreadyClosed_elim___redArg(v_alreadyClosed_36_);
lean_dec(v_alreadyClosed_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_alreadyClosed_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_alreadyClosed_41_){
_start:
{
lean_inc(v_alreadyClosed_41_);
return v_alreadyClosed_41_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_alreadyClosed_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_alreadyClosed_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Std_Broadcast_Error_alreadyClosed_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_alreadyClosed_45_);
lean_dec(v_alreadyClosed_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_notSubscribed_elim___redArg(lean_object* v_notSubscribed_48_){
_start:
{
lean_inc(v_notSubscribed_48_);
return v_notSubscribed_48_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_notSubscribed_elim___redArg___boxed(lean_object* v_notSubscribed_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Std_Broadcast_Error_notSubscribed_elim___redArg(v_notSubscribed_49_);
lean_dec(v_notSubscribed_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_notSubscribed_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_notSubscribed_54_){
_start:
{
lean_inc(v_notSubscribed_54_);
return v_notSubscribed_54_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_notSubscribed_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_notSubscribed_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Std_Broadcast_Error_notSubscribed_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_notSubscribed_58_);
lean_dec(v_notSubscribed_58_);
return v_res_60_;
}
}
static lean_object* _init_l_Std_Broadcast_instReprError_repr___closed__6(void){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_70_ = lean_unsigned_to_nat(2u);
v___x_71_ = lean_nat_to_int(v___x_70_);
return v___x_71_;
}
}
static lean_object* _init_l_Std_Broadcast_instReprError_repr___closed__7(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(1u);
v___x_73_ = lean_nat_to_int(v___x_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_instReprError_repr(uint8_t v_x_74_, lean_object* v_prec_75_){
_start:
{
lean_object* v___y_77_; lean_object* v___y_84_; lean_object* v___y_91_; 
switch(v_x_74_)
{
case 0:
{
lean_object* v___x_97_; uint8_t v___x_98_; 
v___x_97_ = lean_unsigned_to_nat(1024u);
v___x_98_ = lean_nat_dec_le(v___x_97_, v_prec_75_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; 
v___x_99_ = lean_obj_once(&l_Std_Broadcast_instReprError_repr___closed__6, &l_Std_Broadcast_instReprError_repr___closed__6_once, _init_l_Std_Broadcast_instReprError_repr___closed__6);
v___y_77_ = v___x_99_;
goto v___jp_76_;
}
else
{
lean_object* v___x_100_; 
v___x_100_ = lean_obj_once(&l_Std_Broadcast_instReprError_repr___closed__7, &l_Std_Broadcast_instReprError_repr___closed__7_once, _init_l_Std_Broadcast_instReprError_repr___closed__7);
v___y_77_ = v___x_100_;
goto v___jp_76_;
}
}
case 1:
{
lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_101_ = lean_unsigned_to_nat(1024u);
v___x_102_ = lean_nat_dec_le(v___x_101_, v_prec_75_);
if (v___x_102_ == 0)
{
lean_object* v___x_103_; 
v___x_103_ = lean_obj_once(&l_Std_Broadcast_instReprError_repr___closed__6, &l_Std_Broadcast_instReprError_repr___closed__6_once, _init_l_Std_Broadcast_instReprError_repr___closed__6);
v___y_84_ = v___x_103_;
goto v___jp_83_;
}
else
{
lean_object* v___x_104_; 
v___x_104_ = lean_obj_once(&l_Std_Broadcast_instReprError_repr___closed__7, &l_Std_Broadcast_instReprError_repr___closed__7_once, _init_l_Std_Broadcast_instReprError_repr___closed__7);
v___y_84_ = v___x_104_;
goto v___jp_83_;
}
}
case 2:
{
lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_105_ = lean_unsigned_to_nat(1024u);
v___x_106_ = lean_nat_dec_le(v___x_105_, v_prec_75_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; 
v___x_107_ = lean_obj_once(&l_Std_Broadcast_instReprError_repr___closed__6, &l_Std_Broadcast_instReprError_repr___closed__6_once, _init_l_Std_Broadcast_instReprError_repr___closed__6);
v___y_91_ = v___x_107_;
goto v___jp_90_;
}
else
{
lean_object* v___x_108_; 
v___x_108_ = lean_obj_once(&l_Std_Broadcast_instReprError_repr___closed__7, &l_Std_Broadcast_instReprError_repr___closed__7_once, _init_l_Std_Broadcast_instReprError_repr___closed__7);
v___y_91_ = v___x_108_;
goto v___jp_90_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_76_:
{
lean_object* v___x_78_; lean_object* v___x_79_; uint8_t v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_78_ = ((lean_object*)(l_Std_Broadcast_instReprError_repr___closed__1));
lean_inc(v___y_77_);
v___x_79_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_79_, 0, v___y_77_);
lean_ctor_set(v___x_79_, 1, v___x_78_);
v___x_80_ = 0;
v___x_81_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_81_, 0, v___x_79_);
lean_ctor_set_uint8(v___x_81_, sizeof(void*)*1, v___x_80_);
v___x_82_ = l_Repr_addAppParen(v___x_81_, v_prec_75_);
return v___x_82_;
}
v___jp_83_:
{
lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_85_ = ((lean_object*)(l_Std_Broadcast_instReprError_repr___closed__3));
lean_inc(v___y_84_);
v___x_86_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_86_, 0, v___y_84_);
lean_ctor_set(v___x_86_, 1, v___x_85_);
v___x_87_ = 0;
v___x_88_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_88_, 0, v___x_86_);
lean_ctor_set_uint8(v___x_88_, sizeof(void*)*1, v___x_87_);
v___x_89_ = l_Repr_addAppParen(v___x_88_, v_prec_75_);
return v___x_89_;
}
v___jp_90_:
{
lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_92_ = ((lean_object*)(l_Std_Broadcast_instReprError_repr___closed__5));
lean_inc(v___y_91_);
v___x_93_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_93_, 0, v___y_91_);
lean_ctor_set(v___x_93_, 1, v___x_92_);
v___x_94_ = 0;
v___x_95_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_95_, 0, v___x_93_);
lean_ctor_set_uint8(v___x_95_, sizeof(void*)*1, v___x_94_);
v___x_96_ = l_Repr_addAppParen(v___x_95_, v_prec_75_);
return v___x_96_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_instReprError_repr___boxed(lean_object* v_x_109_, lean_object* v_prec_110_){
_start:
{
uint8_t v_x_171__boxed_111_; lean_object* v_res_112_; 
v_x_171__boxed_111_ = lean_unbox(v_x_109_);
v_res_112_ = l_Std_Broadcast_instReprError_repr(v_x_171__boxed_111_, v_prec_110_);
lean_dec(v_prec_110_);
return v_res_112_;
}
}
LEAN_EXPORT uint8_t l_Std_Broadcast_Error_ofNat(lean_object* v_n_115_){
_start:
{
lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = lean_nat_dec_le(v_n_115_, v___x_116_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_118_ = lean_unsigned_to_nat(1u);
v___x_119_ = lean_nat_dec_le(v_n_115_, v___x_118_);
if (v___x_119_ == 0)
{
uint8_t v___x_120_; 
v___x_120_ = 2;
return v___x_120_;
}
else
{
uint8_t v___x_121_; 
v___x_121_ = 1;
return v___x_121_;
}
}
else
{
uint8_t v___x_122_; 
v___x_122_ = 0;
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Error_ofNat___boxed(lean_object* v_n_123_){
_start:
{
uint8_t v_res_124_; lean_object* v_r_125_; 
v_res_124_ = l_Std_Broadcast_Error_ofNat(v_n_123_);
lean_dec(v_n_123_);
v_r_125_ = lean_box(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT uint8_t l_Std_Broadcast_instDecidableEqError(uint8_t v_x_126_, uint8_t v_y_127_){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_128_ = lean_box(v_x_126_);
v___x_129_ = lean_obj_tag_nat(v___x_128_);
lean_dec(v___x_128_);
v___x_130_ = lean_box(v_y_127_);
v___x_131_ = lean_obj_tag_nat(v___x_130_);
lean_dec(v___x_130_);
v___x_132_ = lean_nat_dec_eq(v___x_129_, v___x_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_instDecidableEqError___boxed(lean_object* v_x_133_, lean_object* v_y_134_){
_start:
{
uint8_t v_x_23__boxed_135_; uint8_t v_y_24__boxed_136_; uint8_t v_res_137_; lean_object* v_r_138_; 
v_x_23__boxed_135_ = lean_unbox(v_x_133_);
v_y_24__boxed_136_ = lean_unbox(v_y_134_);
v_res_137_ = l_Std_Broadcast_instDecidableEqError(v_x_23__boxed_135_, v_y_24__boxed_136_);
v_r_138_ = lean_box(v_res_137_);
return v_r_138_;
}
}
LEAN_EXPORT uint64_t l_Std_Broadcast_instHashableError_hash(uint8_t v_t_139_){
_start:
{
switch(v_t_139_)
{
case 0:
{
uint64_t v___x_140_; 
v___x_140_ = 0ULL;
return v___x_140_;
}
case 1:
{
uint64_t v___x_141_; 
v___x_141_ = 1ULL;
return v___x_141_;
}
case 2:
{
uint64_t v___x_142_; 
v___x_142_ = 2ULL;
return v___x_142_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_instHashableError_hash___boxed(lean_object* v_t_143_){
_start:
{
uint8_t v_t_boxed_144_; uint64_t v_res_145_; lean_object* v_r_146_; 
v_t_boxed_144_ = lean_unbox(v_t_143_);
v_res_145_ = l_Std_Broadcast_instHashableError_hash(v_t_boxed_144_);
v_r_146_ = lean_box_uint64(v_res_145_);
return v_r_146_;
}
}
LEAN_EXPORT lean_object* l_Std_instToStringBroadcastError___lam__0(uint8_t v_x_152_){
_start:
{
switch(v_x_152_)
{
case 0:
{
lean_object* v___x_153_; 
v___x_153_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__0));
return v___x_153_;
}
case 1:
{
lean_object* v___x_154_; 
v___x_154_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__1));
return v___x_154_;
}
case 2:
{
lean_object* v___x_155_; 
v___x_155_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__2));
return v___x_155_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_instToStringBroadcastError___lam__0___boxed(lean_object* v_x_156_){
_start:
{
uint8_t v_x_36__boxed_157_; lean_object* v_res_158_; 
v_x_36__boxed_157_ = lean_unbox(v_x_156_);
v_res_158_ = l_Std_instToStringBroadcastError___lam__0(v_x_36__boxed_157_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Std_instMonadLiftBroadcastIO___lam__0(lean_object* v_00_u03b1_167_, lean_object* v_x_168_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = lean_apply_1(v_x_168_, lean_box(0));
if (lean_ptr_tag(v___x_170_) == 0)
{
lean_object* v_a_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_178_; 
v_a_171_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_178_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_178_ == 0)
{
v___x_173_ = v___x_170_;
v_isShared_174_ = v_isSharedCheck_178_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_a_171_);
lean_dec(v___x_170_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_178_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v___x_176_; 
if (v_isShared_174_ == 0)
{
v___x_176_ = v___x_173_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v_a_171_);
v___x_176_ = v_reuseFailAlloc_177_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
return v___x_176_;
}
}
}
else
{
lean_object* v_a_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_196_; 
v_a_179_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_196_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_196_ == 0)
{
v___x_181_ = v___x_170_;
v_isShared_182_ = v_isSharedCheck_196_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_a_179_);
lean_dec(v___x_170_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_196_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
uint8_t v___x_183_; 
v___x_183_ = lean_unbox(v_a_179_);
lean_dec(v_a_179_);
switch(v___x_183_)
{
case 0:
{
lean_object* v___x_184_; lean_object* v___x_186_; 
v___x_184_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__0));
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 0, v___x_184_);
v___x_186_ = v___x_181_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v___x_184_);
v___x_186_ = v_reuseFailAlloc_187_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
return v___x_186_;
}
}
case 1:
{
lean_object* v___x_188_; lean_object* v___x_190_; 
v___x_188_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__1));
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 0, v___x_188_);
v___x_190_ = v___x_181_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v___x_188_);
v___x_190_ = v_reuseFailAlloc_191_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
return v___x_190_;
}
}
case 2:
{
lean_object* v___x_192_; lean_object* v___x_194_; 
v___x_192_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__2));
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 0, v___x_192_);
v___x_194_ = v___x_181_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v___x_192_);
v___x_194_ = v_reuseFailAlloc_195_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
return v___x_194_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_instMonadLiftBroadcastIO___lam__0___boxed(lean_object* v_00_u03b1_197_, lean_object* v_x_198_, lean_object* v___y_199_){
_start:
{
lean_object* v_res_200_; 
v_res_200_ = l_Std_instMonadLiftBroadcastIO___lam__0(v_00_u03b1_197_, v_x_198_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(lean_object* v_c_203_, uint8_t v_b_204_){
_start:
{
lean_object* v_promise_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v_promise_206_ = lean_ctor_get(v_c_203_, 0);
v___x_207_ = lean_box(v_b_204_);
v___x_208_ = lean_io_promise_resolve(v___x_207_, v_promise_206_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg___boxed(lean_object* v_c_209_, lean_object* v_b_210_, lean_object* v_a_211_){
_start:
{
uint8_t v_b_boxed_212_; lean_object* v_res_213_; 
v_b_boxed_212_ = lean_unbox(v_b_210_);
v_res_213_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_c_209_, v_b_boxed_212_);
lean_dec_ref(v_c_209_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve(lean_object* v_00_u03b1_214_, lean_object* v_c_215_, uint8_t v_b_216_){
_start:
{
lean_object* v___x_218_; 
v___x_218_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_c_215_, v_b_216_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___boxed(lean_object* v_00_u03b1_219_, lean_object* v_c_220_, lean_object* v_b_221_, lean_object* v_a_222_){
_start:
{
uint8_t v_b_boxed_223_; lean_object* v_res_224_; 
v_b_boxed_223_ = lean_unbox(v_b_221_);
v_res_224_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve(v_00_u03b1_219_, v_c_220_, v_b_boxed_223_);
lean_dec_ref(v_c_220_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_Std_instInhabitedSlot_default___redArg(){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = ((lean_object*)(l_Std_instInhabitedSlot_default___redArg___closed__0));
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Std_instInhabitedSlot_default___redArg___boxed(lean_object* v___dummy_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Std_instInhabitedSlot_default___redArg();
return v_res_231_;
}
}
static lean_object* _init_l_Std_instInhabitedSlot_default___closed__0(void){
_start:
{
lean_object* v___x_232_; 
v___x_232_ = l_Std_instInhabitedSlot_default___redArg();
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Std_instInhabitedSlot_default(lean_object* v_00_u03b1_233_){
_start:
{
lean_object* v___x_234_; 
v___x_234_ = lean_obj_once(&l_Std_instInhabitedSlot_default___closed__0, &l_Std_instInhabitedSlot_default___closed__0_once, _init_l_Std_instInhabitedSlot_default___closed__0);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot___redArg(){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = lean_obj_once(&l_Std_instInhabitedSlot_default___closed__0, &l_Std_instInhabitedSlot_default___closed__0_once, _init_l_Std_instInhabitedSlot_default___closed__0);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot___redArg___boxed(lean_object* v___dummy_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot___redArg();
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instInhabitedSlot(lean_object* v_a_239_){
_start:
{
lean_object* v___x_240_; 
v___x_240_ = lean_obj_once(&l_Std_instInhabitedSlot_default___closed__0, &l_Std_instInhabitedSlot_default___closed__0_once, _init_l_Std_instInhabitedSlot_default___closed__0);
return v___x_240_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = lean_unsigned_to_nat(9u);
v___x_255_ = lean_nat_to_int(v___x_254_);
return v___x_255_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_262_ = lean_unsigned_to_nat(7u);
v___x_263_ = lean_nat_to_int(v___x_262_);
return v___x_263_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_267_ = lean_unsigned_to_nat(13u);
v___x_268_ = lean_nat_to_int(v___x_267_);
return v___x_268_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_270_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__0));
v___x_271_ = lean_string_length(v___x_270_);
return v___x_271_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_272_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__17);
v___x_273_ = lean_nat_to_int(v___x_272_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg(lean_object* v_inst_278_, lean_object* v_x_279_){
_start:
{
lean_object* v_value_280_; lean_object* v_pos_281_; lean_object* v_remaining_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; uint8_t v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v_value_280_ = lean_ctor_get(v_x_279_, 0);
lean_inc(v_value_280_);
v_pos_281_ = lean_ctor_get(v_x_279_, 1);
lean_inc(v_pos_281_);
v_remaining_282_ = lean_ctor_get(v_x_279_, 2);
lean_inc(v_remaining_282_);
lean_dec_ref(v_x_279_);
v___x_283_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__5));
v___x_284_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__6));
v___x_285_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__7);
v___x_286_ = lean_unsigned_to_nat(0u);
v___x_287_ = l_Option_repr___redArg(v_inst_278_, v_value_280_, v___x_286_);
v___x_288_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_288_, 0, v___x_285_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
v___x_289_ = 0;
v___x_290_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_290_, 0, v___x_288_);
lean_ctor_set_uint8(v___x_290_, sizeof(void*)*1, v___x_289_);
v___x_291_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_291_, 0, v___x_284_);
lean_ctor_set(v___x_291_, 1, v___x_290_);
v___x_292_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__9));
v___x_293_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_293_, 0, v___x_291_);
lean_ctor_set(v___x_293_, 1, v___x_292_);
v___x_294_ = lean_box(1);
v___x_295_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_293_);
lean_ctor_set(v___x_295_, 1, v___x_294_);
v___x_296_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__11));
v___x_297_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_295_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
v___x_298_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
lean_ctor_set(v___x_298_, 1, v___x_283_);
v___x_299_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__12);
v___x_300_ = l_Nat_reprFast(v_pos_281_);
lean_dec(v_pos_281_);
v___x_301_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_301_, 0, v___x_300_);
v___x_302_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_299_);
lean_ctor_set(v___x_302_, 1, v___x_301_);
v___x_303_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_303_, 0, v___x_302_);
lean_ctor_set_uint8(v___x_303_, sizeof(void*)*1, v___x_289_);
v___x_304_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_298_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
v___x_305_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
lean_ctor_set(v___x_305_, 1, v___x_292_);
v___x_306_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_305_);
lean_ctor_set(v___x_306_, 1, v___x_294_);
v___x_307_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__14));
v___x_308_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_308_, 0, v___x_306_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
v___x_309_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_308_);
lean_ctor_set(v___x_309_, 1, v___x_283_);
v___x_310_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__15);
v___x_311_ = l_Nat_reprFast(v_remaining_282_);
lean_dec(v_remaining_282_);
v___x_312_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
v___x_313_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_313_, 0, v___x_310_);
lean_ctor_set(v___x_313_, 1, v___x_312_);
v___x_314_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_314_, 0, v___x_313_);
lean_ctor_set_uint8(v___x_314_, sizeof(void*)*1, v___x_289_);
v___x_315_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_309_);
lean_ctor_set(v___x_315_, 1, v___x_314_);
v___x_316_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18, &l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18_once, _init_l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__18);
v___x_317_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__19));
v___x_318_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
lean_ctor_set(v___x_318_, 1, v___x_315_);
v___x_319_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg___closed__20));
v___x_320_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_320_, 0, v___x_318_);
lean_ctor_set(v___x_320_, 1, v___x_319_);
v___x_321_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_316_);
lean_ctor_set(v___x_321_, 1, v___x_320_);
v___x_322_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_322_, 0, v___x_321_);
lean_ctor_set_uint8(v___x_322_, sizeof(void*)*1, v___x_289_);
return v___x_322_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr(lean_object* v_00_u03b1_323_, lean_object* v_inst_324_, lean_object* v_x_325_, lean_object* v_prec_326_){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___redArg(v_inst_324_, v_x_325_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___boxed(lean_object* v_00_u03b1_328_, lean_object* v_inst_329_, lean_object* v_x_330_, lean_object* v_prec_331_){
_start:
{
lean_object* v_res_332_; 
v_res_332_ = l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr(v_00_u03b1_328_, v_inst_329_, v_x_330_, v_prec_331_);
lean_dec(v_prec_331_);
return v_res_332_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot___redArg(lean_object* v_inst_333_){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___boxed), 4, 2);
lean_closure_set(v___x_334_, 0, lean_box(0));
lean_closure_set(v___x_334_, 1, v_inst_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_instReprSlot(lean_object* v_00_u03b1_335_, lean_object* v_inst_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_instReprSlot_repr___boxed), 4, 2);
lean_closure_set(v___x_337_, 0, lean_box(0));
lean_closure_set(v___x_337_, 1, v_inst_336_);
return v___x_337_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12(void){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__10));
v___x_365_ = l_Lean_mkAtom(v___x_364_);
return v___x_365_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13(void){
_start:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_366_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__12);
v___x_367_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_368_ = lean_array_push(v___x_367_, v___x_366_);
return v___x_368_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_379_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__16));
v___x_380_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_381_ = lean_array_push(v___x_380_, v___x_379_);
return v___x_381_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18(void){
_start:
{
lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_382_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__17);
v___x_383_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__15));
v___x_384_ = lean_box(2);
v___x_385_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
lean_ctor_set(v___x_385_, 1, v___x_383_);
lean_ctor_set(v___x_385_, 2, v___x_382_);
return v___x_385_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19(void){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_386_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__18);
v___x_387_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__13);
v___x_388_ = lean_array_push(v___x_387_, v___x_386_);
return v___x_388_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20(void){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_389_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__19);
v___x_390_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__11));
v___x_391_ = lean_box(2);
v___x_392_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
lean_ctor_set(v___x_392_, 1, v___x_390_);
lean_ctor_set(v___x_392_, 2, v___x_389_);
return v___x_392_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21(void){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_393_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__20);
v___x_394_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_395_ = lean_array_push(v___x_394_, v___x_393_);
return v___x_395_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22(void){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_396_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__21);
v___x_397_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__9));
v___x_398_ = lean_box(2);
v___x_399_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_399_, 0, v___x_398_);
lean_ctor_set(v___x_399_, 1, v___x_397_);
lean_ctor_set(v___x_399_, 2, v___x_396_);
return v___x_399_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23(void){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_400_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__22);
v___x_401_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_402_ = lean_array_push(v___x_401_, v___x_400_);
return v___x_402_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24(void){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_403_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__23);
v___x_404_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__7));
v___x_405_ = lean_box(2);
v___x_406_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_406_, 0, v___x_405_);
lean_ctor_set(v___x_406_, 1, v___x_404_);
lean_ctor_set(v___x_406_, 2, v___x_403_);
return v___x_406_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25(void){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_407_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__24);
v___x_408_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__5));
v___x_409_ = lean_array_push(v___x_408_, v___x_407_);
return v___x_409_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_410_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__25);
v___x_411_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__4));
v___x_412_ = lean_box(2);
v___x_413_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_413_, 0, v___x_412_);
lean_ctor_set(v___x_413_, 1, v___x_411_);
lean_ctor_set(v___x_413_, 2, v___x_410_);
return v___x_413_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1(void){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___lam__0(lean_object* v_x_415_){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_417_ = ((lean_object*)(l_Std_instInhabitedSlot_default___redArg___closed__0));
v___x_418_ = lean_st_mk_ref(v___x_417_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___lam__0___boxed(lean_object* v_x_419_, lean_object* v___y_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___lam__0(v_x_419_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg(lean_object* v_n_422_, lean_object* v_f_423_, lean_object* v_xs_424_, lean_object* v_k_425_, lean_object* v_acc_426_){
_start:
{
uint8_t v___x_428_; 
v___x_428_ = lean_nat_dec_lt(v_k_425_, v_n_422_);
if (v___x_428_ == 0)
{
lean_dec(v_k_425_);
lean_dec_ref(v_f_423_);
return v_acc_426_;
}
else
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_429_ = lean_array_fget_borrowed(v_xs_424_, v_k_425_);
lean_inc_ref(v_f_423_);
lean_inc(v___x_429_);
v___x_430_ = lean_apply_2(v_f_423_, v___x_429_, lean_box(0));
v___x_431_ = lean_unsigned_to_nat(1u);
v___x_432_ = lean_nat_add(v_k_425_, v___x_431_);
lean_dec(v_k_425_);
v___x_433_ = lean_array_push(v_acc_426_, v___x_430_);
v_k_425_ = v___x_432_;
v_acc_426_ = v___x_433_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg___boxed(lean_object* v_n_435_, lean_object* v_f_436_, lean_object* v_xs_437_, lean_object* v_k_438_, lean_object* v_acc_439_, lean_object* v___y_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg(v_n_435_, v_f_436_, v_xs_437_, v_k_438_, v_acc_439_);
lean_dec_ref(v_xs_437_);
lean_dec(v_n_435_);
return v_res_441_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2(void){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Std_Queue_empty___redArg();
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(lean_object* v_capacity_446_){
_start:
{
lean_object* v___f_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; uint8_t v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___f_448_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__0));
v___x_449_ = lean_box(0);
lean_inc(v_capacity_446_);
v___x_450_ = lean_mk_array(v_capacity_446_, v___x_449_);
v___x_451_ = lean_unsigned_to_nat(0u);
v___x_452_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__1));
v___x_453_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg(v_capacity_446_, v___f_448_, v___x_450_, v___x_451_, v___x_452_);
lean_dec_ref(v___x_450_);
v___x_454_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2);
v___x_455_ = lean_box(1);
v___x_456_ = 0;
v___x_457_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_457_, 0, v___x_454_);
lean_ctor_set(v___x_457_, 1, v___x_454_);
lean_ctor_set(v___x_457_, 2, v_capacity_446_);
lean_ctor_set(v___x_457_, 3, v___x_451_);
lean_ctor_set(v___x_457_, 4, v___x_453_);
lean_ctor_set(v___x_457_, 5, v___x_451_);
lean_ctor_set(v___x_457_, 6, v___x_451_);
lean_ctor_set(v___x_457_, 7, v___x_455_);
lean_ctor_set(v___x_457_, 8, v___x_451_);
lean_ctor_set(v___x_457_, 9, v___x_451_);
lean_ctor_set_uint8(v___x_457_, sizeof(void*)*10, v___x_456_);
v___x_458_ = l_Std_Mutex_new___redArg(v___x_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___boxed(lean_object* v_capacity_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_459_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new(lean_object* v_00_u03b1_462_, lean_object* v_capacity_463_, lean_object* v_h_464_){
_start:
{
lean_object* v___x_466_; 
v___x_466_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_463_);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_new___boxed(lean_object* v_00_u03b1_467_, lean_object* v_capacity_468_, lean_object* v_h_469_, lean_object* v_a_470_){
_start:
{
lean_object* v_res_471_; 
v_res_471_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new(v_00_u03b1_467_, v_capacity_468_, v_h_469_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0(lean_object* v_00_u03b1_472_, lean_object* v_00_u03b2_473_, lean_object* v_n_474_, lean_object* v_f_475_, lean_object* v_xs_476_, lean_object* v_k_477_, lean_object* v_h_478_, lean_object* v_acc_479_){
_start:
{
lean_object* v___x_481_; 
v___x_481_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___redArg(v_n_474_, v_f_475_, v_xs_476_, v_k_477_, v_acc_479_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0___boxed(lean_object* v_00_u03b1_482_, lean_object* v_00_u03b2_483_, lean_object* v_n_484_, lean_object* v_f_485_, lean_object* v_xs_486_, lean_object* v_k_487_, lean_object* v_h_488_, lean_object* v_acc_489_, lean_object* v___y_490_){
_start:
{
lean_object* v_res_491_; 
v_res_491_ = l___private_Init_Data_Vector_Basic_0__Vector_mapM_go___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_new_spec__0(v_00_u03b1_482_, v_00_u03b2_483_, v_n_484_, v_f_485_, v_xs_486_, v_k_487_, v_h_488_, v_acc_489_);
lean_dec_ref(v_xs_486_);
lean_dec(v_n_484_);
return v_res_491_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(lean_object* v_mutex_492_, lean_object* v_k_493_){
_start:
{
lean_object* v_ref_495_; lean_object* v_mutex_496_; lean_object* v___x_497_; lean_object* v_r_498_; 
v_ref_495_ = lean_ctor_get(v_mutex_492_, 0);
lean_inc(v_ref_495_);
v_mutex_496_ = lean_ctor_get(v_mutex_492_, 1);
lean_inc(v_mutex_496_);
lean_dec_ref(v_mutex_492_);
v___x_497_ = lean_io_basemutex_lock(v_mutex_496_);
v_r_498_ = lean_apply_2(v_k_493_, v_ref_495_, lean_box(0));
if (lean_ptr_tag(v_r_498_) == 0)
{
lean_object* v_a_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_507_; 
v_a_499_ = lean_ctor_get(v_r_498_, 0);
v_isSharedCheck_507_ = !lean_is_exclusive(v_r_498_);
if (v_isSharedCheck_507_ == 0)
{
v___x_501_ = v_r_498_;
v_isShared_502_ = v_isSharedCheck_507_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_a_499_);
lean_dec(v_r_498_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_507_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v___x_503_; lean_object* v___x_505_; 
v___x_503_ = lean_io_basemutex_unlock(v_mutex_496_);
lean_dec(v_mutex_496_);
if (v_isShared_502_ == 0)
{
v___x_505_ = v___x_501_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_a_499_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
}
else
{
lean_object* v_a_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_516_; 
v_a_508_ = lean_ctor_get(v_r_498_, 0);
v_isSharedCheck_516_ = !lean_is_exclusive(v_r_498_);
if (v_isSharedCheck_516_ == 0)
{
v___x_510_ = v_r_498_;
v_isShared_511_ = v_isSharedCheck_516_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_a_508_);
lean_dec(v_r_498_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_516_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___x_514_; 
v___x_512_ = lean_io_basemutex_unlock(v_mutex_496_);
lean_dec(v_mutex_496_);
if (v_isShared_511_ == 0)
{
v___x_514_ = v___x_510_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v_a_508_);
v___x_514_ = v_reuseFailAlloc_515_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
return v___x_514_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg___boxed(lean_object* v_mutex_517_, lean_object* v_k_518_, lean_object* v___y_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_mutex_517_, v_k_518_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1(lean_object* v_00_u03b1_521_, lean_object* v_00_u03b2_522_, lean_object* v_mutex_523_, lean_object* v_k_524_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_mutex_523_, v_k_524_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___boxed(lean_object* v_00_u03b1_527_, lean_object* v_00_u03b2_528_, lean_object* v_mutex_529_, lean_object* v_k_530_, lean_object* v___y_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1(v_00_u03b1_527_, v_00_u03b2_528_, v_mutex_529_, v_k_530_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(lean_object* v_k_533_, lean_object* v_v_534_, lean_object* v_t_535_){
_start:
{
if (!lean_is_scalar(v_t_535_))
{
lean_object* v_size_536_; lean_object* v_k_537_; lean_object* v_v_538_; lean_object* v_l_539_; lean_object* v_r_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_821_; 
v_size_536_ = lean_ctor_get(v_t_535_, 0);
v_k_537_ = lean_ctor_get(v_t_535_, 1);
v_v_538_ = lean_ctor_get(v_t_535_, 2);
v_l_539_ = lean_ctor_get(v_t_535_, 3);
v_r_540_ = lean_ctor_get(v_t_535_, 4);
v_isSharedCheck_821_ = !lean_is_exclusive(v_t_535_);
if (v_isSharedCheck_821_ == 0)
{
v___x_542_ = v_t_535_;
v_isShared_543_ = v_isSharedCheck_821_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_r_540_);
lean_inc(v_l_539_);
lean_inc(v_v_538_);
lean_inc(v_k_537_);
lean_inc(v_size_536_);
lean_dec(v_t_535_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_821_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
uint8_t v___x_544_; 
v___x_544_ = lean_nat_dec_lt(v_k_533_, v_k_537_);
if (v___x_544_ == 0)
{
uint8_t v___x_545_; 
v___x_545_ = lean_nat_dec_eq(v_k_533_, v_k_537_);
if (v___x_545_ == 0)
{
lean_object* v_impl_546_; lean_object* v___x_547_; 
lean_dec(v_size_536_);
v_impl_546_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(v_k_533_, v_v_534_, v_r_540_);
v___x_547_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_539_))
{
lean_object* v_size_548_; lean_object* v_size_549_; lean_object* v_k_550_; lean_object* v_v_551_; lean_object* v_l_552_; lean_object* v_r_553_; lean_object* v___x_554_; lean_object* v___x_555_; uint8_t v___x_556_; 
v_size_548_ = lean_ctor_get(v_l_539_, 0);
v_size_549_ = lean_ctor_get(v_impl_546_, 0);
v_k_550_ = lean_ctor_get(v_impl_546_, 1);
v_v_551_ = lean_ctor_get(v_impl_546_, 2);
v_l_552_ = lean_ctor_get(v_impl_546_, 3);
lean_inc(v_l_552_);
v_r_553_ = lean_ctor_get(v_impl_546_, 4);
v___x_554_ = lean_unsigned_to_nat(3u);
v___x_555_ = lean_nat_mul(v___x_554_, v_size_548_);
v___x_556_ = lean_nat_dec_lt(v___x_555_, v_size_549_);
lean_dec(v___x_555_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_560_; 
lean_dec(v_l_552_);
v___x_557_ = lean_nat_add(v___x_547_, v_size_548_);
v___x_558_ = lean_nat_add(v___x_557_, v_size_549_);
lean_dec(v___x_557_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 4, v_impl_546_);
lean_ctor_set(v___x_542_, 0, v___x_558_);
v___x_560_ = v___x_542_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___x_558_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_561_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_561_, 3, v_l_539_);
lean_ctor_set(v_reuseFailAlloc_561_, 4, v_impl_546_);
v___x_560_ = v_reuseFailAlloc_561_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
return v___x_560_;
}
}
else
{
lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_625_; 
lean_inc(v_r_553_);
lean_inc(v_v_551_);
lean_inc(v_k_550_);
lean_inc(v_size_549_);
v_isSharedCheck_625_ = !lean_is_exclusive(v_impl_546_);
if (v_isSharedCheck_625_ == 0)
{
lean_object* v_unused_626_; lean_object* v_unused_627_; lean_object* v_unused_628_; lean_object* v_unused_629_; lean_object* v_unused_630_; 
v_unused_626_ = lean_ctor_get(v_impl_546_, 4);
lean_dec(v_unused_626_);
v_unused_627_ = lean_ctor_get(v_impl_546_, 3);
lean_dec(v_unused_627_);
v_unused_628_ = lean_ctor_get(v_impl_546_, 2);
lean_dec(v_unused_628_);
v_unused_629_ = lean_ctor_get(v_impl_546_, 1);
lean_dec(v_unused_629_);
v_unused_630_ = lean_ctor_get(v_impl_546_, 0);
lean_dec(v_unused_630_);
v___x_563_ = v_impl_546_;
v_isShared_564_ = v_isSharedCheck_625_;
goto v_resetjp_562_;
}
else
{
lean_dec(v_impl_546_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_625_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v_size_565_; lean_object* v_k_566_; lean_object* v_v_567_; lean_object* v_l_568_; lean_object* v_r_569_; lean_object* v_size_570_; lean_object* v___x_571_; lean_object* v___x_572_; uint8_t v___x_573_; 
v_size_565_ = lean_ctor_get(v_l_552_, 0);
v_k_566_ = lean_ctor_get(v_l_552_, 1);
v_v_567_ = lean_ctor_get(v_l_552_, 2);
v_l_568_ = lean_ctor_get(v_l_552_, 3);
v_r_569_ = lean_ctor_get(v_l_552_, 4);
v_size_570_ = lean_ctor_get(v_r_553_, 0);
v___x_571_ = lean_unsigned_to_nat(2u);
v___x_572_ = lean_nat_mul(v___x_571_, v_size_570_);
v___x_573_ = lean_nat_dec_lt(v_size_565_, v___x_572_);
lean_dec(v___x_572_);
if (v___x_573_ == 0)
{
lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_601_; 
lean_inc(v_r_569_);
lean_inc(v_l_568_);
lean_inc(v_v_567_);
lean_inc(v_k_566_);
v_isSharedCheck_601_ = !lean_is_exclusive(v_l_552_);
if (v_isSharedCheck_601_ == 0)
{
lean_object* v_unused_602_; lean_object* v_unused_603_; lean_object* v_unused_604_; lean_object* v_unused_605_; lean_object* v_unused_606_; 
v_unused_602_ = lean_ctor_get(v_l_552_, 4);
lean_dec(v_unused_602_);
v_unused_603_ = lean_ctor_get(v_l_552_, 3);
lean_dec(v_unused_603_);
v_unused_604_ = lean_ctor_get(v_l_552_, 2);
lean_dec(v_unused_604_);
v_unused_605_ = lean_ctor_get(v_l_552_, 1);
lean_dec(v_unused_605_);
v_unused_606_ = lean_ctor_get(v_l_552_, 0);
lean_dec(v_unused_606_);
v___x_575_ = v_l_552_;
v_isShared_576_ = v_isSharedCheck_601_;
goto v_resetjp_574_;
}
else
{
lean_dec(v_l_552_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_601_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_591_; 
v___x_577_ = lean_nat_add(v___x_547_, v_size_548_);
v___x_578_ = lean_nat_add(v___x_577_, v_size_549_);
lean_dec(v_size_549_);
if (!lean_is_scalar(v_l_568_))
{
lean_object* v_size_599_; 
v_size_599_ = lean_ctor_get(v_l_568_, 0);
lean_inc(v_size_599_);
v___y_591_ = v_size_599_;
goto v___jp_590_;
}
else
{
lean_object* v___x_600_; 
v___x_600_ = lean_unsigned_to_nat(0u);
v___y_591_ = v___x_600_;
goto v___jp_590_;
}
v___jp_579_:
{
lean_object* v___x_583_; lean_object* v___x_585_; 
v___x_583_ = lean_nat_add(v___y_581_, v___y_582_);
lean_dec(v___y_582_);
lean_dec(v___y_581_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 4, v_r_553_);
lean_ctor_set(v___x_575_, 3, v_r_569_);
lean_ctor_set(v___x_575_, 2, v_v_551_);
lean_ctor_set(v___x_575_, 1, v_k_550_);
lean_ctor_set(v___x_575_, 0, v___x_583_);
v___x_585_ = v___x_575_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v___x_583_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v_k_550_);
lean_ctor_set(v_reuseFailAlloc_589_, 2, v_v_551_);
lean_ctor_set(v_reuseFailAlloc_589_, 3, v_r_569_);
lean_ctor_set(v_reuseFailAlloc_589_, 4, v_r_553_);
v___x_585_ = v_reuseFailAlloc_589_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
lean_object* v___x_587_; 
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 4, v___x_585_);
lean_ctor_set(v___x_563_, 3, v___y_580_);
lean_ctor_set(v___x_563_, 2, v_v_567_);
lean_ctor_set(v___x_563_, 1, v_k_566_);
lean_ctor_set(v___x_563_, 0, v___x_578_);
v___x_587_ = v___x_563_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v___x_578_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v_k_566_);
lean_ctor_set(v_reuseFailAlloc_588_, 2, v_v_567_);
lean_ctor_set(v_reuseFailAlloc_588_, 3, v___y_580_);
lean_ctor_set(v_reuseFailAlloc_588_, 4, v___x_585_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
return v___x_587_;
}
}
}
v___jp_590_:
{
lean_object* v___x_592_; lean_object* v___x_594_; 
v___x_592_ = lean_nat_add(v___x_577_, v___y_591_);
lean_dec(v___y_591_);
lean_dec(v___x_577_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 4, v_l_568_);
lean_ctor_set(v___x_542_, 0, v___x_592_);
v___x_594_ = v___x_542_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_598_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_598_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_598_, 3, v_l_539_);
lean_ctor_set(v_reuseFailAlloc_598_, 4, v_l_568_);
v___x_594_ = v_reuseFailAlloc_598_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
lean_object* v___x_595_; 
v___x_595_ = lean_nat_add(v___x_547_, v_size_570_);
if (!lean_is_scalar(v_r_569_))
{
lean_object* v_size_596_; 
v_size_596_ = lean_ctor_get(v_r_569_, 0);
lean_inc(v_size_596_);
v___y_580_ = v___x_594_;
v___y_581_ = v___x_595_;
v___y_582_ = v_size_596_;
goto v___jp_579_;
}
else
{
lean_object* v___x_597_; 
v___x_597_ = lean_unsigned_to_nat(0u);
v___y_580_ = v___x_594_;
v___y_581_ = v___x_595_;
v___y_582_ = v___x_597_;
goto v___jp_579_;
}
}
}
}
}
else
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_611_; 
lean_del_object(v___x_542_);
v___x_607_ = lean_nat_add(v___x_547_, v_size_548_);
v___x_608_ = lean_nat_add(v___x_607_, v_size_549_);
lean_dec(v_size_549_);
v___x_609_ = lean_nat_add(v___x_607_, v_size_565_);
lean_dec(v___x_607_);
lean_inc_ref(v_l_539_);
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 4, v_l_552_);
lean_ctor_set(v___x_563_, 3, v_l_539_);
lean_ctor_set(v___x_563_, 2, v_v_538_);
lean_ctor_set(v___x_563_, 1, v_k_537_);
lean_ctor_set(v___x_563_, 0, v___x_609_);
v___x_611_ = v___x_563_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_624_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_624_, 3, v_l_539_);
lean_ctor_set(v_reuseFailAlloc_624_, 4, v_l_552_);
v___x_611_ = v_reuseFailAlloc_624_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_613_; uint8_t v_isShared_614_; uint8_t v_isSharedCheck_618_; 
v_isSharedCheck_618_ = !lean_is_exclusive(v_l_539_);
if (v_isSharedCheck_618_ == 0)
{
lean_object* v_unused_619_; lean_object* v_unused_620_; lean_object* v_unused_621_; lean_object* v_unused_622_; lean_object* v_unused_623_; 
v_unused_619_ = lean_ctor_get(v_l_539_, 4);
lean_dec(v_unused_619_);
v_unused_620_ = lean_ctor_get(v_l_539_, 3);
lean_dec(v_unused_620_);
v_unused_621_ = lean_ctor_get(v_l_539_, 2);
lean_dec(v_unused_621_);
v_unused_622_ = lean_ctor_get(v_l_539_, 1);
lean_dec(v_unused_622_);
v_unused_623_ = lean_ctor_get(v_l_539_, 0);
lean_dec(v_unused_623_);
v___x_613_ = v_l_539_;
v_isShared_614_ = v_isSharedCheck_618_;
goto v_resetjp_612_;
}
else
{
lean_dec(v_l_539_);
v___x_613_ = lean_box(0);
v_isShared_614_ = v_isSharedCheck_618_;
goto v_resetjp_612_;
}
v_resetjp_612_:
{
lean_object* v___x_616_; 
if (v_isShared_614_ == 0)
{
lean_ctor_set(v___x_613_, 4, v_r_553_);
lean_ctor_set(v___x_613_, 3, v___x_611_);
lean_ctor_set(v___x_613_, 2, v_v_551_);
lean_ctor_set(v___x_613_, 1, v_k_550_);
lean_ctor_set(v___x_613_, 0, v___x_608_);
v___x_616_ = v___x_613_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v_k_550_);
lean_ctor_set(v_reuseFailAlloc_617_, 2, v_v_551_);
lean_ctor_set(v_reuseFailAlloc_617_, 3, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_617_, 4, v_r_553_);
v___x_616_ = v_reuseFailAlloc_617_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
return v___x_616_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_631_; 
v_l_631_ = lean_ctor_get(v_impl_546_, 3);
lean_inc(v_l_631_);
if (!lean_is_scalar(v_l_631_))
{
lean_object* v_r_632_; lean_object* v_k_633_; lean_object* v_v_634_; lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_657_; 
v_r_632_ = lean_ctor_get(v_impl_546_, 4);
v_k_633_ = lean_ctor_get(v_impl_546_, 1);
v_v_634_ = lean_ctor_get(v_impl_546_, 2);
v_isSharedCheck_657_ = !lean_is_exclusive(v_impl_546_);
if (v_isSharedCheck_657_ == 0)
{
lean_object* v_unused_658_; lean_object* v_unused_659_; 
v_unused_658_ = lean_ctor_get(v_impl_546_, 3);
lean_dec(v_unused_658_);
v_unused_659_ = lean_ctor_get(v_impl_546_, 0);
lean_dec(v_unused_659_);
v___x_636_ = v_impl_546_;
v_isShared_637_ = v_isSharedCheck_657_;
goto v_resetjp_635_;
}
else
{
lean_inc(v_r_632_);
lean_inc(v_v_634_);
lean_inc(v_k_633_);
lean_dec(v_impl_546_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_657_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v_k_638_; lean_object* v_v_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_653_; 
v_k_638_ = lean_ctor_get(v_l_631_, 1);
v_v_639_ = lean_ctor_get(v_l_631_, 2);
v_isSharedCheck_653_ = !lean_is_exclusive(v_l_631_);
if (v_isSharedCheck_653_ == 0)
{
lean_object* v_unused_654_; lean_object* v_unused_655_; lean_object* v_unused_656_; 
v_unused_654_ = lean_ctor_get(v_l_631_, 4);
lean_dec(v_unused_654_);
v_unused_655_ = lean_ctor_get(v_l_631_, 3);
lean_dec(v_unused_655_);
v_unused_656_ = lean_ctor_get(v_l_631_, 0);
lean_dec(v_unused_656_);
v___x_641_ = v_l_631_;
v_isShared_642_ = v_isSharedCheck_653_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_v_639_);
lean_inc(v_k_638_);
lean_dec(v_l_631_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_653_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
lean_object* v___x_643_; lean_object* v___x_645_; 
v___x_643_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_632_, 2);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 4, v_r_632_);
lean_ctor_set(v___x_641_, 3, v_r_632_);
lean_ctor_set(v___x_641_, 2, v_v_538_);
lean_ctor_set(v___x_641_, 1, v_k_537_);
lean_ctor_set(v___x_641_, 0, v___x_547_);
v___x_645_ = v___x_641_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v___x_547_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_652_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_652_, 3, v_r_632_);
lean_ctor_set(v_reuseFailAlloc_652_, 4, v_r_632_);
v___x_645_ = v_reuseFailAlloc_652_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
lean_object* v___x_647_; 
lean_inc(v_r_632_);
if (v_isShared_637_ == 0)
{
lean_ctor_set(v___x_636_, 3, v_r_632_);
lean_ctor_set(v___x_636_, 0, v___x_547_);
v___x_647_ = v___x_636_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_547_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v_k_633_);
lean_ctor_set(v_reuseFailAlloc_651_, 2, v_v_634_);
lean_ctor_set(v_reuseFailAlloc_651_, 3, v_r_632_);
lean_ctor_set(v_reuseFailAlloc_651_, 4, v_r_632_);
v___x_647_ = v_reuseFailAlloc_651_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
lean_object* v___x_649_; 
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 4, v___x_647_);
lean_ctor_set(v___x_542_, 3, v___x_645_);
lean_ctor_set(v___x_542_, 2, v_v_639_);
lean_ctor_set(v___x_542_, 1, v_k_638_);
lean_ctor_set(v___x_542_, 0, v___x_643_);
v___x_649_ = v___x_542_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v___x_643_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_k_638_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v_v_639_);
lean_ctor_set(v_reuseFailAlloc_650_, 3, v___x_645_);
lean_ctor_set(v_reuseFailAlloc_650_, 4, v___x_647_);
v___x_649_ = v_reuseFailAlloc_650_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
return v___x_649_;
}
}
}
}
}
}
else
{
lean_object* v_r_660_; 
v_r_660_ = lean_ctor_get(v_impl_546_, 4);
lean_inc(v_r_660_);
if (!lean_is_scalar(v_r_660_))
{
lean_object* v_k_661_; lean_object* v_v_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_673_; 
v_k_661_ = lean_ctor_get(v_impl_546_, 1);
v_v_662_ = lean_ctor_get(v_impl_546_, 2);
v_isSharedCheck_673_ = !lean_is_exclusive(v_impl_546_);
if (v_isSharedCheck_673_ == 0)
{
lean_object* v_unused_674_; lean_object* v_unused_675_; lean_object* v_unused_676_; 
v_unused_674_ = lean_ctor_get(v_impl_546_, 4);
lean_dec(v_unused_674_);
v_unused_675_ = lean_ctor_get(v_impl_546_, 3);
lean_dec(v_unused_675_);
v_unused_676_ = lean_ctor_get(v_impl_546_, 0);
lean_dec(v_unused_676_);
v___x_664_ = v_impl_546_;
v_isShared_665_ = v_isSharedCheck_673_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_v_662_);
lean_inc(v_k_661_);
lean_dec(v_impl_546_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_673_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = lean_unsigned_to_nat(3u);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v_l_631_);
lean_ctor_set(v___x_664_, 2, v_v_538_);
lean_ctor_set(v___x_664_, 1, v_k_537_);
lean_ctor_set(v___x_664_, 0, v___x_547_);
v___x_668_ = v___x_664_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v___x_547_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_672_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_672_, 3, v_l_631_);
lean_ctor_set(v_reuseFailAlloc_672_, 4, v_l_631_);
v___x_668_ = v_reuseFailAlloc_672_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_670_; 
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 4, v_r_660_);
lean_ctor_set(v___x_542_, 3, v___x_668_);
lean_ctor_set(v___x_542_, 2, v_v_662_);
lean_ctor_set(v___x_542_, 1, v_k_661_);
lean_ctor_set(v___x_542_, 0, v___x_666_);
v___x_670_ = v___x_542_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v___x_666_);
lean_ctor_set(v_reuseFailAlloc_671_, 1, v_k_661_);
lean_ctor_set(v_reuseFailAlloc_671_, 2, v_v_662_);
lean_ctor_set(v_reuseFailAlloc_671_, 3, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_671_, 4, v_r_660_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
return v___x_670_;
}
}
}
}
else
{
lean_object* v___x_677_; lean_object* v___x_679_; 
v___x_677_ = lean_unsigned_to_nat(2u);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 4, v_impl_546_);
lean_ctor_set(v___x_542_, 3, v_r_660_);
lean_ctor_set(v___x_542_, 0, v___x_677_);
v___x_679_ = v___x_542_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_677_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_680_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_680_, 3, v_r_660_);
lean_ctor_set(v_reuseFailAlloc_680_, 4, v_impl_546_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
}
}
else
{
lean_object* v___x_682_; 
lean_dec(v_v_538_);
lean_dec(v_k_537_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 2, v_v_534_);
lean_ctor_set(v___x_542_, 1, v_k_533_);
v___x_682_ = v___x_542_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_size_536_);
lean_ctor_set(v_reuseFailAlloc_683_, 1, v_k_533_);
lean_ctor_set(v_reuseFailAlloc_683_, 2, v_v_534_);
lean_ctor_set(v_reuseFailAlloc_683_, 3, v_l_539_);
lean_ctor_set(v_reuseFailAlloc_683_, 4, v_r_540_);
v___x_682_ = v_reuseFailAlloc_683_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
return v___x_682_;
}
}
}
else
{
lean_object* v_impl_684_; lean_object* v___x_685_; 
lean_dec(v_size_536_);
v_impl_684_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(v_k_533_, v_v_534_, v_l_539_);
v___x_685_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_540_))
{
lean_object* v_size_686_; lean_object* v_size_687_; lean_object* v_k_688_; lean_object* v_v_689_; lean_object* v_l_690_; lean_object* v_r_691_; lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v_size_686_ = lean_ctor_get(v_r_540_, 0);
v_size_687_ = lean_ctor_get(v_impl_684_, 0);
v_k_688_ = lean_ctor_get(v_impl_684_, 1);
v_v_689_ = lean_ctor_get(v_impl_684_, 2);
v_l_690_ = lean_ctor_get(v_impl_684_, 3);
v_r_691_ = lean_ctor_get(v_impl_684_, 4);
lean_inc(v_r_691_);
v___x_692_ = lean_unsigned_to_nat(3u);
v___x_693_ = lean_nat_mul(v___x_692_, v_size_686_);
v___x_694_ = lean_nat_dec_lt(v___x_693_, v_size_687_);
lean_dec(v___x_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_698_; 
lean_dec(v_r_691_);
v___x_695_ = lean_nat_add(v___x_685_, v_size_687_);
v___x_696_ = lean_nat_add(v___x_695_, v_size_686_);
lean_dec(v___x_695_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 3, v_impl_684_);
lean_ctor_set(v___x_542_, 0, v___x_696_);
v___x_698_ = v___x_542_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_699_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_699_, 3, v_impl_684_);
lean_ctor_set(v_reuseFailAlloc_699_, 4, v_r_540_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
else
{
lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_765_; 
lean_inc(v_l_690_);
lean_inc(v_v_689_);
lean_inc(v_k_688_);
lean_inc(v_size_687_);
v_isSharedCheck_765_ = !lean_is_exclusive(v_impl_684_);
if (v_isSharedCheck_765_ == 0)
{
lean_object* v_unused_766_; lean_object* v_unused_767_; lean_object* v_unused_768_; lean_object* v_unused_769_; lean_object* v_unused_770_; 
v_unused_766_ = lean_ctor_get(v_impl_684_, 4);
lean_dec(v_unused_766_);
v_unused_767_ = lean_ctor_get(v_impl_684_, 3);
lean_dec(v_unused_767_);
v_unused_768_ = lean_ctor_get(v_impl_684_, 2);
lean_dec(v_unused_768_);
v_unused_769_ = lean_ctor_get(v_impl_684_, 1);
lean_dec(v_unused_769_);
v_unused_770_ = lean_ctor_get(v_impl_684_, 0);
lean_dec(v_unused_770_);
v___x_701_ = v_impl_684_;
v_isShared_702_ = v_isSharedCheck_765_;
goto v_resetjp_700_;
}
else
{
lean_dec(v_impl_684_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_765_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v_size_703_; lean_object* v_size_704_; lean_object* v_k_705_; lean_object* v_v_706_; lean_object* v_l_707_; lean_object* v_r_708_; lean_object* v___x_709_; lean_object* v___x_710_; uint8_t v___x_711_; 
v_size_703_ = lean_ctor_get(v_l_690_, 0);
v_size_704_ = lean_ctor_get(v_r_691_, 0);
v_k_705_ = lean_ctor_get(v_r_691_, 1);
v_v_706_ = lean_ctor_get(v_r_691_, 2);
v_l_707_ = lean_ctor_get(v_r_691_, 3);
v_r_708_ = lean_ctor_get(v_r_691_, 4);
v___x_709_ = lean_unsigned_to_nat(2u);
v___x_710_ = lean_nat_mul(v___x_709_, v_size_703_);
v___x_711_ = lean_nat_dec_lt(v_size_704_, v___x_710_);
lean_dec(v___x_710_);
if (v___x_711_ == 0)
{
lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_740_; 
lean_inc(v_r_708_);
lean_inc(v_l_707_);
lean_inc(v_v_706_);
lean_inc(v_k_705_);
v_isSharedCheck_740_ = !lean_is_exclusive(v_r_691_);
if (v_isSharedCheck_740_ == 0)
{
lean_object* v_unused_741_; lean_object* v_unused_742_; lean_object* v_unused_743_; lean_object* v_unused_744_; lean_object* v_unused_745_; 
v_unused_741_ = lean_ctor_get(v_r_691_, 4);
lean_dec(v_unused_741_);
v_unused_742_ = lean_ctor_get(v_r_691_, 3);
lean_dec(v_unused_742_);
v_unused_743_ = lean_ctor_get(v_r_691_, 2);
lean_dec(v_unused_743_);
v_unused_744_ = lean_ctor_get(v_r_691_, 1);
lean_dec(v_unused_744_);
v_unused_745_ = lean_ctor_get(v_r_691_, 0);
lean_dec(v_unused_745_);
v___x_713_ = v_r_691_;
v_isShared_714_ = v_isSharedCheck_740_;
goto v_resetjp_712_;
}
else
{
lean_dec(v_r_691_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_740_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___y_718_; lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___x_728_; lean_object* v___y_730_; 
v___x_715_ = lean_nat_add(v___x_685_, v_size_687_);
lean_dec(v_size_687_);
v___x_716_ = lean_nat_add(v___x_715_, v_size_686_);
lean_dec(v___x_715_);
v___x_728_ = lean_nat_add(v___x_685_, v_size_703_);
if (!lean_is_scalar(v_l_707_))
{
lean_object* v_size_738_; 
v_size_738_ = lean_ctor_get(v_l_707_, 0);
lean_inc(v_size_738_);
v___y_730_ = v_size_738_;
goto v___jp_729_;
}
else
{
lean_object* v___x_739_; 
v___x_739_ = lean_unsigned_to_nat(0u);
v___y_730_ = v___x_739_;
goto v___jp_729_;
}
v___jp_717_:
{
lean_object* v___x_721_; lean_object* v___x_723_; 
v___x_721_ = lean_nat_add(v___y_719_, v___y_720_);
lean_dec(v___y_720_);
lean_dec(v___y_719_);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 4, v_r_540_);
lean_ctor_set(v___x_713_, 3, v_r_708_);
lean_ctor_set(v___x_713_, 2, v_v_538_);
lean_ctor_set(v___x_713_, 1, v_k_537_);
lean_ctor_set(v___x_713_, 0, v___x_721_);
v___x_723_ = v___x_713_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_727_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_727_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_727_, 3, v_r_708_);
lean_ctor_set(v_reuseFailAlloc_727_, 4, v_r_540_);
v___x_723_ = v_reuseFailAlloc_727_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
lean_object* v___x_725_; 
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 4, v___x_723_);
lean_ctor_set(v___x_701_, 3, v___y_718_);
lean_ctor_set(v___x_701_, 2, v_v_706_);
lean_ctor_set(v___x_701_, 1, v_k_705_);
lean_ctor_set(v___x_701_, 0, v___x_716_);
v___x_725_ = v___x_701_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v___x_716_);
lean_ctor_set(v_reuseFailAlloc_726_, 1, v_k_705_);
lean_ctor_set(v_reuseFailAlloc_726_, 2, v_v_706_);
lean_ctor_set(v_reuseFailAlloc_726_, 3, v___y_718_);
lean_ctor_set(v_reuseFailAlloc_726_, 4, v___x_723_);
v___x_725_ = v_reuseFailAlloc_726_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
return v___x_725_;
}
}
}
v___jp_729_:
{
lean_object* v___x_731_; lean_object* v___x_733_; 
v___x_731_ = lean_nat_add(v___x_728_, v___y_730_);
lean_dec(v___y_730_);
lean_dec(v___x_728_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 4, v_l_707_);
lean_ctor_set(v___x_542_, 3, v_l_690_);
lean_ctor_set(v___x_542_, 2, v_v_689_);
lean_ctor_set(v___x_542_, 1, v_k_688_);
lean_ctor_set(v___x_542_, 0, v___x_731_);
v___x_733_ = v___x_542_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_731_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_k_688_);
lean_ctor_set(v_reuseFailAlloc_737_, 2, v_v_689_);
lean_ctor_set(v_reuseFailAlloc_737_, 3, v_l_690_);
lean_ctor_set(v_reuseFailAlloc_737_, 4, v_l_707_);
v___x_733_ = v_reuseFailAlloc_737_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
lean_object* v___x_734_; 
v___x_734_ = lean_nat_add(v___x_685_, v_size_686_);
if (!lean_is_scalar(v_r_708_))
{
lean_object* v_size_735_; 
v_size_735_ = lean_ctor_get(v_r_708_, 0);
lean_inc(v_size_735_);
v___y_718_ = v___x_733_;
v___y_719_ = v___x_734_;
v___y_720_ = v_size_735_;
goto v___jp_717_;
}
else
{
lean_object* v___x_736_; 
v___x_736_ = lean_unsigned_to_nat(0u);
v___y_718_ = v___x_733_;
v___y_719_ = v___x_734_;
v___y_720_ = v___x_736_;
goto v___jp_717_;
}
}
}
}
}
else
{
lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_751_; 
lean_del_object(v___x_542_);
v___x_746_ = lean_nat_add(v___x_685_, v_size_687_);
lean_dec(v_size_687_);
v___x_747_ = lean_nat_add(v___x_746_, v_size_686_);
lean_dec(v___x_746_);
v___x_748_ = lean_nat_add(v___x_685_, v_size_686_);
v___x_749_ = lean_nat_add(v___x_748_, v_size_704_);
lean_dec(v___x_748_);
lean_inc_ref(v_r_540_);
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 4, v_r_540_);
lean_ctor_set(v___x_701_, 3, v_r_691_);
lean_ctor_set(v___x_701_, 2, v_v_538_);
lean_ctor_set(v___x_701_, 1, v_k_537_);
lean_ctor_set(v___x_701_, 0, v___x_749_);
v___x_751_ = v___x_701_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_749_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_764_, 3, v_r_691_);
lean_ctor_set(v_reuseFailAlloc_764_, 4, v_r_540_);
v___x_751_ = v_reuseFailAlloc_764_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_758_; 
v_isSharedCheck_758_ = !lean_is_exclusive(v_r_540_);
if (v_isSharedCheck_758_ == 0)
{
lean_object* v_unused_759_; lean_object* v_unused_760_; lean_object* v_unused_761_; lean_object* v_unused_762_; lean_object* v_unused_763_; 
v_unused_759_ = lean_ctor_get(v_r_540_, 4);
lean_dec(v_unused_759_);
v_unused_760_ = lean_ctor_get(v_r_540_, 3);
lean_dec(v_unused_760_);
v_unused_761_ = lean_ctor_get(v_r_540_, 2);
lean_dec(v_unused_761_);
v_unused_762_ = lean_ctor_get(v_r_540_, 1);
lean_dec(v_unused_762_);
v_unused_763_ = lean_ctor_get(v_r_540_, 0);
lean_dec(v_unused_763_);
v___x_753_ = v_r_540_;
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
else
{
lean_dec(v_r_540_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_756_; 
if (v_isShared_754_ == 0)
{
lean_ctor_set(v___x_753_, 4, v___x_751_);
lean_ctor_set(v___x_753_, 3, v_l_690_);
lean_ctor_set(v___x_753_, 2, v_v_689_);
lean_ctor_set(v___x_753_, 1, v_k_688_);
lean_ctor_set(v___x_753_, 0, v___x_747_);
v___x_756_ = v___x_753_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_k_688_);
lean_ctor_set(v_reuseFailAlloc_757_, 2, v_v_689_);
lean_ctor_set(v_reuseFailAlloc_757_, 3, v_l_690_);
lean_ctor_set(v_reuseFailAlloc_757_, 4, v___x_751_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_771_; 
v_l_771_ = lean_ctor_get(v_impl_684_, 3);
if (!lean_is_scalar(v_l_771_))
{
lean_object* v_r_772_; lean_object* v_k_773_; lean_object* v_v_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_785_; 
lean_inc_ref(v_l_771_);
v_r_772_ = lean_ctor_get(v_impl_684_, 4);
v_k_773_ = lean_ctor_get(v_impl_684_, 1);
v_v_774_ = lean_ctor_get(v_impl_684_, 2);
v_isSharedCheck_785_ = !lean_is_exclusive(v_impl_684_);
if (v_isSharedCheck_785_ == 0)
{
lean_object* v_unused_786_; lean_object* v_unused_787_; 
v_unused_786_ = lean_ctor_get(v_impl_684_, 3);
lean_dec(v_unused_786_);
v_unused_787_ = lean_ctor_get(v_impl_684_, 0);
lean_dec(v_unused_787_);
v___x_776_ = v_impl_684_;
v_isShared_777_ = v_isSharedCheck_785_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_r_772_);
lean_inc(v_v_774_);
lean_inc(v_k_773_);
lean_dec(v_impl_684_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_785_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_778_; lean_object* v___x_780_; 
v___x_778_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_772_);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 3, v_r_772_);
lean_ctor_set(v___x_776_, 2, v_v_538_);
lean_ctor_set(v___x_776_, 1, v_k_537_);
lean_ctor_set(v___x_776_, 0, v___x_685_);
v___x_780_ = v___x_776_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_784_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_784_, 3, v_r_772_);
lean_ctor_set(v_reuseFailAlloc_784_, 4, v_r_772_);
v___x_780_ = v_reuseFailAlloc_784_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_782_; 
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 4, v___x_780_);
lean_ctor_set(v___x_542_, 3, v_l_771_);
lean_ctor_set(v___x_542_, 2, v_v_774_);
lean_ctor_set(v___x_542_, 1, v_k_773_);
lean_ctor_set(v___x_542_, 0, v___x_778_);
v___x_782_ = v___x_542_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_778_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_k_773_);
lean_ctor_set(v_reuseFailAlloc_783_, 2, v_v_774_);
lean_ctor_set(v_reuseFailAlloc_783_, 3, v_l_771_);
lean_ctor_set(v_reuseFailAlloc_783_, 4, v___x_780_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
}
else
{
lean_object* v_r_788_; 
v_r_788_ = lean_ctor_get(v_impl_684_, 4);
lean_inc(v_r_788_);
if (!lean_is_scalar(v_r_788_))
{
lean_object* v_k_789_; lean_object* v_v_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_813_; 
lean_inc(v_l_771_);
v_k_789_ = lean_ctor_get(v_impl_684_, 1);
v_v_790_ = lean_ctor_get(v_impl_684_, 2);
v_isSharedCheck_813_ = !lean_is_exclusive(v_impl_684_);
if (v_isSharedCheck_813_ == 0)
{
lean_object* v_unused_814_; lean_object* v_unused_815_; lean_object* v_unused_816_; 
v_unused_814_ = lean_ctor_get(v_impl_684_, 4);
lean_dec(v_unused_814_);
v_unused_815_ = lean_ctor_get(v_impl_684_, 3);
lean_dec(v_unused_815_);
v_unused_816_ = lean_ctor_get(v_impl_684_, 0);
lean_dec(v_unused_816_);
v___x_792_ = v_impl_684_;
v_isShared_793_ = v_isSharedCheck_813_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_v_790_);
lean_inc(v_k_789_);
lean_dec(v_impl_684_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_813_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v_k_794_; lean_object* v_v_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_809_; 
v_k_794_ = lean_ctor_get(v_r_788_, 1);
v_v_795_ = lean_ctor_get(v_r_788_, 2);
v_isSharedCheck_809_ = !lean_is_exclusive(v_r_788_);
if (v_isSharedCheck_809_ == 0)
{
lean_object* v_unused_810_; lean_object* v_unused_811_; lean_object* v_unused_812_; 
v_unused_810_ = lean_ctor_get(v_r_788_, 4);
lean_dec(v_unused_810_);
v_unused_811_ = lean_ctor_get(v_r_788_, 3);
lean_dec(v_unused_811_);
v_unused_812_ = lean_ctor_get(v_r_788_, 0);
lean_dec(v_unused_812_);
v___x_797_ = v_r_788_;
v_isShared_798_ = v_isSharedCheck_809_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_v_795_);
lean_inc(v_k_794_);
lean_dec(v_r_788_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_809_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_799_; lean_object* v___x_801_; 
v___x_799_ = lean_unsigned_to_nat(3u);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 4, v_l_771_);
lean_ctor_set(v___x_797_, 3, v_l_771_);
lean_ctor_set(v___x_797_, 2, v_v_790_);
lean_ctor_set(v___x_797_, 1, v_k_789_);
lean_ctor_set(v___x_797_, 0, v___x_685_);
v___x_801_ = v___x_797_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v_k_789_);
lean_ctor_set(v_reuseFailAlloc_808_, 2, v_v_790_);
lean_ctor_set(v_reuseFailAlloc_808_, 3, v_l_771_);
lean_ctor_set(v_reuseFailAlloc_808_, 4, v_l_771_);
v___x_801_ = v_reuseFailAlloc_808_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
lean_object* v___x_803_; 
if (v_isShared_793_ == 0)
{
lean_ctor_set(v___x_792_, 4, v_l_771_);
lean_ctor_set(v___x_792_, 2, v_v_538_);
lean_ctor_set(v___x_792_, 1, v_k_537_);
lean_ctor_set(v___x_792_, 0, v___x_685_);
v___x_803_ = v___x_792_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_807_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_807_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_807_, 3, v_l_771_);
lean_ctor_set(v_reuseFailAlloc_807_, 4, v_l_771_);
v___x_803_ = v_reuseFailAlloc_807_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
lean_object* v___x_805_; 
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 4, v___x_803_);
lean_ctor_set(v___x_542_, 3, v___x_801_);
lean_ctor_set(v___x_542_, 2, v_v_795_);
lean_ctor_set(v___x_542_, 1, v_k_794_);
lean_ctor_set(v___x_542_, 0, v___x_799_);
v___x_805_ = v___x_542_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_799_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_k_794_);
lean_ctor_set(v_reuseFailAlloc_806_, 2, v_v_795_);
lean_ctor_set(v_reuseFailAlloc_806_, 3, v___x_801_);
lean_ctor_set(v_reuseFailAlloc_806_, 4, v___x_803_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
}
}
}
else
{
lean_object* v___x_817_; lean_object* v___x_819_; 
v___x_817_ = lean_unsigned_to_nat(2u);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 4, v_r_788_);
lean_ctor_set(v___x_542_, 3, v_impl_684_);
lean_ctor_set(v___x_542_, 0, v___x_817_);
v___x_819_ = v___x_542_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_817_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v_k_537_);
lean_ctor_set(v_reuseFailAlloc_820_, 2, v_v_538_);
lean_ctor_set(v_reuseFailAlloc_820_, 3, v_impl_684_);
lean_ctor_set(v_reuseFailAlloc_820_, 4, v_r_788_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
return v___x_819_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_822_ = lean_unsigned_to_nat(1u);
v___x_823_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
lean_ctor_set(v___x_823_, 1, v_k_533_);
lean_ctor_set(v___x_823_, 2, v_v_534_);
lean_ctor_set(v___x_823_, 3, v_t_535_);
lean_ctor_set(v___x_823_, 4, v_t_535_);
return v___x_823_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0(lean_object* v___y_824_){
_start:
{
lean_object* v___x_826_; lean_object* v_producers_827_; lean_object* v_waiters_828_; lean_object* v_capacity_829_; lean_object* v_size_830_; lean_object* v_buffer_831_; lean_object* v_write_832_; lean_object* v_read_833_; lean_object* v_receivers_834_; lean_object* v_nextId_835_; uint8_t v_closed_836_; lean_object* v_pos_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_849_; 
v___x_826_ = lean_st_ref_take(v___y_824_);
v_producers_827_ = lean_ctor_get(v___x_826_, 0);
v_waiters_828_ = lean_ctor_get(v___x_826_, 1);
v_capacity_829_ = lean_ctor_get(v___x_826_, 2);
v_size_830_ = lean_ctor_get(v___x_826_, 3);
v_buffer_831_ = lean_ctor_get(v___x_826_, 4);
v_write_832_ = lean_ctor_get(v___x_826_, 5);
v_read_833_ = lean_ctor_get(v___x_826_, 6);
v_receivers_834_ = lean_ctor_get(v___x_826_, 7);
v_nextId_835_ = lean_ctor_get(v___x_826_, 8);
v_closed_836_ = lean_ctor_get_uint8(v___x_826_, sizeof(void*)*10);
v_pos_837_ = lean_ctor_get(v___x_826_, 9);
v_isSharedCheck_849_ = !lean_is_exclusive(v___x_826_);
if (v_isSharedCheck_849_ == 0)
{
v___x_839_ = v___x_826_;
v_isShared_840_ = v_isSharedCheck_849_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_pos_837_);
lean_inc(v_nextId_835_);
lean_inc(v_receivers_834_);
lean_inc(v_read_833_);
lean_inc(v_write_832_);
lean_inc(v_buffer_831_);
lean_inc(v_size_830_);
lean_inc(v_capacity_829_);
lean_inc(v_waiters_828_);
lean_inc(v_producers_827_);
lean_dec(v___x_826_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_849_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_845_; 
lean_inc(v_pos_837_);
lean_inc(v_nextId_835_);
v___x_841_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(v_nextId_835_, v_pos_837_, v_receivers_834_);
v___x_842_ = lean_unsigned_to_nat(1u);
v___x_843_ = lean_nat_add(v_nextId_835_, v___x_842_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 8, v___x_843_);
lean_ctor_set(v___x_839_, 7, v___x_841_);
v___x_845_ = v___x_839_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_producers_827_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v_waiters_828_);
lean_ctor_set(v_reuseFailAlloc_848_, 2, v_capacity_829_);
lean_ctor_set(v_reuseFailAlloc_848_, 3, v_size_830_);
lean_ctor_set(v_reuseFailAlloc_848_, 4, v_buffer_831_);
lean_ctor_set(v_reuseFailAlloc_848_, 5, v_write_832_);
lean_ctor_set(v_reuseFailAlloc_848_, 6, v_read_833_);
lean_ctor_set(v_reuseFailAlloc_848_, 7, v___x_841_);
lean_ctor_set(v_reuseFailAlloc_848_, 8, v___x_843_);
lean_ctor_set(v_reuseFailAlloc_848_, 9, v_pos_837_);
lean_ctor_set_uint8(v_reuseFailAlloc_848_, sizeof(void*)*10, v_closed_836_);
v___x_845_ = v_reuseFailAlloc_848_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_846_ = lean_st_ref_put(v___y_824_, v___x_845_);
v___x_847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_847_, 0, v_nextId_835_);
return v___x_847_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0___boxed(lean_object* v___y_850_, lean_object* v___y_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___lam__0(v___y_850_);
lean_dec(v___y_850_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(lean_object* v_bd_854_){
_start:
{
lean_object* v___f_856_; lean_object* v___x_857_; 
v___f_856_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___closed__0));
lean_inc_ref(v_bd_854_);
v___x_857_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_bd_854_, v___f_856_);
if (lean_ptr_tag(v___x_857_) == 0)
{
lean_object* v_a_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_866_; 
v_a_858_ = lean_ctor_get(v___x_857_, 0);
v_isSharedCheck_866_ = !lean_is_exclusive(v___x_857_);
if (v_isSharedCheck_866_ == 0)
{
v___x_860_ = v___x_857_;
v_isShared_861_ = v_isSharedCheck_866_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_a_858_);
lean_dec(v___x_857_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_866_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_862_; lean_object* v___x_864_; 
v___x_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_862_, 0, v_bd_854_);
lean_ctor_set(v___x_862_, 1, v_a_858_);
if (v_isShared_861_ == 0)
{
lean_ctor_set(v___x_860_, 0, v___x_862_);
v___x_864_ = v___x_860_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v___x_862_);
v___x_864_ = v_reuseFailAlloc_865_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
return v___x_864_;
}
}
}
else
{
lean_object* v_a_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_874_; 
lean_dec_ref(v_bd_854_);
v_a_867_ = lean_ctor_get(v___x_857_, 0);
v_isSharedCheck_874_ = !lean_is_exclusive(v___x_857_);
if (v_isSharedCheck_874_ == 0)
{
v___x_869_ = v___x_857_;
v_isShared_870_ = v_isSharedCheck_874_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_a_867_);
lean_dec(v___x_857_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_874_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
lean_object* v___x_872_; 
if (v_isShared_870_ == 0)
{
v___x_872_ = v___x_869_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v_a_867_);
v___x_872_ = v_reuseFailAlloc_873_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
return v___x_872_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg___boxed(lean_object* v_bd_875_, lean_object* v_a_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_bd_875_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe(lean_object* v_00_u03b1_878_, lean_object* v_bd_879_){
_start:
{
lean_object* v___x_881_; 
v___x_881_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_bd_879_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___boxed(lean_object* v_00_u03b1_882_, lean_object* v_bd_883_, lean_object* v_a_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe(v_00_u03b1_882_, v_bd_883_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0(lean_object* v_00_u03b2_886_, lean_object* v_k_887_, lean_object* v_v_888_, lean_object* v_t_889_, lean_object* v_hl_890_){
_start:
{
lean_object* v___x_891_; 
v___x_891_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__0___redArg(v_k_887_, v_v_888_, v_t_889_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0(lean_object* v_toApplicative_892_, lean_object* v_a_893_){
_start:
{
lean_object* v_size_894_; lean_object* v_toPure_895_; lean_object* v___x_896_; uint8_t v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
v_size_894_ = lean_ctor_get(v_a_893_, 3);
v_toPure_895_ = lean_ctor_get(v_toApplicative_892_, 1);
lean_inc(v_toPure_895_);
lean_dec_ref(v_toApplicative_892_);
v___x_896_ = lean_unsigned_to_nat(0u);
v___x_897_ = lean_nat_dec_eq(v_size_894_, v___x_896_);
v___x_898_ = lean_box(v___x_897_);
v___x_899_ = lean_apply_2(v_toPure_895_, lean_box(0), v___x_898_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0___boxed(lean_object* v_toApplicative_900_, lean_object* v_a_901_){
_start:
{
lean_object* v_res_902_; 
v_res_902_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0(v_toApplicative_900_, v_a_901_);
lean_dec_ref(v_a_901_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_a_905_){
_start:
{
lean_object* v_toApplicative_906_; lean_object* v_toBind_907_; lean_object* v___f_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
v_toApplicative_906_ = lean_ctor_get(v_inst_903_, 0);
lean_inc_ref(v_toApplicative_906_);
v_toBind_907_ = lean_ctor_get(v_inst_903_, 1);
lean_inc(v_toBind_907_);
lean_dec_ref(v_inst_903_);
v___f_908_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_908_, 0, v_toApplicative_906_);
lean_inc(v_a_905_);
v___x_909_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_909_, 0, lean_box(0));
lean_closure_set(v___x_909_, 1, lean_box(0));
lean_closure_set(v___x_909_, 2, v_a_905_);
v___x_910_ = lean_apply_2(v_inst_904_, lean_box(0), v___x_909_);
v___x_911_ = lean_apply_4(v_toBind_907_, lean_box(0), lean_box(0), v___x_910_, v___f_908_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg___boxed(lean_object* v_inst_912_, lean_object* v_inst_913_, lean_object* v_a_914_){
_start:
{
lean_object* v_res_915_; 
v_res_915_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(v_inst_912_, v_inst_913_, v_a_914_);
lean_dec(v_a_914_);
return v_res_915_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty(lean_object* v_m_916_, lean_object* v_00_u03b1_917_, lean_object* v_inst_918_, lean_object* v_inst_919_, lean_object* v_a_920_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(v_inst_918_, v_inst_919_, v_a_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___boxed(lean_object* v_m_922_, lean_object* v_00_u03b1_923_, lean_object* v_inst_924_, lean_object* v_inst_925_, lean_object* v_a_926_){
_start:
{
lean_object* v_res_927_; 
v_res_927_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty(v_m_922_, v_00_u03b1_923_, v_inst_924_, v_inst_925_, v_a_926_);
lean_dec(v_a_926_);
return v_res_927_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg(lean_object* v_a_928_){
_start:
{
lean_object* v___x_930_; lean_object* v_capacity_931_; lean_object* v_size_932_; uint8_t v___x_933_; 
v___x_930_ = lean_st_ref_get(v_a_928_);
v_capacity_931_ = lean_ctor_get(v___x_930_, 2);
lean_inc(v_capacity_931_);
v_size_932_ = lean_ctor_get(v___x_930_, 3);
lean_inc(v_size_932_);
lean_dec(v___x_930_);
v___x_933_ = lean_nat_dec_le(v_capacity_931_, v_size_932_);
lean_dec(v_size_932_);
lean_dec(v_capacity_931_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg___boxed(lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
uint8_t v_res_936_; lean_object* v_r_937_; 
v_res_936_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg(v_a_934_);
lean_dec(v_a_934_);
v_r_937_ = lean_box(v_res_936_);
return v_r_937_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull(lean_object* v_00_u03b1_938_, lean_object* v_a_939_){
_start:
{
uint8_t v___x_941_; 
v___x_941_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg(v_a_939_);
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___boxed(lean_object* v_00_u03b1_942_, lean_object* v_a_943_, lean_object* v_a_944_){
_start:
{
uint8_t v_res_945_; lean_object* v_r_946_; 
v_res_945_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull(v_00_u03b1_942_, v_a_943_);
lean_dec(v_a_943_);
v_r_946_ = lean_box(v_res_945_);
return v_r_946_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg(lean_object* v_value_947_, lean_object* v_st_948_){
_start:
{
lean_object* v_producers_950_; lean_object* v_waiters_951_; lean_object* v_capacity_952_; lean_object* v_size_953_; lean_object* v_buffer_954_; lean_object* v_write_955_; lean_object* v_read_956_; lean_object* v_receivers_957_; lean_object* v_nextId_958_; uint8_t v_closed_959_; lean_object* v_pos_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_980_; 
v_producers_950_ = lean_ctor_get(v_st_948_, 0);
v_waiters_951_ = lean_ctor_get(v_st_948_, 1);
v_capacity_952_ = lean_ctor_get(v_st_948_, 2);
v_size_953_ = lean_ctor_get(v_st_948_, 3);
v_buffer_954_ = lean_ctor_get(v_st_948_, 4);
v_write_955_ = lean_ctor_get(v_st_948_, 5);
v_read_956_ = lean_ctor_get(v_st_948_, 6);
v_receivers_957_ = lean_ctor_get(v_st_948_, 7);
v_nextId_958_ = lean_ctor_get(v_st_948_, 8);
v_closed_959_ = lean_ctor_get_uint8(v_st_948_, sizeof(void*)*10);
v_pos_960_ = lean_ctor_get(v_st_948_, 9);
v_isSharedCheck_980_ = !lean_is_exclusive(v_st_948_);
if (v_isSharedCheck_980_ == 0)
{
v___x_962_ = v_st_948_;
v_isShared_963_ = v_isSharedCheck_980_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_pos_960_);
lean_inc(v_nextId_958_);
lean_inc(v_receivers_957_);
lean_inc(v_read_956_);
lean_inc(v_write_955_);
lean_inc(v_buffer_954_);
lean_inc(v_size_953_);
lean_inc(v_capacity_952_);
lean_inc(v_waiters_951_);
lean_inc(v_producers_950_);
lean_dec(v_st_948_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_980_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v_tailRef_964_; lean_object* v___x_965_; lean_object* v___y_967_; 
v_tailRef_964_ = lean_array_fget_borrowed(v_buffer_954_, v_write_955_);
v___x_965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_965_, 0, v_value_947_);
if (!lean_is_scalar(v_receivers_957_))
{
lean_object* v_size_978_; 
v_size_978_ = lean_ctor_get(v_receivers_957_, 0);
lean_inc(v_size_978_);
v___y_967_ = v_size_978_;
goto v___jp_966_;
}
else
{
lean_object* v___x_979_; 
v___x_979_ = lean_unsigned_to_nat(0u);
v___y_967_ = v___x_979_;
goto v___jp_966_;
}
v___jp_966_:
{
lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_976_; 
lean_inc(v_pos_960_);
v___x_968_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_968_, 0, v___x_965_);
lean_ctor_set(v___x_968_, 1, v_pos_960_);
lean_ctor_set(v___x_968_, 2, v___y_967_);
v___x_969_ = lean_st_ref_swap(v_tailRef_964_, v___x_968_);
lean_dec(v___x_969_);
v___x_970_ = lean_unsigned_to_nat(1u);
v___x_971_ = lean_nat_add(v_write_955_, v___x_970_);
lean_dec(v_write_955_);
v___x_972_ = lean_nat_mod(v___x_971_, v_capacity_952_);
lean_dec(v___x_971_);
v___x_973_ = lean_nat_add(v_size_953_, v___x_970_);
lean_dec(v_size_953_);
v___x_974_ = lean_nat_add(v_pos_960_, v___x_970_);
lean_dec(v_pos_960_);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 9, v___x_974_);
lean_ctor_set(v___x_962_, 5, v___x_972_);
lean_ctor_set(v___x_962_, 3, v___x_973_);
v___x_976_ = v___x_962_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_producers_950_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_waiters_951_);
lean_ctor_set(v_reuseFailAlloc_977_, 2, v_capacity_952_);
lean_ctor_set(v_reuseFailAlloc_977_, 3, v___x_973_);
lean_ctor_set(v_reuseFailAlloc_977_, 4, v_buffer_954_);
lean_ctor_set(v_reuseFailAlloc_977_, 5, v___x_972_);
lean_ctor_set(v_reuseFailAlloc_977_, 6, v_read_956_);
lean_ctor_set(v_reuseFailAlloc_977_, 7, v_receivers_957_);
lean_ctor_set(v_reuseFailAlloc_977_, 8, v_nextId_958_);
lean_ctor_set(v_reuseFailAlloc_977_, 9, v___x_974_);
lean_ctor_set_uint8(v_reuseFailAlloc_977_, sizeof(void*)*10, v_closed_959_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
return v___x_976_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg___boxed(lean_object* v_value_981_, lean_object* v_st_982_, lean_object* v_a_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg(v_value_981_, v_st_982_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue(lean_object* v_00_u03b1_985_, lean_object* v_value_986_, lean_object* v_st_987_){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg(v_value_986_, v_st_987_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___boxed(lean_object* v_00_u03b1_990_, lean_object* v_value_991_, lean_object* v_st_992_, lean_object* v_a_993_){
_start:
{
lean_object* v_res_994_; 
v_res_994_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue(v_00_u03b1_990_, v_value_991_, v_st_992_);
return v_res_994_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(lean_object* v_st_995_){
_start:
{
lean_object* v_producers_996_; lean_object* v_waiters_997_; lean_object* v_capacity_998_; lean_object* v_size_999_; lean_object* v_buffer_1000_; lean_object* v_write_1001_; lean_object* v_read_1002_; lean_object* v_receivers_1003_; lean_object* v_nextId_1004_; uint8_t v_closed_1005_; lean_object* v_pos_1006_; lean_object* v___x_1008_; uint8_t v_isShared_1009_; uint8_t v_isSharedCheck_1017_; 
v_producers_996_ = lean_ctor_get(v_st_995_, 0);
v_waiters_997_ = lean_ctor_get(v_st_995_, 1);
v_capacity_998_ = lean_ctor_get(v_st_995_, 2);
v_size_999_ = lean_ctor_get(v_st_995_, 3);
v_buffer_1000_ = lean_ctor_get(v_st_995_, 4);
v_write_1001_ = lean_ctor_get(v_st_995_, 5);
v_read_1002_ = lean_ctor_get(v_st_995_, 6);
v_receivers_1003_ = lean_ctor_get(v_st_995_, 7);
v_nextId_1004_ = lean_ctor_get(v_st_995_, 8);
v_closed_1005_ = lean_ctor_get_uint8(v_st_995_, sizeof(void*)*10);
v_pos_1006_ = lean_ctor_get(v_st_995_, 9);
v_isSharedCheck_1017_ = !lean_is_exclusive(v_st_995_);
if (v_isSharedCheck_1017_ == 0)
{
v___x_1008_ = v_st_995_;
v_isShared_1009_ = v_isSharedCheck_1017_;
goto v_resetjp_1007_;
}
else
{
lean_inc(v_pos_1006_);
lean_inc(v_nextId_1004_);
lean_inc(v_receivers_1003_);
lean_inc(v_read_1002_);
lean_inc(v_write_1001_);
lean_inc(v_buffer_1000_);
lean_inc(v_size_999_);
lean_inc(v_capacity_998_);
lean_inc(v_waiters_997_);
lean_inc(v_producers_996_);
lean_dec(v_st_995_);
v___x_1008_ = lean_box(0);
v_isShared_1009_ = v_isSharedCheck_1017_;
goto v_resetjp_1007_;
}
v_resetjp_1007_:
{
lean_object* v___x_1010_; lean_object* v_size_1011_; lean_object* v___x_1012_; lean_object* v_read_1013_; lean_object* v___x_1015_; 
v___x_1010_ = lean_unsigned_to_nat(1u);
v_size_1011_ = lean_nat_sub(v_size_999_, v___x_1010_);
lean_dec(v_size_999_);
v___x_1012_ = lean_nat_add(v_read_1002_, v___x_1010_);
lean_dec(v_read_1002_);
v_read_1013_ = lean_nat_mod(v___x_1012_, v_capacity_998_);
lean_dec(v___x_1012_);
if (v_isShared_1009_ == 0)
{
lean_ctor_set(v___x_1008_, 6, v_read_1013_);
lean_ctor_set(v___x_1008_, 3, v_size_1011_);
v___x_1015_ = v___x_1008_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_producers_996_);
lean_ctor_set(v_reuseFailAlloc_1016_, 1, v_waiters_997_);
lean_ctor_set(v_reuseFailAlloc_1016_, 2, v_capacity_998_);
lean_ctor_set(v_reuseFailAlloc_1016_, 3, v_size_1011_);
lean_ctor_set(v_reuseFailAlloc_1016_, 4, v_buffer_1000_);
lean_ctor_set(v_reuseFailAlloc_1016_, 5, v_write_1001_);
lean_ctor_set(v_reuseFailAlloc_1016_, 6, v_read_1013_);
lean_ctor_set(v_reuseFailAlloc_1016_, 7, v_receivers_1003_);
lean_ctor_set(v_reuseFailAlloc_1016_, 8, v_nextId_1004_);
lean_ctor_set(v_reuseFailAlloc_1016_, 9, v_pos_1006_);
lean_ctor_set_uint8(v_reuseFailAlloc_1016_, sizeof(void*)*10, v_closed_1005_);
v___x_1015_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
return v___x_1015_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue(lean_object* v_00_u03b1_1018_, lean_object* v_st_1019_){
_start:
{
lean_object* v___x_1020_; 
v___x_1020_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v_st_1019_);
return v___x_1020_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0(lean_object* v_toApplicative_1021_, lean_object* v_place_1022_, lean_object* v_a_1023_){
_start:
{
lean_object* v_capacity_1024_; lean_object* v_buffer_1025_; lean_object* v_toPure_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v_capacity_1024_ = lean_ctor_get(v_a_1023_, 2);
v_buffer_1025_ = lean_ctor_get(v_a_1023_, 4);
v_toPure_1026_ = lean_ctor_get(v_toApplicative_1021_, 1);
lean_inc(v_toPure_1026_);
lean_dec_ref(v_toApplicative_1021_);
v___x_1027_ = lean_nat_mod(v_place_1022_, v_capacity_1024_);
v___x_1028_ = lean_array_fget_borrowed(v_buffer_1025_, v___x_1027_);
lean_dec(v___x_1027_);
lean_inc(v___x_1028_);
v___x_1029_ = lean_apply_2(v_toPure_1026_, lean_box(0), v___x_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0___boxed(lean_object* v_toApplicative_1030_, lean_object* v_place_1031_, lean_object* v_a_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0(v_toApplicative_1030_, v_place_1031_, v_a_1032_);
lean_dec_ref(v_a_1032_);
lean_dec(v_place_1031_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(lean_object* v_inst_1034_, lean_object* v_inst_1035_, lean_object* v_place_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v_toApplicative_1038_; lean_object* v_toBind_1039_; lean_object* v___f_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v_toApplicative_1038_ = lean_ctor_get(v_inst_1034_, 0);
lean_inc_ref(v_toApplicative_1038_);
v_toBind_1039_ = lean_ctor_get(v_inst_1034_, 1);
lean_inc(v_toBind_1039_);
lean_dec_ref(v_inst_1034_);
v___f_1040_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1040_, 0, v_toApplicative_1038_);
lean_closure_set(v___f_1040_, 1, v_place_1036_);
lean_inc(v_a_1037_);
v___x_1041_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1041_, 0, lean_box(0));
lean_closure_set(v___x_1041_, 1, lean_box(0));
lean_closure_set(v___x_1041_, 2, v_a_1037_);
v___x_1042_ = lean_apply_2(v_inst_1035_, lean_box(0), v___x_1041_);
v___x_1043_ = lean_apply_4(v_toBind_1039_, lean_box(0), lean_box(0), v___x_1042_, v___f_1040_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg___boxed(lean_object* v_inst_1044_, lean_object* v_inst_1045_, lean_object* v_place_1046_, lean_object* v_a_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_1044_, v_inst_1045_, v_place_1046_, v_a_1047_);
lean_dec(v_a_1047_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot(lean_object* v_m_1049_, lean_object* v_00_u03b1_1050_, lean_object* v_inst_1051_, lean_object* v_inst_1052_, lean_object* v_place_1053_, lean_object* v_a_1054_){
_start:
{
lean_object* v___x_1055_; 
v___x_1055_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_1051_, v_inst_1052_, v_place_1053_, v_a_1054_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___boxed(lean_object* v_m_1056_, lean_object* v_00_u03b1_1057_, lean_object* v_inst_1058_, lean_object* v_inst_1059_, lean_object* v_place_1060_, lean_object* v_a_1061_){
_start:
{
lean_object* v_res_1062_; 
v_res_1062_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot(v_m_1056_, v_00_u03b1_1057_, v_inst_1058_, v_inst_1059_, v_place_1060_, v_a_1061_);
lean_dec(v_a_1061_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg(lean_object* v_as_1063_, size_t v_sz_1064_, size_t v_i_1065_, lean_object* v_b_1066_){
_start:
{
uint8_t v___x_1068_; 
v___x_1068_ = lean_usize_dec_lt(v_i_1065_, v_sz_1064_);
if (v___x_1068_ == 0)
{
return v_b_1066_;
}
else
{
lean_object* v___x_1069_; lean_object* v_a_1070_; lean_object* v___x_1071_; size_t v___x_1072_; size_t v___x_1073_; 
v___x_1069_ = lean_box(0);
v_a_1070_ = lean_array_uget_borrowed(v_as_1063_, v_i_1065_);
v___x_1071_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_a_1070_, v___x_1068_);
v___x_1072_ = ((size_t)1ULL);
v___x_1073_ = lean_usize_add(v_i_1065_, v___x_1072_);
v_i_1065_ = v___x_1073_;
v_b_1066_ = v___x_1069_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg___boxed(lean_object* v_as_1075_, lean_object* v_sz_1076_, lean_object* v_i_1077_, lean_object* v_b_1078_, lean_object* v___y_1079_){
_start:
{
size_t v_sz_boxed_1080_; size_t v_i_boxed_1081_; lean_object* v_res_1082_; 
v_sz_boxed_1080_ = lean_unbox_usize(v_sz_1076_);
lean_dec(v_sz_1076_);
v_i_boxed_1081_ = lean_unbox_usize(v_i_1077_);
lean_dec(v_i_1077_);
v_res_1082_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg(v_as_1075_, v_sz_boxed_1080_, v_i_boxed_1081_, v_b_1078_);
lean_dec_ref(v_as_1075_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(lean_object* v_v_1083_, lean_object* v_a_1084_){
_start:
{
uint8_t v___x_1086_; 
v___x_1086_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isFull___redArg(v_a_1084_);
if (v___x_1086_ == 0)
{
lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v_producers_1089_; lean_object* v_waiters_1090_; lean_object* v_capacity_1091_; lean_object* v_size_1092_; lean_object* v_buffer_1093_; lean_object* v_write_1094_; lean_object* v_read_1095_; lean_object* v_receivers_1096_; lean_object* v_nextId_1097_; uint8_t v_closed_1098_; lean_object* v_pos_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1118_; 
v___x_1087_ = lean_st_ref_get(v_a_1084_);
v___x_1088_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_enqueue___redArg(v_v_1083_, v___x_1087_);
v_producers_1089_ = lean_ctor_get(v___x_1088_, 0);
v_waiters_1090_ = lean_ctor_get(v___x_1088_, 1);
v_capacity_1091_ = lean_ctor_get(v___x_1088_, 2);
v_size_1092_ = lean_ctor_get(v___x_1088_, 3);
v_buffer_1093_ = lean_ctor_get(v___x_1088_, 4);
v_write_1094_ = lean_ctor_get(v___x_1088_, 5);
v_read_1095_ = lean_ctor_get(v___x_1088_, 6);
v_receivers_1096_ = lean_ctor_get(v___x_1088_, 7);
v_nextId_1097_ = lean_ctor_get(v___x_1088_, 8);
v_closed_1098_ = lean_ctor_get_uint8(v___x_1088_, sizeof(void*)*10);
v_pos_1099_ = lean_ctor_get(v___x_1088_, 9);
v_isSharedCheck_1118_ = !lean_is_exclusive(v___x_1088_);
if (v_isSharedCheck_1118_ == 0)
{
v___x_1101_ = v___x_1088_;
v_isShared_1102_ = v_isSharedCheck_1118_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_pos_1099_);
lean_inc(v_nextId_1097_);
lean_inc(v_receivers_1096_);
lean_inc(v_read_1095_);
lean_inc(v_write_1094_);
lean_inc(v_buffer_1093_);
lean_inc(v_size_1092_);
lean_inc(v_capacity_1091_);
lean_inc(v_waiters_1090_);
lean_inc(v_producers_1089_);
lean_dec(v___x_1088_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1118_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1103_; lean_object* v___x_1105_; 
v___x_1103_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2);
lean_inc(v_receivers_1096_);
if (v_isShared_1102_ == 0)
{
lean_ctor_set(v___x_1101_, 1, v___x_1103_);
v___x_1105_ = v___x_1101_;
goto v_reusejp_1104_;
}
else
{
lean_object* v_reuseFailAlloc_1117_; 
v_reuseFailAlloc_1117_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1117_, 0, v_producers_1089_);
lean_ctor_set(v_reuseFailAlloc_1117_, 1, v___x_1103_);
lean_ctor_set(v_reuseFailAlloc_1117_, 2, v_capacity_1091_);
lean_ctor_set(v_reuseFailAlloc_1117_, 3, v_size_1092_);
lean_ctor_set(v_reuseFailAlloc_1117_, 4, v_buffer_1093_);
lean_ctor_set(v_reuseFailAlloc_1117_, 5, v_write_1094_);
lean_ctor_set(v_reuseFailAlloc_1117_, 6, v_read_1095_);
lean_ctor_set(v_reuseFailAlloc_1117_, 7, v_receivers_1096_);
lean_ctor_set(v_reuseFailAlloc_1117_, 8, v_nextId_1097_);
lean_ctor_set(v_reuseFailAlloc_1117_, 9, v_pos_1099_);
lean_ctor_set_uint8(v_reuseFailAlloc_1117_, sizeof(void*)*10, v_closed_1098_);
v___x_1105_ = v_reuseFailAlloc_1117_;
goto v_reusejp_1104_;
}
v_reusejp_1104_:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; size_t v_sz_1109_; size_t v___x_1110_; lean_object* v___x_1111_; lean_object* v___y_1113_; 
v___x_1106_ = lean_st_ref_swap(v_a_1084_, v___x_1105_);
lean_dec(v___x_1106_);
v___x_1107_ = l_Std_Queue_toArray___redArg(v_waiters_1090_);
v___x_1108_ = lean_box(0);
v_sz_1109_ = lean_array_size(v___x_1107_);
v___x_1110_ = ((size_t)0ULL);
v___x_1111_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg(v___x_1107_, v_sz_1109_, v___x_1110_, v___x_1108_);
lean_dec_ref(v___x_1107_);
if (!lean_is_scalar(v_receivers_1096_))
{
lean_object* v_size_1115_; 
v_size_1115_ = lean_ctor_get(v_receivers_1096_, 0);
lean_inc(v_size_1115_);
lean_dec_ref_known(v_receivers_1096_, 5);
v___y_1113_ = v_size_1115_;
goto v___jp_1112_;
}
else
{
lean_object* v___x_1116_; 
v___x_1116_ = lean_unsigned_to_nat(0u);
v___y_1113_ = v___x_1116_;
goto v___jp_1112_;
}
v___jp_1112_:
{
lean_object* v___x_1114_; 
v___x_1114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1114_, 0, v___y_1113_);
return v___x_1114_;
}
}
}
}
else
{
lean_object* v___x_1119_; 
lean_dec(v_v_1083_);
v___x_1119_ = lean_box(0);
return v___x_1119_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg___boxed(lean_object* v_v_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(v_v_1120_, v_a_1121_);
lean_dec(v_a_1121_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27(lean_object* v_00_u03b1_1124_, lean_object* v_v_1125_, lean_object* v_a_1126_){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(v_v_1125_, v_a_1126_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___boxed(lean_object* v_00_u03b1_1129_, lean_object* v_v_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27(v_00_u03b1_1129_, v_v_1130_, v_a_1131_);
lean_dec(v_a_1131_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0(lean_object* v_00_u03b1_1134_, lean_object* v_as_1135_, size_t v_sz_1136_, size_t v_i_1137_, lean_object* v_b_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___redArg(v_as_1135_, v_sz_1136_, v_i_1137_, v_b_1138_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0___boxed(lean_object* v_00_u03b1_1142_, lean_object* v_as_1143_, lean_object* v_sz_1144_, lean_object* v_i_1145_, lean_object* v_b_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
size_t v_sz_boxed_1149_; size_t v_i_boxed_1150_; lean_object* v_res_1151_; 
v_sz_boxed_1149_ = lean_unbox_usize(v_sz_1144_);
lean_dec(v_sz_1144_);
v_i_boxed_1150_ = lean_unbox_usize(v_i_1145_);
lean_dec(v_i_1145_);
v_res_1151_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27_spec__0(v_00_u03b1_1142_, v_as_1143_, v_sz_boxed_1149_, v_i_boxed_1150_, v_b_1146_, v___y_1147_);
lean_dec(v___y_1147_);
lean_dec_ref(v_as_1143_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(lean_object* v_mutex_1152_, lean_object* v_k_1153_){
_start:
{
lean_object* v_ref_1155_; lean_object* v_mutex_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; 
v_ref_1155_ = lean_ctor_get(v_mutex_1152_, 0);
lean_inc(v_ref_1155_);
v_mutex_1156_ = lean_ctor_get(v_mutex_1152_, 1);
lean_inc(v_mutex_1156_);
lean_dec_ref(v_mutex_1152_);
v___x_1157_ = lean_io_basemutex_lock(v_mutex_1156_);
v___x_1158_ = lean_apply_2(v_k_1153_, v_ref_1155_, lean_box(0));
v___x_1159_ = lean_io_basemutex_unlock(v_mutex_1156_);
lean_dec(v_mutex_1156_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg___boxed(lean_object* v_mutex_1160_, lean_object* v_k_1161_, lean_object* v___y_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_mutex_1160_, v_k_1161_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0(lean_object* v_00_u03b1_1164_, lean_object* v_00_u03b2_1165_, lean_object* v_mutex_1166_, lean_object* v_k_1167_){
_start:
{
lean_object* v___x_1169_; 
v___x_1169_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_mutex_1166_, v_k_1167_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___boxed(lean_object* v_00_u03b1_1170_, lean_object* v_00_u03b2_1171_, lean_object* v_mutex_1172_, lean_object* v_k_1173_, lean_object* v___y_1174_){
_start:
{
lean_object* v_res_1175_; 
v_res_1175_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0(v_00_u03b1_1170_, v_00_u03b2_1171_, v_mutex_1172_, v_k_1173_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0(lean_object* v_v_1178_, lean_object* v___y_1179_){
_start:
{
lean_object* v___x_1181_; uint8_t v_closed_1182_; 
v___x_1181_ = lean_st_ref_get(v___y_1179_);
v_closed_1182_ = lean_ctor_get_uint8(v___x_1181_, sizeof(void*)*10);
lean_dec(v___x_1181_);
if (v_closed_1182_ == 0)
{
lean_object* v___x_1183_; lean_object* v_receivers_1184_; 
v___x_1183_ = lean_st_ref_get(v___y_1179_);
v_receivers_1184_ = lean_ctor_get(v___x_1183_, 7);
lean_inc(v_receivers_1184_);
lean_dec(v___x_1183_);
if (!lean_is_scalar(v_receivers_1184_))
{
lean_object* v___x_1185_; 
lean_dec_ref_known(v_receivers_1184_, 5);
v___x_1185_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(v_v_1178_, v___y_1179_);
return v___x_1185_;
}
else
{
lean_object* v___x_1186_; 
lean_dec(v_v_1178_);
v___x_1186_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___closed__0));
return v___x_1186_;
}
}
else
{
lean_object* v___x_1187_; 
lean_dec(v_v_1178_);
v___x_1187_ = lean_box(0);
return v___x_1187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___boxed(lean_object* v_v_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_){
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0(v_v_1188_, v___y_1189_);
lean_dec(v___y_1189_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(lean_object* v_ch_1192_, lean_object* v_v_1193_){
_start:
{
lean_object* v___f_1195_; lean_object* v___x_1196_; 
v___f_1195_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1195_, 0, v_v_1193_);
v___x_1196_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_ch_1192_, v___f_1195_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg___boxed(lean_object* v_ch_1197_, lean_object* v_v_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v_res_1200_; 
v_res_1200_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_1197_, v_v_1198_);
return v_res_1200_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend(lean_object* v_00_u03b1_1201_, lean_object* v_ch_1202_, lean_object* v_v_1203_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_1202_, v_v_1203_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___boxed(lean_object* v_00_u03b1_1206_, lean_object* v_ch_1207_, lean_object* v_v_1208_, lean_object* v_a_1209_){
_start:
{
lean_object* v_res_1210_; 
v_res_1210_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend(v_00_u03b1_1206_, v_ch_1207_, v_v_1208_);
return v_res_1210_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; 
v___x_1213_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__0));
v___x_1214_ = lean_task_pure(v___x_1213_);
return v___x_1214_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__2));
v___x_1219_ = lean_task_pure(v___x_1218_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1(lean_object* v_v_1220_, lean_object* v___f_1221_, lean_object* v___y_1222_){
_start:
{
lean_object* v___x_1224_; uint8_t v_closed_1225_; 
v___x_1224_ = lean_st_ref_get(v___y_1222_);
v_closed_1225_ = lean_ctor_get_uint8(v___x_1224_, sizeof(void*)*10);
lean_dec(v___x_1224_);
if (v_closed_1225_ == 0)
{
lean_object* v___x_1226_; lean_object* v_receivers_1227_; 
v___x_1226_ = lean_st_ref_get(v___y_1222_);
v_receivers_1227_ = lean_ctor_get(v___x_1226_, 7);
lean_inc(v_receivers_1227_);
lean_dec(v___x_1226_);
if (!lean_is_scalar(v_receivers_1227_))
{
lean_object* v___x_1228_; 
lean_dec_ref_known(v_receivers_1227_, 5);
v___x_1228_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend_x27___redArg(v_v_1220_, v___y_1222_);
if (lean_obj_tag(v___x_1228_) == 1)
{
lean_object* v_val_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1237_; 
lean_dec_ref(v___f_1221_);
v_val_1229_ = lean_ctor_get(v___x_1228_, 0);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1228_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1231_ = v___x_1228_;
v_isShared_1232_ = v_isSharedCheck_1237_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_val_1229_);
lean_dec(v___x_1228_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1237_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1234_; 
if (v_isShared_1232_ == 0)
{
v___x_1234_ = v___x_1231_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_val_1229_);
v___x_1234_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
lean_object* v___x_1235_; 
v___x_1235_ = lean_task_pure(v___x_1234_);
return v___x_1235_;
}
}
}
else
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v_producers_1240_; lean_object* v_waiters_1241_; lean_object* v_capacity_1242_; lean_object* v_size_1243_; lean_object* v_buffer_1244_; lean_object* v_write_1245_; lean_object* v_read_1246_; lean_object* v_receivers_1247_; lean_object* v_nextId_1248_; uint8_t v_closed_1249_; lean_object* v_pos_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1262_; 
lean_dec(v___x_1228_);
v___x_1238_ = lean_io_promise_new();
v___x_1239_ = lean_st_ref_take(v___y_1222_);
v_producers_1240_ = lean_ctor_get(v___x_1239_, 0);
v_waiters_1241_ = lean_ctor_get(v___x_1239_, 1);
v_capacity_1242_ = lean_ctor_get(v___x_1239_, 2);
v_size_1243_ = lean_ctor_get(v___x_1239_, 3);
v_buffer_1244_ = lean_ctor_get(v___x_1239_, 4);
v_write_1245_ = lean_ctor_get(v___x_1239_, 5);
v_read_1246_ = lean_ctor_get(v___x_1239_, 6);
v_receivers_1247_ = lean_ctor_get(v___x_1239_, 7);
v_nextId_1248_ = lean_ctor_get(v___x_1239_, 8);
v_closed_1249_ = lean_ctor_get_uint8(v___x_1239_, sizeof(void*)*10);
v_pos_1250_ = lean_ctor_get(v___x_1239_, 9);
v_isSharedCheck_1262_ = !lean_is_exclusive(v___x_1239_);
if (v_isSharedCheck_1262_ == 0)
{
v___x_1252_ = v___x_1239_;
v_isShared_1253_ = v_isSharedCheck_1262_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_pos_1250_);
lean_inc(v_nextId_1248_);
lean_inc(v_receivers_1247_);
lean_inc(v_read_1246_);
lean_inc(v_write_1245_);
lean_inc(v_buffer_1244_);
lean_inc(v_size_1243_);
lean_inc(v_capacity_1242_);
lean_inc(v_waiters_1241_);
lean_inc(v_producers_1240_);
lean_dec(v___x_1239_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1262_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1254_; lean_object* v___x_1256_; 
lean_inc(v___x_1238_);
v___x_1254_ = l_Std_Queue_enqueue___redArg(v___x_1238_, v_producers_1240_);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 0, v___x_1254_);
v___x_1256_ = v___x_1252_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v___x_1254_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v_waiters_1241_);
lean_ctor_set(v_reuseFailAlloc_1261_, 2, v_capacity_1242_);
lean_ctor_set(v_reuseFailAlloc_1261_, 3, v_size_1243_);
lean_ctor_set(v_reuseFailAlloc_1261_, 4, v_buffer_1244_);
lean_ctor_set(v_reuseFailAlloc_1261_, 5, v_write_1245_);
lean_ctor_set(v_reuseFailAlloc_1261_, 6, v_read_1246_);
lean_ctor_set(v_reuseFailAlloc_1261_, 7, v_receivers_1247_);
lean_ctor_set(v_reuseFailAlloc_1261_, 8, v_nextId_1248_);
lean_ctor_set(v_reuseFailAlloc_1261_, 9, v_pos_1250_);
lean_ctor_set_uint8(v_reuseFailAlloc_1261_, sizeof(void*)*10, v_closed_1249_);
v___x_1256_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; 
v___x_1257_ = lean_st_ref_put(v___y_1222_, v___x_1256_);
v___x_1258_ = lean_io_promise_result_opt(v___x_1238_);
lean_dec(v___x_1238_);
v___x_1259_ = lean_unsigned_to_nat(0u);
v___x_1260_ = lean_io_bind_task(v___x_1258_, v___f_1221_, v___x_1259_, v_closed_1225_);
return v___x_1260_;
}
}
}
}
else
{
lean_object* v___x_1263_; 
lean_dec_ref(v___f_1221_);
lean_dec(v_v_1220_);
v___x_1263_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1, &l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__1);
return v___x_1263_;
}
}
else
{
lean_object* v___x_1264_; 
lean_dec_ref(v___f_1221_);
lean_dec(v_v_1220_);
v___x_1264_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3, &l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3);
return v___x_1264_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___boxed(lean_object* v_v_1265_, lean_object* v___f_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v_res_1269_; 
v_res_1269_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1(v_v_1265_, v___f_1266_, v___y_1267_);
lean_dec(v___y_1267_);
return v_res_1269_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0(lean_object* v_ch_1270_, lean_object* v_v_1271_, lean_object* v_res_1272_){
_start:
{
if (!lean_is_scalar(v_res_1272_))
{
lean_object* v_val_1276_; uint8_t v___x_1277_; 
v_val_1276_ = lean_ctor_get(v_res_1272_, 0);
v___x_1277_ = lean_unbox(v_val_1276_);
if (v___x_1277_ == 0)
{
lean_dec(v_v_1271_);
lean_dec_ref(v_ch_1270_);
goto v___jp_1274_;
}
else
{
lean_object* v___x_1278_; 
v___x_1278_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_1270_, v_v_1271_);
return v___x_1278_;
}
}
else
{
lean_dec(v_v_1271_);
lean_dec_ref(v_ch_1270_);
goto v___jp_1274_;
}
v___jp_1274_:
{
lean_object* v___x_1275_; 
v___x_1275_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3, &l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___closed__3);
return v___x_1275_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0___boxed(lean_object* v_ch_1279_, lean_object* v_v_1280_, lean_object* v_res_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0(v_ch_1279_, v_v_1280_, v_res_1281_);
lean_dec(v_res_1281_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(lean_object* v_ch_1284_, lean_object* v_v_1285_){
_start:
{
lean_object* v___f_1287_; lean_object* v___f_1288_; lean_object* v___x_1289_; 
lean_inc(v_v_1285_);
lean_inc_ref(v_ch_1284_);
v___f_1287_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1287_, 0, v_ch_1284_);
lean_closure_set(v___f_1287_, 1, v_v_1285_);
v___f_1288_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_1288_, 0, v_v_1285_);
lean_closure_set(v___f_1288_, 1, v___f_1287_);
v___x_1289_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_ch_1284_, v___f_1288_);
return v___x_1289_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg___boxed(lean_object* v_ch_1290_, lean_object* v_v_1291_, lean_object* v_a_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_1290_, v_v_1291_);
return v_res_1293_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send(lean_object* v_00_u03b1_1294_, lean_object* v_ch_1295_, lean_object* v_v_1296_){
_start:
{
lean_object* v___x_1298_; 
v___x_1298_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_1295_, v_v_1296_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_send___boxed(lean_object* v_00_u03b1_1299_, lean_object* v_ch_1300_, lean_object* v_v_1301_, lean_object* v_a_1302_){
_start:
{
lean_object* v_res_1303_; 
v_res_1303_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send(v_00_u03b1_1299_, v_ch_1300_, v_v_1301_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(lean_object* v_mutex_1304_, lean_object* v_k_1305_){
_start:
{
lean_object* v_ref_1307_; lean_object* v_mutex_1308_; lean_object* v___x_1309_; lean_object* v_r_1310_; 
v_ref_1307_ = lean_ctor_get(v_mutex_1304_, 0);
lean_inc(v_ref_1307_);
v_mutex_1308_ = lean_ctor_get(v_mutex_1304_, 1);
lean_inc(v_mutex_1308_);
lean_dec_ref(v_mutex_1304_);
v___x_1309_ = lean_io_basemutex_lock(v_mutex_1308_);
v_r_1310_ = lean_apply_2(v_k_1305_, v_ref_1307_, lean_box(0));
if (lean_ptr_tag(v_r_1310_) == 0)
{
lean_object* v_a_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1319_; 
v_a_1311_ = lean_ctor_get(v_r_1310_, 0);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_r_1310_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1313_ = v_r_1310_;
v_isShared_1314_ = v_isSharedCheck_1319_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_a_1311_);
lean_dec(v_r_1310_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1319_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v___x_1315_; lean_object* v___x_1317_; 
v___x_1315_ = lean_io_basemutex_unlock(v_mutex_1308_);
lean_dec(v_mutex_1308_);
if (v_isShared_1314_ == 0)
{
v___x_1317_ = v___x_1313_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v_a_1311_);
v___x_1317_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
return v___x_1317_;
}
}
}
else
{
lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1328_; 
v_a_1320_ = lean_ctor_get(v_r_1310_, 0);
v_isSharedCheck_1328_ = !lean_is_exclusive(v_r_1310_);
if (v_isSharedCheck_1328_ == 0)
{
v___x_1322_ = v_r_1310_;
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_a_1320_);
lean_dec(v_r_1310_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1324_; lean_object* v___x_1326_; 
v___x_1324_ = lean_io_basemutex_unlock(v_mutex_1308_);
lean_dec(v_mutex_1308_);
if (v_isShared_1323_ == 0)
{
v___x_1326_ = v___x_1322_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_a_1320_);
v___x_1326_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
return v___x_1326_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg___boxed(lean_object* v_mutex_1329_, lean_object* v_k_1330_, lean_object* v___y_1331_){
_start:
{
lean_object* v_res_1332_; 
v_res_1332_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(v_mutex_1329_, v_k_1330_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2(lean_object* v_00_u03b1_1333_, lean_object* v_00_u03b2_1334_, lean_object* v_mutex_1335_, lean_object* v_k_1336_){
_start:
{
lean_object* v___x_1338_; 
v___x_1338_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(v_mutex_1335_, v_k_1336_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___boxed(lean_object* v_00_u03b1_1339_, lean_object* v_00_u03b2_1340_, lean_object* v_mutex_1341_, lean_object* v_k_1342_, lean_object* v___y_1343_){
_start:
{
lean_object* v_res_1344_; 
v_res_1344_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2(v_00_u03b1_1339_, v_00_u03b2_1340_, v_mutex_1341_, v_k_1342_);
return v_res_1344_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(uint8_t v___x_1345_, lean_object* v_as_1346_, size_t v_sz_1347_, size_t v_i_1348_, lean_object* v_b_1349_){
_start:
{
uint8_t v___x_1351_; 
v___x_1351_ = lean_usize_dec_lt(v_i_1348_, v_sz_1347_);
if (v___x_1351_ == 0)
{
lean_object* v___x_1352_; 
v___x_1352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1352_, 0, v_b_1349_);
return v___x_1352_;
}
else
{
lean_object* v___x_1353_; lean_object* v_a_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; size_t v___x_1357_; size_t v___x_1358_; 
v___x_1353_ = lean_box(0);
v_a_1354_ = lean_array_uget_borrowed(v_as_1346_, v_i_1348_);
v___x_1355_ = lean_box(v___x_1345_);
v___x_1356_ = lean_io_promise_resolve(v___x_1355_, v_a_1354_);
v___x_1357_ = ((size_t)1ULL);
v___x_1358_ = lean_usize_add(v_i_1348_, v___x_1357_);
v_i_1348_ = v___x_1358_;
v_b_1349_ = v___x_1353_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg___boxed(lean_object* v___x_1360_, lean_object* v_as_1361_, lean_object* v_sz_1362_, lean_object* v_i_1363_, lean_object* v_b_1364_, lean_object* v___y_1365_){
_start:
{
uint8_t v___x_1760__boxed_1366_; size_t v_sz_boxed_1367_; size_t v_i_boxed_1368_; lean_object* v_res_1369_; 
v___x_1760__boxed_1366_ = lean_unbox(v___x_1360_);
v_sz_boxed_1367_ = lean_unbox_usize(v_sz_1362_);
lean_dec(v_sz_1362_);
v_i_boxed_1368_ = lean_unbox_usize(v_i_1363_);
lean_dec(v_i_1363_);
v_res_1369_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(v___x_1760__boxed_1366_, v_as_1361_, v_sz_boxed_1367_, v_i_boxed_1368_, v_b_1364_);
lean_dec_ref(v_as_1361_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(uint8_t v___x_1370_, lean_object* v_as_1371_, size_t v_sz_1372_, size_t v_i_1373_, lean_object* v_b_1374_){
_start:
{
uint8_t v___x_1376_; 
v___x_1376_ = lean_usize_dec_lt(v_i_1373_, v_sz_1372_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; 
v___x_1377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1377_, 0, v_b_1374_);
return v___x_1377_;
}
else
{
lean_object* v___x_1378_; lean_object* v_a_1379_; lean_object* v___x_1380_; size_t v___x_1381_; size_t v___x_1382_; 
v___x_1378_ = lean_box(0);
v_a_1379_ = lean_array_uget_borrowed(v_as_1371_, v_i_1373_);
v___x_1380_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_a_1379_, v___x_1370_);
v___x_1381_ = ((size_t)1ULL);
v___x_1382_ = lean_usize_add(v_i_1373_, v___x_1381_);
v_i_1373_ = v___x_1382_;
v_b_1374_ = v___x_1378_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg___boxed(lean_object* v___x_1384_, lean_object* v_as_1385_, lean_object* v_sz_1386_, lean_object* v_i_1387_, lean_object* v_b_1388_, lean_object* v___y_1389_){
_start:
{
uint8_t v___x_1782__boxed_1390_; size_t v_sz_boxed_1391_; size_t v_i_boxed_1392_; lean_object* v_res_1393_; 
v___x_1782__boxed_1390_ = lean_unbox(v___x_1384_);
v_sz_boxed_1391_ = lean_unbox_usize(v_sz_1386_);
lean_dec(v_sz_1386_);
v_i_boxed_1392_ = lean_unbox_usize(v_i_1387_);
lean_dec(v_i_1387_);
v_res_1393_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(v___x_1782__boxed_1390_, v_as_1385_, v_sz_boxed_1391_, v_i_boxed_1392_, v_b_1388_);
lean_dec_ref(v_as_1385_);
return v_res_1393_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0(lean_object* v___y_1394_){
_start:
{
lean_object* v___x_1396_; uint8_t v_closed_1397_; 
v___x_1396_ = lean_st_ref_get(v___y_1394_);
v_closed_1397_ = lean_ctor_get_uint8(v___x_1396_, sizeof(void*)*10);
if (v_closed_1397_ == 0)
{
lean_object* v_producers_1398_; lean_object* v_waiters_1399_; lean_object* v_capacity_1400_; lean_object* v_size_1401_; lean_object* v_buffer_1402_; lean_object* v_write_1403_; lean_object* v_read_1404_; lean_object* v_receivers_1405_; lean_object* v_nextId_1406_; lean_object* v_pos_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1433_; 
v_producers_1398_ = lean_ctor_get(v___x_1396_, 0);
v_waiters_1399_ = lean_ctor_get(v___x_1396_, 1);
v_capacity_1400_ = lean_ctor_get(v___x_1396_, 2);
v_size_1401_ = lean_ctor_get(v___x_1396_, 3);
v_buffer_1402_ = lean_ctor_get(v___x_1396_, 4);
v_write_1403_ = lean_ctor_get(v___x_1396_, 5);
v_read_1404_ = lean_ctor_get(v___x_1396_, 6);
v_receivers_1405_ = lean_ctor_get(v___x_1396_, 7);
v_nextId_1406_ = lean_ctor_get(v___x_1396_, 8);
v_pos_1407_ = lean_ctor_get(v___x_1396_, 9);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___x_1396_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1409_ = v___x_1396_;
v_isShared_1410_ = v_isSharedCheck_1433_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_pos_1407_);
lean_inc(v_nextId_1406_);
lean_inc(v_receivers_1405_);
lean_inc(v_read_1404_);
lean_inc(v_write_1403_);
lean_inc(v_buffer_1402_);
lean_inc(v_size_1401_);
lean_inc(v_capacity_1400_);
lean_inc(v_waiters_1399_);
lean_inc(v_producers_1398_);
lean_dec(v___x_1396_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1433_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; size_t v_sz_1413_; size_t v___x_1414_; lean_object* v___x_1415_; 
v___x_1411_ = l_Std_Queue_toArray___redArg(v_waiters_1399_);
v___x_1412_ = lean_box(0);
v_sz_1413_ = lean_array_size(v___x_1411_);
v___x_1414_ = ((size_t)0ULL);
v___x_1415_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(v_closed_1397_, v___x_1411_, v_sz_1413_, v___x_1414_, v___x_1412_);
lean_dec_ref(v___x_1411_);
if (lean_ptr_tag(v___x_1415_) == 0)
{
lean_object* v___x_1416_; size_t v_sz_1417_; lean_object* v___x_1418_; 
lean_dec_ref_known(v___x_1415_, 1);
v___x_1416_ = l_Std_Queue_toArray___redArg(v_producers_1398_);
v_sz_1417_ = lean_array_size(v___x_1416_);
v___x_1418_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(v_closed_1397_, v___x_1416_, v_sz_1417_, v___x_1414_, v___x_1412_);
lean_dec_ref(v___x_1416_);
if (lean_ptr_tag(v___x_1418_) == 0)
{
lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1431_; 
v_isSharedCheck_1431_ = !lean_is_exclusive(v___x_1418_);
if (v_isSharedCheck_1431_ == 0)
{
lean_object* v_unused_1432_; 
v_unused_1432_ = lean_ctor_get(v___x_1418_, 0);
lean_dec(v_unused_1432_);
v___x_1420_ = v___x_1418_;
v_isShared_1421_ = v_isSharedCheck_1431_;
goto v_resetjp_1419_;
}
else
{
lean_dec(v___x_1418_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1431_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v___x_1422_; uint8_t v___x_1423_; lean_object* v___x_1425_; 
v___x_1422_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2);
v___x_1423_ = 1;
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 1, v___x_1422_);
lean_ctor_set(v___x_1409_, 0, v___x_1422_);
v___x_1425_ = v___x_1409_;
goto v_reusejp_1424_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1430_, 1, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1430_, 2, v_capacity_1400_);
lean_ctor_set(v_reuseFailAlloc_1430_, 3, v_size_1401_);
lean_ctor_set(v_reuseFailAlloc_1430_, 4, v_buffer_1402_);
lean_ctor_set(v_reuseFailAlloc_1430_, 5, v_write_1403_);
lean_ctor_set(v_reuseFailAlloc_1430_, 6, v_read_1404_);
lean_ctor_set(v_reuseFailAlloc_1430_, 7, v_receivers_1405_);
lean_ctor_set(v_reuseFailAlloc_1430_, 8, v_nextId_1406_);
lean_ctor_set(v_reuseFailAlloc_1430_, 9, v_pos_1407_);
v___x_1425_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1424_;
}
v_reusejp_1424_:
{
lean_object* v___x_1426_; lean_object* v___x_1428_; 
lean_ctor_set_uint8(v___x_1425_, sizeof(void*)*10, v___x_1423_);
v___x_1426_ = lean_st_ref_swap(v___y_1394_, v___x_1425_);
lean_dec(v___x_1426_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v___x_1412_);
v___x_1428_ = v___x_1420_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v___x_1412_);
v___x_1428_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
return v___x_1428_;
}
}
}
}
else
{
lean_del_object(v___x_1409_);
lean_dec(v_pos_1407_);
lean_dec(v_nextId_1406_);
lean_dec(v_receivers_1405_);
lean_dec(v_read_1404_);
lean_dec(v_write_1403_);
lean_dec_ref(v_buffer_1402_);
lean_dec(v_size_1401_);
lean_dec(v_capacity_1400_);
return v___x_1418_;
}
}
else
{
lean_del_object(v___x_1409_);
lean_dec(v_pos_1407_);
lean_dec(v_nextId_1406_);
lean_dec(v_receivers_1405_);
lean_dec(v_read_1404_);
lean_dec(v_write_1403_);
lean_dec_ref(v_buffer_1402_);
lean_dec(v_size_1401_);
lean_dec(v_capacity_1400_);
lean_dec_ref(v_producers_1398_);
return v___x_1415_;
}
}
}
else
{
uint8_t v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
lean_dec(v___x_1396_);
v___x_1434_ = 1;
v___x_1435_ = lean_box(v___x_1434_);
v___x_1436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1435_);
return v___x_1436_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0___boxed(lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
lean_object* v_res_1439_; 
v_res_1439_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___lam__0(v___y_1437_);
lean_dec(v___y_1437_);
return v_res_1439_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(lean_object* v_ch_1441_){
_start:
{
lean_object* v___f_1443_; lean_object* v___x_1444_; 
v___f_1443_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___closed__0));
v___x_1444_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__2___redArg(v_ch_1441_, v___f_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg___boxed(lean_object* v_ch_1445_, lean_object* v_a_1446_){
_start:
{
lean_object* v_res_1447_; 
v_res_1447_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_1445_);
return v_res_1447_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close(lean_object* v_00_u03b1_1448_, lean_object* v_ch_1449_){
_start:
{
lean_object* v___x_1451_; 
v___x_1451_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_1449_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_close___boxed(lean_object* v_00_u03b1_1452_, lean_object* v_ch_1453_, lean_object* v_a_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_close(v_00_u03b1_1452_, v_ch_1453_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0(lean_object* v_00_u03b1_1456_, uint8_t v___x_1457_, lean_object* v_as_1458_, size_t v_sz_1459_, size_t v_i_1460_, lean_object* v_b_1461_, lean_object* v___y_1462_){
_start:
{
lean_object* v___x_1464_; 
v___x_1464_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___redArg(v___x_1457_, v_as_1458_, v_sz_1459_, v_i_1460_, v_b_1461_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0___boxed(lean_object* v_00_u03b1_1465_, lean_object* v___x_1466_, lean_object* v_as_1467_, lean_object* v_sz_1468_, lean_object* v_i_1469_, lean_object* v_b_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
uint8_t v___x_1884__boxed_1473_; size_t v_sz_boxed_1474_; size_t v_i_boxed_1475_; lean_object* v_res_1476_; 
v___x_1884__boxed_1473_ = lean_unbox(v___x_1466_);
v_sz_boxed_1474_ = lean_unbox_usize(v_sz_1468_);
lean_dec(v_sz_1468_);
v_i_boxed_1475_ = lean_unbox_usize(v_i_1469_);
lean_dec(v_i_1469_);
v_res_1476_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__0(v_00_u03b1_1465_, v___x_1884__boxed_1473_, v_as_1467_, v_sz_boxed_1474_, v_i_boxed_1475_, v_b_1470_, v___y_1471_);
lean_dec(v___y_1471_);
lean_dec_ref(v_as_1467_);
return v_res_1476_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1(lean_object* v_00_u03b1_1477_, uint8_t v___x_1478_, lean_object* v_as_1479_, size_t v_sz_1480_, size_t v_i_1481_, lean_object* v_b_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___redArg(v___x_1478_, v_as_1479_, v_sz_1480_, v_i_1481_, v_b_1482_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1___boxed(lean_object* v_00_u03b1_1486_, lean_object* v___x_1487_, lean_object* v_as_1488_, lean_object* v_sz_1489_, lean_object* v_i_1490_, lean_object* v_b_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_){
_start:
{
uint8_t v___x_1895__boxed_1494_; size_t v_sz_boxed_1495_; size_t v_i_boxed_1496_; lean_object* v_res_1497_; 
v___x_1895__boxed_1494_ = lean_unbox(v___x_1487_);
v_sz_boxed_1495_ = lean_unbox_usize(v_sz_1489_);
lean_dec(v_sz_1489_);
v_i_boxed_1496_ = lean_unbox_usize(v_i_1490_);
lean_dec(v_i_1490_);
v_res_1497_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_close_spec__1(v_00_u03b1_1486_, v___x_1895__boxed_1494_, v_as_1488_, v_sz_boxed_1495_, v_i_boxed_1496_, v_b_1491_, v___y_1492_);
lean_dec(v___y_1492_);
lean_dec_ref(v_as_1488_);
return v_res_1497_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___lam__0(lean_object* v___y_1498_){
_start:
{
lean_object* v___x_1500_; uint8_t v_closed_1501_; 
v___x_1500_ = lean_st_ref_get(v___y_1498_);
v_closed_1501_ = lean_ctor_get_uint8(v___x_1500_, sizeof(void*)*10);
lean_dec(v___x_1500_);
return v_closed_1501_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___lam__0___boxed(lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
uint8_t v_res_1504_; lean_object* v_r_1505_; 
v_res_1504_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___lam__0(v___y_1502_);
lean_dec(v___y_1502_);
v_r_1505_ = lean_box(v_res_1504_);
return v_r_1505_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg(lean_object* v_ch_1507_){
_start:
{
lean_object* v___f_1509_; lean_object* v___x_1510_; 
v___f_1509_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___closed__0));
v___x_1510_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_ch_1507_, v___f_1509_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg___boxed(lean_object* v_ch_1511_, lean_object* v_a_1512_){
_start:
{
lean_object* v_res_1513_; 
v_res_1513_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg(v_ch_1511_);
return v_res_1513_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed(lean_object* v_00_u03b1_1514_, lean_object* v_ch_1515_){
_start:
{
lean_object* v___x_1517_; uint8_t v___x_1518_; 
v___x_1517_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___redArg(v_ch_1515_);
v___x_1518_ = lean_unbox(v___x_1517_);
lean_dec(v___x_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed___boxed(lean_object* v_00_u03b1_1519_, lean_object* v_ch_1520_, lean_object* v_a_1521_){
_start:
{
uint8_t v_res_1522_; lean_object* v_r_1523_; 
v_res_1522_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isClosed(v_00_u03b1_1519_, v_ch_1520_);
v_r_1523_ = lean_box(v_res_1522_);
return v_r_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0(lean_object* v_next_1524_, lean_object* v_slot_1525_){
_start:
{
lean_object* v_value_1526_; lean_object* v_pos_1527_; lean_object* v_remaining_1528_; uint8_t v___x_1529_; 
v_value_1526_ = lean_ctor_get(v_slot_1525_, 0);
v_pos_1527_ = lean_ctor_get(v_slot_1525_, 1);
v_remaining_1528_ = lean_ctor_get(v_slot_1525_, 2);
v___x_1529_ = lean_nat_dec_eq(v_next_1524_, v_pos_1527_);
if (v___x_1529_ == 0)
{
lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v___x_1530_ = lean_box(0);
v___x_1531_ = lean_box(v___x_1529_);
v___x_1532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1530_);
lean_ctor_set(v___x_1532_, 1, v___x_1531_);
v___x_1533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
lean_ctor_set(v___x_1533_, 1, v_slot_1525_);
return v___x_1533_;
}
else
{
lean_object* v___x_1535_; uint8_t v_isShared_1536_; uint8_t v_isSharedCheck_1554_; 
lean_inc(v_remaining_1528_);
lean_inc(v_pos_1527_);
lean_inc(v_value_1526_);
v_isSharedCheck_1554_ = !lean_is_exclusive(v_slot_1525_);
if (v_isSharedCheck_1554_ == 0)
{
lean_object* v_unused_1555_; lean_object* v_unused_1556_; lean_object* v_unused_1557_; 
v_unused_1555_ = lean_ctor_get(v_slot_1525_, 2);
lean_dec(v_unused_1555_);
v_unused_1556_ = lean_ctor_get(v_slot_1525_, 1);
lean_dec(v_unused_1556_);
v_unused_1557_ = lean_ctor_get(v_slot_1525_, 0);
lean_dec(v_unused_1557_);
v___x_1535_ = v_slot_1525_;
v_isShared_1536_ = v_isSharedCheck_1554_;
goto v_resetjp_1534_;
}
else
{
lean_dec(v_slot_1525_);
v___x_1535_ = lean_box(0);
v_isShared_1536_ = v_isSharedCheck_1554_;
goto v_resetjp_1534_;
}
v_resetjp_1534_:
{
lean_object* v___x_1537_; uint8_t v___x_1538_; 
v___x_1537_ = lean_unsigned_to_nat(1u);
v___x_1538_ = lean_nat_dec_eq(v_remaining_1528_, v___x_1537_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1543_; 
v___x_1539_ = lean_box(v___x_1538_);
lean_inc(v_value_1526_);
v___x_1540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1540_, 0, v_value_1526_);
lean_ctor_set(v___x_1540_, 1, v___x_1539_);
v___x_1541_ = lean_nat_sub(v_remaining_1528_, v___x_1537_);
lean_dec(v_remaining_1528_);
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 2, v___x_1541_);
v___x_1543_ = v___x_1535_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_value_1526_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_pos_1527_);
lean_ctor_set(v_reuseFailAlloc_1545_, 2, v___x_1541_);
v___x_1543_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1544_, 0, v___x_1540_);
lean_ctor_set(v___x_1544_, 1, v___x_1543_);
return v___x_1544_;
}
}
else
{
lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1551_; 
lean_dec(v_remaining_1528_);
v___x_1546_ = lean_box(v___x_1529_);
v___x_1547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1547_, 0, v_value_1526_);
lean_ctor_set(v___x_1547_, 1, v___x_1546_);
v___x_1548_ = lean_box(0);
v___x_1549_ = lean_unsigned_to_nat(0u);
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 2, v___x_1549_);
lean_ctor_set(v___x_1535_, 0, v___x_1548_);
v___x_1551_ = v___x_1535_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v___x_1548_);
lean_ctor_set(v_reuseFailAlloc_1553_, 1, v_pos_1527_);
lean_ctor_set(v_reuseFailAlloc_1553_, 2, v___x_1549_);
v___x_1551_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
lean_object* v___x_1552_; 
v___x_1552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1552_, 0, v___x_1547_);
lean_ctor_set(v___x_1552_, 1, v___x_1551_);
return v___x_1552_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0___boxed(lean_object* v_next_1558_, lean_object* v_slot_1559_){
_start:
{
lean_object* v_res_1560_; 
v_res_1560_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0(v_next_1558_, v_slot_1559_);
lean_dec(v_next_1558_);
return v_res_1560_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg(lean_object* v_inst_1561_, lean_object* v_slot_1562_, lean_object* v_next_1563_){
_start:
{
lean_object* v___f_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___f_1564_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1564_, 0, v_next_1563_);
v___x_1565_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_1565_, 0, lean_box(0));
lean_closure_set(v___x_1565_, 1, lean_box(0));
lean_closure_set(v___x_1565_, 2, lean_box(0));
lean_closure_set(v___x_1565_, 3, v_slot_1562_);
lean_closure_set(v___x_1565_, 4, v___f_1564_);
v___x_1566_ = lean_apply_2(v_inst_1561_, lean_box(0), v___x_1565_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue(lean_object* v_m_1567_, lean_object* v_00_u03b1_1568_, lean_object* v_inst_1569_, lean_object* v_inst_1570_, lean_object* v_slot_1571_, lean_object* v_next_1572_, lean_object* v_a_1573_){
_start:
{
lean_object* v___x_1574_; 
v___x_1574_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg(v_inst_1570_, v_slot_1571_, v_next_1572_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___boxed(lean_object* v_m_1575_, lean_object* v_00_u03b1_1576_, lean_object* v_inst_1577_, lean_object* v_inst_1578_, lean_object* v_slot_1579_, lean_object* v_next_1580_, lean_object* v_a_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue(v_m_1575_, v_00_u03b1_1576_, v_inst_1577_, v_inst_1578_, v_slot_1579_, v_next_1580_, v_a_1581_);
lean_dec(v_a_1581_);
lean_dec_ref(v_inst_1577_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__0(lean_object* v_toApplicative_1583_, lean_object* v_fst_1584_, lean_object* v_a_1585_){
_start:
{
lean_object* v_toPure_1586_; lean_object* v___x_1587_; 
v_toPure_1586_ = lean_ctor_get(v_toApplicative_1583_, 1);
lean_inc(v_toPure_1586_);
lean_dec_ref(v_toApplicative_1583_);
v___x_1587_ = lean_apply_2(v_toPure_1586_, lean_box(0), v_fst_1584_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(lean_object* v_inst_1588_, lean_object* v_toBind_1589_, lean_object* v___f_1590_, lean_object* v_____r_1591_, lean_object* v_st_1592_, lean_object* v___y_1593_){
_start:
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; 
lean_inc(v___y_1593_);
v___x_1594_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_set___boxed), 5, 4);
lean_closure_set(v___x_1594_, 0, lean_box(0));
lean_closure_set(v___x_1594_, 1, lean_box(0));
lean_closure_set(v___x_1594_, 2, v___y_1593_);
lean_closure_set(v___x_1594_, 3, v_st_1592_);
v___x_1595_ = lean_apply_2(v_inst_1588_, lean_box(0), v___x_1594_);
v___x_1596_ = lean_apply_4(v_toBind_1589_, lean_box(0), lean_box(0), v___x_1595_, v___f_1590_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1___boxed(lean_object* v_inst_1597_, lean_object* v_toBind_1598_, lean_object* v___f_1599_, lean_object* v_____r_1600_, lean_object* v_st_1601_, lean_object* v___y_1602_){
_start:
{
lean_object* v_res_1603_; 
v_res_1603_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(v_inst_1597_, v_toBind_1598_, v___f_1599_, v_____r_1600_, v_st_1601_, v___y_1602_);
lean_dec(v___y_1602_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2(lean_object* v_snd_1604_, lean_object* v_waiters_1605_, lean_object* v_capacity_1606_, lean_object* v_size_1607_, lean_object* v_buffer_1608_, lean_object* v_write_1609_, lean_object* v_read_1610_, lean_object* v_receivers_1611_, lean_object* v_nextId_1612_, uint8_t v_closed_1613_, lean_object* v_pos_1614_, lean_object* v___f_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_){
_start:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1618_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_1618_, 0, v_snd_1604_);
lean_ctor_set(v___x_1618_, 1, v_waiters_1605_);
lean_ctor_set(v___x_1618_, 2, v_capacity_1606_);
lean_ctor_set(v___x_1618_, 3, v_size_1607_);
lean_ctor_set(v___x_1618_, 4, v_buffer_1608_);
lean_ctor_set(v___x_1618_, 5, v_write_1609_);
lean_ctor_set(v___x_1618_, 6, v_read_1610_);
lean_ctor_set(v___x_1618_, 7, v_receivers_1611_);
lean_ctor_set(v___x_1618_, 8, v_nextId_1612_);
lean_ctor_set(v___x_1618_, 9, v_pos_1614_);
lean_ctor_set_uint8(v___x_1618_, sizeof(void*)*10, v_closed_1613_);
v___x_1619_ = lean_box(0);
lean_inc(v_a_1616_);
v___x_1620_ = lean_apply_3(v___f_1615_, v___x_1619_, v___x_1618_, v_a_1616_);
return v___x_1620_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2___boxed(lean_object* v_snd_1621_, lean_object* v_waiters_1622_, lean_object* v_capacity_1623_, lean_object* v_size_1624_, lean_object* v_buffer_1625_, lean_object* v_write_1626_, lean_object* v_read_1627_, lean_object* v_receivers_1628_, lean_object* v_nextId_1629_, lean_object* v_closed_1630_, lean_object* v_pos_1631_, lean_object* v___f_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_){
_start:
{
uint8_t v_closed_boxed_1635_; lean_object* v_res_1636_; 
v_closed_boxed_1635_ = lean_unbox(v_closed_1630_);
v_res_1636_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2(v_snd_1621_, v_waiters_1622_, v_capacity_1623_, v_size_1624_, v_buffer_1625_, v_write_1626_, v_read_1627_, v_receivers_1628_, v_nextId_1629_, v_closed_boxed_1635_, v_pos_1631_, v___f_1632_, v_a_1633_, v_a_1634_);
lean_dec(v_a_1633_);
return v_res_1636_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3(lean_object* v_toApplicative_1637_, lean_object* v_inst_1638_, lean_object* v_toBind_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, uint8_t v___x_1642_, lean_object* v_inst_1643_, lean_object* v_a_1644_){
_start:
{
lean_object* v_fst_1645_; 
v_fst_1645_ = lean_ctor_get(v_a_1644_, 0);
lean_inc(v_fst_1645_);
if (lean_obj_tag(v_fst_1645_) == 1)
{
lean_object* v_snd_1646_; lean_object* v___f_1647_; lean_object* v___f_1648_; uint8_t v___x_1649_; 
v_snd_1646_ = lean_ctor_get(v_a_1644_, 1);
lean_inc(v_snd_1646_);
lean_dec_ref(v_a_1644_);
v___f_1647_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1647_, 0, v_toApplicative_1637_);
lean_closure_set(v___f_1647_, 1, v_fst_1645_);
lean_inc_ref(v___f_1647_);
lean_inc(v_toBind_1639_);
lean_inc(v_inst_1638_);
v___f_1648_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1648_, 0, v_inst_1638_);
lean_closure_set(v___f_1648_, 1, v_toBind_1639_);
lean_closure_set(v___f_1648_, 2, v___f_1647_);
v___x_1649_ = lean_unbox(v_snd_1646_);
lean_dec(v_snd_1646_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; lean_object* v___x_1651_; 
lean_dec_ref(v___f_1648_);
lean_dec(v_inst_1643_);
v___x_1650_ = lean_box(0);
v___x_1651_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(v_inst_1638_, v_toBind_1639_, v___f_1647_, v___x_1650_, v_a_1640_, v_a_1641_);
return v___x_1651_;
}
else
{
lean_object* v___x_1652_; lean_object* v_producers_1653_; lean_object* v_waiters_1654_; lean_object* v_capacity_1655_; lean_object* v_size_1656_; lean_object* v_buffer_1657_; lean_object* v_write_1658_; lean_object* v_read_1659_; lean_object* v_receivers_1660_; lean_object* v_nextId_1661_; uint8_t v_closed_1662_; lean_object* v_pos_1663_; lean_object* v___x_1664_; 
v___x_1652_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v_a_1640_);
v_producers_1653_ = lean_ctor_get(v___x_1652_, 0);
v_waiters_1654_ = lean_ctor_get(v___x_1652_, 1);
v_capacity_1655_ = lean_ctor_get(v___x_1652_, 2);
v_size_1656_ = lean_ctor_get(v___x_1652_, 3);
v_buffer_1657_ = lean_ctor_get(v___x_1652_, 4);
v_write_1658_ = lean_ctor_get(v___x_1652_, 5);
v_read_1659_ = lean_ctor_get(v___x_1652_, 6);
v_receivers_1660_ = lean_ctor_get(v___x_1652_, 7);
v_nextId_1661_ = lean_ctor_get(v___x_1652_, 8);
v_closed_1662_ = lean_ctor_get_uint8(v___x_1652_, sizeof(void*)*10);
v_pos_1663_ = lean_ctor_get(v___x_1652_, 9);
lean_inc_ref(v_producers_1653_);
v___x_1664_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1653_);
if (lean_obj_tag(v___x_1664_) == 1)
{
lean_object* v_val_1665_; lean_object* v_fst_1666_; lean_object* v_snd_1667_; lean_object* v___x_1668_; lean_object* v___f_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; 
lean_inc(v_pos_1663_);
lean_inc(v_nextId_1661_);
lean_inc(v_receivers_1660_);
lean_inc(v_read_1659_);
lean_inc(v_write_1658_);
lean_inc_ref(v_buffer_1657_);
lean_inc(v_size_1656_);
lean_inc(v_capacity_1655_);
lean_inc_ref(v_waiters_1654_);
lean_dec_ref(v___x_1652_);
lean_dec_ref(v___f_1647_);
lean_dec(v_inst_1638_);
v_val_1665_ = lean_ctor_get(v___x_1664_, 0);
lean_inc(v_val_1665_);
lean_dec_ref_known(v___x_1664_, 1);
v_fst_1666_ = lean_ctor_get(v_val_1665_, 0);
lean_inc(v_fst_1666_);
v_snd_1667_ = lean_ctor_get(v_val_1665_, 1);
lean_inc(v_snd_1667_);
lean_dec(v_val_1665_);
v___x_1668_ = lean_box(v_closed_1662_);
lean_inc(v_a_1641_);
v___f_1669_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__2___boxed), 14, 13);
lean_closure_set(v___f_1669_, 0, v_snd_1667_);
lean_closure_set(v___f_1669_, 1, v_waiters_1654_);
lean_closure_set(v___f_1669_, 2, v_capacity_1655_);
lean_closure_set(v___f_1669_, 3, v_size_1656_);
lean_closure_set(v___f_1669_, 4, v_buffer_1657_);
lean_closure_set(v___f_1669_, 5, v_write_1658_);
lean_closure_set(v___f_1669_, 6, v_read_1659_);
lean_closure_set(v___f_1669_, 7, v_receivers_1660_);
lean_closure_set(v___f_1669_, 8, v_nextId_1661_);
lean_closure_set(v___f_1669_, 9, v___x_1668_);
lean_closure_set(v___f_1669_, 10, v_pos_1663_);
lean_closure_set(v___f_1669_, 11, v___f_1648_);
lean_closure_set(v___f_1669_, 12, v_a_1641_);
v___x_1670_ = lean_box(v___x_1642_);
v___x_1671_ = lean_alloc_closure((void*)(l_IO_Promise_resolve___boxed), 4, 3);
lean_closure_set(v___x_1671_, 0, lean_box(0));
lean_closure_set(v___x_1671_, 1, v___x_1670_);
lean_closure_set(v___x_1671_, 2, v_fst_1666_);
v___x_1672_ = lean_apply_2(v_inst_1643_, lean_box(0), v___x_1671_);
v___x_1673_ = lean_apply_4(v_toBind_1639_, lean_box(0), lean_box(0), v___x_1672_, v___f_1669_);
return v___x_1673_;
}
else
{
lean_object* v___x_1674_; lean_object* v___x_1675_; 
lean_dec(v___x_1664_);
lean_dec_ref(v___f_1648_);
lean_dec(v_inst_1643_);
v___x_1674_ = lean_box(0);
v___x_1675_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__1(v_inst_1638_, v_toBind_1639_, v___f_1647_, v___x_1674_, v___x_1652_, v_a_1641_);
return v___x_1675_;
}
}
}
else
{
lean_object* v_toPure_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
lean_dec(v_fst_1645_);
lean_dec_ref(v_a_1644_);
lean_dec(v_inst_1643_);
lean_dec_ref(v_a_1640_);
lean_dec(v_toBind_1639_);
lean_dec(v_inst_1638_);
v_toPure_1676_ = lean_ctor_get(v_toApplicative_1637_, 1);
lean_inc(v_toPure_1676_);
lean_dec_ref(v_toApplicative_1637_);
v___x_1677_ = lean_box(0);
v___x_1678_ = lean_apply_2(v_toPure_1676_, lean_box(0), v___x_1677_);
return v___x_1678_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3___boxed(lean_object* v_toApplicative_1679_, lean_object* v_inst_1680_, lean_object* v_toBind_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v___x_1684_, lean_object* v_inst_1685_, lean_object* v_a_1686_){
_start:
{
uint8_t v___x_723__boxed_1687_; lean_object* v_res_1688_; 
v___x_723__boxed_1687_ = lean_unbox(v___x_1684_);
v_res_1688_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3(v_toApplicative_1679_, v_inst_1680_, v_toBind_1681_, v_a_1682_, v_a_1683_, v___x_723__boxed_1687_, v_inst_1685_, v_a_1686_);
lean_dec(v_a_1683_);
return v_res_1688_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__4(lean_object* v_inst_1689_, lean_object* v_next_1690_, lean_object* v_toBind_1691_, lean_object* v___f_1692_, lean_object* v_a_1693_){
_start:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1694_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___redArg(v_inst_1689_, v_a_1693_, v_next_1690_);
v___x_1695_ = lean_apply_4(v_toBind_1691_, lean_box(0), lean_box(0), v___x_1694_, v___f_1692_);
return v___x_1695_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5(lean_object* v_a_1696_, lean_object* v_toApplicative_1697_, lean_object* v_inst_1698_, lean_object* v_toBind_1699_, lean_object* v_a_1700_, lean_object* v_inst_1701_, lean_object* v_next_1702_, lean_object* v_inst_1703_, uint8_t v_a_1704_){
_start:
{
if (v_a_1704_ == 0)
{
lean_object* v_capacity_1705_; uint8_t v___x_1706_; lean_object* v___x_1707_; lean_object* v___f_1708_; lean_object* v___f_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v_capacity_1705_ = lean_ctor_get(v_a_1696_, 2);
lean_inc(v_capacity_1705_);
v___x_1706_ = 1;
v___x_1707_ = lean_box(v___x_1706_);
lean_inc(v_a_1700_);
lean_inc_n(v_toBind_1699_, 2);
lean_inc_n(v_inst_1698_, 2);
v___f_1708_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_1708_, 0, v_toApplicative_1697_);
lean_closure_set(v___f_1708_, 1, v_inst_1698_);
lean_closure_set(v___f_1708_, 2, v_toBind_1699_);
lean_closure_set(v___f_1708_, 3, v_a_1696_);
lean_closure_set(v___f_1708_, 4, v_a_1700_);
lean_closure_set(v___f_1708_, 5, v___x_1707_);
lean_closure_set(v___f_1708_, 6, v_inst_1701_);
lean_inc(v_next_1702_);
v___f_1709_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__4), 5, 4);
lean_closure_set(v___f_1709_, 0, v_inst_1698_);
lean_closure_set(v___f_1709_, 1, v_next_1702_);
lean_closure_set(v___f_1709_, 2, v_toBind_1699_);
lean_closure_set(v___f_1709_, 3, v___f_1708_);
v___x_1710_ = lean_nat_mod(v_next_1702_, v_capacity_1705_);
lean_dec(v_capacity_1705_);
lean_dec(v_next_1702_);
v___x_1711_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_1703_, v_inst_1698_, v___x_1710_, v_a_1700_);
v___x_1712_ = lean_apply_4(v_toBind_1699_, lean_box(0), lean_box(0), v___x_1711_, v___f_1709_);
return v___x_1712_;
}
else
{
lean_object* v_toPure_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
lean_dec_ref(v_inst_1703_);
lean_dec(v_next_1702_);
lean_dec(v_inst_1701_);
lean_dec(v_toBind_1699_);
lean_dec(v_inst_1698_);
lean_dec_ref(v_a_1696_);
v_toPure_1713_ = lean_ctor_get(v_toApplicative_1697_, 1);
lean_inc(v_toPure_1713_);
lean_dec_ref(v_toApplicative_1697_);
v___x_1714_ = lean_box(0);
v___x_1715_ = lean_apply_2(v_toPure_1713_, lean_box(0), v___x_1714_);
return v___x_1715_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5___boxed(lean_object* v_a_1716_, lean_object* v_toApplicative_1717_, lean_object* v_inst_1718_, lean_object* v_toBind_1719_, lean_object* v_a_1720_, lean_object* v_inst_1721_, lean_object* v_next_1722_, lean_object* v_inst_1723_, lean_object* v_a_1724_){
_start:
{
uint8_t v_a_boxed_1725_; lean_object* v_res_1726_; 
v_a_boxed_1725_ = lean_unbox(v_a_1724_);
v_res_1726_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5(v_a_1716_, v_toApplicative_1717_, v_inst_1718_, v_toBind_1719_, v_a_1720_, v_inst_1721_, v_next_1722_, v_inst_1723_, v_a_boxed_1725_);
lean_dec(v_a_1720_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6(lean_object* v_toApplicative_1727_, lean_object* v_inst_1728_, lean_object* v_toBind_1729_, lean_object* v_a_1730_, lean_object* v_inst_1731_, lean_object* v_next_1732_, lean_object* v_inst_1733_, lean_object* v_a_1734_){
_start:
{
lean_object* v___f_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
lean_inc_ref(v_inst_1733_);
lean_inc(v_a_1730_);
lean_inc(v_toBind_1729_);
lean_inc(v_inst_1728_);
v___f_1735_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__5___boxed), 9, 8);
lean_closure_set(v___f_1735_, 0, v_a_1734_);
lean_closure_set(v___f_1735_, 1, v_toApplicative_1727_);
lean_closure_set(v___f_1735_, 2, v_inst_1728_);
lean_closure_set(v___f_1735_, 3, v_toBind_1729_);
lean_closure_set(v___f_1735_, 4, v_a_1730_);
lean_closure_set(v___f_1735_, 5, v_inst_1731_);
lean_closure_set(v___f_1735_, 6, v_next_1732_);
lean_closure_set(v___f_1735_, 7, v_inst_1733_);
v___x_1736_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___redArg(v_inst_1733_, v_inst_1728_, v_a_1730_);
v___x_1737_ = lean_apply_4(v_toBind_1729_, lean_box(0), lean_box(0), v___x_1736_, v___f_1735_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6___boxed(lean_object* v_toApplicative_1738_, lean_object* v_inst_1739_, lean_object* v_toBind_1740_, lean_object* v_a_1741_, lean_object* v_inst_1742_, lean_object* v_next_1743_, lean_object* v_inst_1744_, lean_object* v_a_1745_){
_start:
{
lean_object* v_res_1746_; 
v_res_1746_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6(v_toApplicative_1738_, v_inst_1739_, v_toBind_1740_, v_a_1741_, v_inst_1742_, v_next_1743_, v_inst_1744_, v_a_1745_);
lean_dec(v_a_1741_);
return v_res_1746_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(lean_object* v_inst_1747_, lean_object* v_inst_1748_, lean_object* v_inst_1749_, lean_object* v_next_1750_, lean_object* v_a_1751_){
_start:
{
lean_object* v_toApplicative_1752_; lean_object* v_toBind_1753_; lean_object* v___f_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v_toApplicative_1752_ = lean_ctor_get(v_inst_1747_, 0);
lean_inc_ref(v_toApplicative_1752_);
v_toBind_1753_ = lean_ctor_get(v_inst_1747_, 1);
lean_inc_n(v_toBind_1753_, 2);
lean_inc_n(v_a_1751_, 2);
lean_inc(v_inst_1748_);
v___f_1754_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___lam__6___boxed), 8, 7);
lean_closure_set(v___f_1754_, 0, v_toApplicative_1752_);
lean_closure_set(v___f_1754_, 1, v_inst_1748_);
lean_closure_set(v___f_1754_, 2, v_toBind_1753_);
lean_closure_set(v___f_1754_, 3, v_a_1751_);
lean_closure_set(v___f_1754_, 4, v_inst_1749_);
lean_closure_set(v___f_1754_, 5, v_next_1750_);
lean_closure_set(v___f_1754_, 6, v_inst_1747_);
v___x_1755_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1755_, 0, lean_box(0));
lean_closure_set(v___x_1755_, 1, lean_box(0));
lean_closure_set(v___x_1755_, 2, v_a_1751_);
v___x_1756_ = lean_apply_2(v_inst_1748_, lean_box(0), v___x_1755_);
v___x_1757_ = lean_apply_4(v_toBind_1753_, lean_box(0), lean_box(0), v___x_1756_, v___f_1754_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg___boxed(lean_object* v_inst_1758_, lean_object* v_inst_1759_, lean_object* v_inst_1760_, lean_object* v_next_1761_, lean_object* v_a_1762_){
_start:
{
lean_object* v_res_1763_; 
v_res_1763_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(v_inst_1758_, v_inst_1759_, v_inst_1760_, v_next_1761_, v_a_1762_);
lean_dec(v_a_1762_);
return v_res_1763_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition(lean_object* v_m_1764_, lean_object* v_00_u03b1_1765_, lean_object* v_inst_1766_, lean_object* v_inst_1767_, lean_object* v_inst_1768_, lean_object* v_next_1769_, lean_object* v_a_1770_){
_start:
{
lean_object* v___x_1771_; 
v___x_1771_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(v_inst_1766_, v_inst_1767_, v_inst_1768_, v_next_1769_, v_a_1770_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___boxed(lean_object* v_m_1772_, lean_object* v_00_u03b1_1773_, lean_object* v_inst_1774_, lean_object* v_inst_1775_, lean_object* v_inst_1776_, lean_object* v_next_1777_, lean_object* v_a_1778_){
_start:
{
lean_object* v_res_1779_; 
v_res_1779_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition(v_m_1772_, v_00_u03b1_1773_, v_inst_1774_, v_inst_1775_, v_inst_1776_, v_next_1777_, v_a_1778_);
lean_dec(v_a_1778_);
return v_res_1779_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(lean_object* v___x_1780_, lean_object* v_x_1781_, lean_object* v_x_1782_){
_start:
{
if (!lean_is_scalar(v_x_1781_))
{
lean_object* v_head_1785_; lean_object* v_tail_1786_; lean_object* v___x_1788_; uint8_t v_isShared_1789_; uint8_t v_isSharedCheck_1799_; 
v_head_1785_ = lean_ctor_get(v_x_1781_, 0);
v_tail_1786_ = lean_ctor_get(v_x_1781_, 1);
v_isSharedCheck_1799_ = !lean_is_exclusive(v_x_1781_);
if (v_isSharedCheck_1799_ == 0)
{
v___x_1788_ = v_x_1781_;
v_isShared_1789_ = v_isSharedCheck_1799_;
goto v_resetjp_1787_;
}
else
{
lean_inc(v_tail_1786_);
lean_inc(v_head_1785_);
lean_dec(v_x_1781_);
v___x_1788_ = lean_box(0);
v_isShared_1789_ = v_isSharedCheck_1799_;
goto v_resetjp_1787_;
}
v_resetjp_1787_:
{
lean_object* v_receiverId_1790_; uint8_t v___x_1791_; 
v_receiverId_1790_ = lean_ctor_get(v_head_1785_, 2);
v___x_1791_ = lean_nat_dec_eq(v_receiverId_1790_, v___x_1780_);
if (v___x_1791_ == 0)
{
lean_object* v___x_1793_; 
if (v_isShared_1789_ == 0)
{
lean_ctor_set(v___x_1788_, 1, v_x_1782_);
v___x_1793_ = v___x_1788_;
goto v_reusejp_1792_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v_head_1785_);
lean_ctor_set(v_reuseFailAlloc_1795_, 1, v_x_1782_);
v___x_1793_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1792_;
}
v_reusejp_1792_:
{
v_x_1781_ = v_tail_1786_;
v_x_1782_ = v___x_1793_;
goto _start;
}
}
else
{
uint8_t v___x_1796_; lean_object* v___x_1797_; 
lean_del_object(v___x_1788_);
v___x_1796_ = 0;
v___x_1797_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_head_1785_, v___x_1796_);
lean_dec(v_head_1785_);
v_x_1781_ = v_tail_1786_;
goto _start;
}
}
}
else
{
lean_object* v___x_1784_; 
v___x_1784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1784_, 0, v_x_1782_);
return v___x_1784_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg___boxed(lean_object* v___x_1800_, lean_object* v_x_1801_, lean_object* v_x_1802_, lean_object* v___y_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(v___x_1800_, v_x_1801_, v_x_1802_);
lean_dec(v___x_1800_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(lean_object* v___x_1805_, lean_object* v_q_1806_, lean_object* v___y_1807_){
_start:
{
lean_object* v_eList_1809_; lean_object* v_dList_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1839_; 
v_eList_1809_ = lean_ctor_get(v_q_1806_, 0);
v_dList_1810_ = lean_ctor_get(v_q_1806_, 1);
v_isSharedCheck_1839_ = !lean_is_exclusive(v_q_1806_);
if (v_isSharedCheck_1839_ == 0)
{
v___x_1812_ = v_q_1806_;
v_isShared_1813_ = v_isSharedCheck_1839_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_dList_1810_);
lean_inc(v_eList_1809_);
lean_dec(v_q_1806_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1839_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v_a_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v_a_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1838_; 
v___x_1814_ = lean_box(0);
v___x_1815_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(v___x_1805_, v_dList_1810_, v___x_1814_);
v_a_1816_ = lean_ctor_get(v___x_1815_, 0);
lean_inc(v_a_1816_);
lean_dec_ref(v___x_1815_);
v___x_1817_ = l_List_reverse___redArg(v_a_1816_);
v___x_1818_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(v___x_1805_, v_eList_1809_, v___x_1814_);
v_a_1819_ = lean_ctor_get(v___x_1818_, 0);
v_isSharedCheck_1838_ = !lean_is_exclusive(v___x_1818_);
if (v_isSharedCheck_1838_ == 0)
{
v___x_1821_ = v___x_1818_;
v_isShared_1822_ = v_isSharedCheck_1838_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_a_1819_);
lean_dec(v___x_1818_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1838_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
lean_object* v___x_1823_; uint8_t v___x_1824_; 
v___x_1823_ = l_List_reverse___redArg(v_a_1819_);
v___x_1824_ = l_List_isEmpty___redArg(v___x_1817_);
if (v___x_1824_ == 0)
{
lean_object* v___x_1826_; 
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 1, v___x_1817_);
lean_ctor_set(v___x_1812_, 0, v___x_1823_);
v___x_1826_ = v___x_1812_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v___x_1823_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v___x_1817_);
v___x_1826_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
lean_object* v___x_1828_; 
if (v_isShared_1822_ == 0)
{
lean_ctor_set(v___x_1821_, 0, v___x_1826_);
v___x_1828_ = v___x_1821_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v___x_1826_);
v___x_1828_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
return v___x_1828_;
}
}
}
else
{
lean_object* v___x_1831_; lean_object* v___x_1833_; 
lean_dec(v___x_1817_);
v___x_1831_ = l_List_reverse___redArg(v___x_1823_);
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 1, v___x_1831_);
lean_ctor_set(v___x_1812_, 0, v___x_1814_);
v___x_1833_ = v___x_1812_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v___x_1814_);
lean_ctor_set(v_reuseFailAlloc_1837_, 1, v___x_1831_);
v___x_1833_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
lean_object* v___x_1835_; 
if (v_isShared_1822_ == 0)
{
lean_ctor_set(v___x_1821_, 0, v___x_1833_);
v___x_1835_ = v___x_1821_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v___x_1833_);
v___x_1835_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
return v___x_1835_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg___boxed(lean_object* v___x_1840_, lean_object* v_q_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_){
_start:
{
lean_object* v_res_1844_; 
v_res_1844_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(v___x_1840_, v_q_1841_, v___y_1842_);
lean_dec(v___y_1842_);
lean_dec(v___x_1840_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(lean_object* v_as_1845_, size_t v_sz_1846_, size_t v_i_1847_, lean_object* v_b_1848_){
_start:
{
uint8_t v___x_1850_; 
v___x_1850_ = lean_usize_dec_lt(v_i_1847_, v_sz_1846_);
if (v___x_1850_ == 0)
{
lean_object* v___x_1851_; 
v___x_1851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1851_, 0, v_b_1848_);
return v___x_1851_;
}
else
{
lean_object* v___x_1852_; lean_object* v_a_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; size_t v___x_1856_; size_t v___x_1857_; 
v___x_1852_ = lean_box(0);
v_a_1853_ = lean_array_uget_borrowed(v_as_1845_, v_i_1847_);
v___x_1854_ = lean_box(v___x_1850_);
v___x_1855_ = lean_io_promise_resolve(v___x_1854_, v_a_1853_);
v___x_1856_ = ((size_t)1ULL);
v___x_1857_ = lean_usize_add(v_i_1847_, v___x_1856_);
v_i_1847_ = v___x_1857_;
v_b_1848_ = v___x_1852_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg___boxed(lean_object* v_as_1859_, lean_object* v_sz_1860_, lean_object* v_i_1861_, lean_object* v_b_1862_, lean_object* v___y_1863_){
_start:
{
size_t v_sz_boxed_1864_; size_t v_i_boxed_1865_; lean_object* v_res_1866_; 
v_sz_boxed_1864_ = lean_unbox_usize(v_sz_1860_);
lean_dec(v_sz_1860_);
v_i_boxed_1865_ = lean_unbox_usize(v_i_1861_);
lean_dec(v_i_1861_);
v_res_1866_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(v_as_1859_, v_sz_boxed_1864_, v_i_boxed_1865_, v_b_1862_);
lean_dec_ref(v_as_1859_);
return v_res_1866_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(lean_object* v_place_1867_, lean_object* v_a_1868_){
_start:
{
lean_object* v___x_1870_; lean_object* v_capacity_1871_; lean_object* v_buffer_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; 
v___x_1870_ = lean_st_ref_get(v_a_1868_);
v_capacity_1871_ = lean_ctor_get(v___x_1870_, 2);
lean_inc(v_capacity_1871_);
v_buffer_1872_ = lean_ctor_get(v___x_1870_, 4);
lean_inc_ref(v_buffer_1872_);
lean_dec(v___x_1870_);
v___x_1873_ = lean_nat_mod(v_place_1867_, v_capacity_1871_);
lean_dec(v_capacity_1871_);
v___x_1874_ = lean_array_fget(v_buffer_1872_, v___x_1873_);
lean_dec(v___x_1873_);
lean_dec_ref(v_buffer_1872_);
v___x_1875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1874_);
return v___x_1875_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg___boxed(lean_object* v_place_1876_, lean_object* v_a_1877_, lean_object* v___y_1878_){
_start:
{
lean_object* v_res_1879_; 
v_res_1879_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v_place_1876_, v_a_1877_);
lean_dec(v_a_1877_);
lean_dec(v_place_1876_);
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(lean_object* v_a_1880_){
_start:
{
lean_object* v___x_1882_; lean_object* v_size_1883_; lean_object* v___x_1884_; uint8_t v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; 
v___x_1882_ = lean_st_ref_get(v_a_1880_);
v_size_1883_ = lean_ctor_get(v___x_1882_, 3);
lean_inc(v_size_1883_);
lean_dec(v___x_1882_);
v___x_1884_ = lean_unsigned_to_nat(0u);
v___x_1885_ = lean_nat_dec_eq(v_size_1883_, v___x_1884_);
lean_dec(v_size_1883_);
v___x_1886_ = lean_box(v___x_1885_);
v___x_1887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1886_);
return v___x_1887_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg___boxed(lean_object* v_a_1888_, lean_object* v___y_1889_){
_start:
{
lean_object* v_res_1890_; 
v_res_1890_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(v_a_1888_);
lean_dec(v_a_1888_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(lean_object* v_slot_1891_, lean_object* v_next_1892_){
_start:
{
lean_object* v___x_1894_; lean_object* v_fst_1896_; lean_object* v_snd_1897_; lean_object* v_value_1900_; lean_object* v_pos_1901_; lean_object* v_remaining_1902_; uint8_t v___x_1903_; 
v___x_1894_ = lean_st_ref_take(v_slot_1891_);
v_value_1900_ = lean_ctor_get(v___x_1894_, 0);
v_pos_1901_ = lean_ctor_get(v___x_1894_, 1);
v_remaining_1902_ = lean_ctor_get(v___x_1894_, 2);
v___x_1903_ = lean_nat_dec_eq(v_next_1892_, v_pos_1901_);
if (v___x_1903_ == 0)
{
lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; 
v___x_1904_ = lean_box(0);
v___x_1905_ = lean_box(v___x_1903_);
v___x_1906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1904_);
lean_ctor_set(v___x_1906_, 1, v___x_1905_);
v_fst_1896_ = v___x_1906_;
v_snd_1897_ = v___x_1894_;
goto v___jp_1895_;
}
else
{
lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1925_; 
lean_inc(v_remaining_1902_);
lean_inc(v_pos_1901_);
lean_inc(v_value_1900_);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1894_);
if (v_isSharedCheck_1925_ == 0)
{
lean_object* v_unused_1926_; lean_object* v_unused_1927_; lean_object* v_unused_1928_; 
v_unused_1926_ = lean_ctor_get(v___x_1894_, 2);
lean_dec(v_unused_1926_);
v_unused_1927_ = lean_ctor_get(v___x_1894_, 1);
lean_dec(v_unused_1927_);
v_unused_1928_ = lean_ctor_get(v___x_1894_, 0);
lean_dec(v_unused_1928_);
v___x_1908_ = v___x_1894_;
v_isShared_1909_ = v_isSharedCheck_1925_;
goto v_resetjp_1907_;
}
else
{
lean_dec(v___x_1894_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1925_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___x_1910_; uint8_t v___x_1911_; 
v___x_1910_ = lean_unsigned_to_nat(1u);
v___x_1911_ = lean_nat_dec_eq(v_remaining_1902_, v___x_1910_);
if (v___x_1911_ == 0)
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1916_; 
v___x_1912_ = lean_box(v___x_1911_);
lean_inc(v_value_1900_);
v___x_1913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1913_, 0, v_value_1900_);
lean_ctor_set(v___x_1913_, 1, v___x_1912_);
v___x_1914_ = lean_nat_sub(v_remaining_1902_, v___x_1910_);
lean_dec(v_remaining_1902_);
if (v_isShared_1909_ == 0)
{
lean_ctor_set(v___x_1908_, 2, v___x_1914_);
v___x_1916_ = v___x_1908_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v_value_1900_);
lean_ctor_set(v_reuseFailAlloc_1917_, 1, v_pos_1901_);
lean_ctor_set(v_reuseFailAlloc_1917_, 2, v___x_1914_);
v___x_1916_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
v_fst_1896_ = v___x_1913_;
v_snd_1897_ = v___x_1916_;
goto v___jp_1895_;
}
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1923_; 
lean_dec(v_remaining_1902_);
v___x_1918_ = lean_box(v___x_1903_);
v___x_1919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1919_, 0, v_value_1900_);
lean_ctor_set(v___x_1919_, 1, v___x_1918_);
v___x_1920_ = lean_box(0);
v___x_1921_ = lean_unsigned_to_nat(0u);
if (v_isShared_1909_ == 0)
{
lean_ctor_set(v___x_1908_, 2, v___x_1921_);
lean_ctor_set(v___x_1908_, 0, v___x_1920_);
v___x_1923_ = v___x_1908_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1920_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v_pos_1901_);
lean_ctor_set(v_reuseFailAlloc_1924_, 2, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
v_fst_1896_ = v___x_1919_;
v_snd_1897_ = v___x_1923_;
goto v___jp_1895_;
}
}
}
}
v___jp_1895_:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; 
v___x_1898_ = lean_st_ref_put(v_slot_1891_, v_snd_1897_);
v___x_1899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1899_, 0, v_fst_1896_);
return v___x_1899_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg___boxed(lean_object* v_slot_1929_, lean_object* v_next_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v_res_1932_; 
v_res_1932_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(v_slot_1929_, v_next_1930_);
lean_dec(v_next_1930_);
lean_dec(v_slot_1929_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(lean_object* v_next_1933_, lean_object* v_a_1934_){
_start:
{
lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v_a_1938_; lean_object* v___x_1940_; uint8_t v_isShared_1941_; uint8_t v_isSharedCheck_2011_; 
v___x_1936_ = lean_st_ref_get(v_a_1934_);
v___x_1937_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(v_a_1934_);
v_a_1938_ = lean_ctor_get(v___x_1937_, 0);
v_isSharedCheck_2011_ = !lean_is_exclusive(v___x_1937_);
if (v_isSharedCheck_2011_ == 0)
{
v___x_1940_ = v___x_1937_;
v_isShared_1941_ = v_isSharedCheck_2011_;
goto v_resetjp_1939_;
}
else
{
lean_inc(v_a_1938_);
lean_dec(v___x_1937_);
v___x_1940_ = lean_box(0);
v_isShared_1941_ = v_isSharedCheck_2011_;
goto v_resetjp_1939_;
}
v_resetjp_1939_:
{
uint8_t v___x_1942_; 
v___x_1942_ = lean_unbox(v_a_1938_);
lean_dec(v_a_1938_);
if (v___x_1942_ == 0)
{
lean_object* v_capacity_1943_; uint8_t v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v_a_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_2006_; 
lean_del_object(v___x_1940_);
v_capacity_1943_ = lean_ctor_get(v___x_1936_, 2);
v___x_1944_ = 1;
v___x_1945_ = lean_nat_mod(v_next_1933_, v_capacity_1943_);
v___x_1946_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v___x_1945_, v_a_1934_);
lean_dec(v___x_1945_);
v_a_1947_ = lean_ctor_get(v___x_1946_, 0);
v_isSharedCheck_2006_ = !lean_is_exclusive(v___x_1946_);
if (v_isSharedCheck_2006_ == 0)
{
v___x_1949_ = v___x_1946_;
v_isShared_1950_ = v_isSharedCheck_2006_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_a_1947_);
lean_dec(v___x_1946_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_2006_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1951_; lean_object* v_a_1952_; lean_object* v___x_1954_; uint8_t v_isShared_1955_; uint8_t v_isSharedCheck_2005_; 
v___x_1951_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(v_a_1947_, v_next_1933_);
lean_dec(v_a_1947_);
v_a_1952_ = lean_ctor_get(v___x_1951_, 0);
v_isSharedCheck_2005_ = !lean_is_exclusive(v___x_1951_);
if (v_isSharedCheck_2005_ == 0)
{
v___x_1954_ = v___x_1951_;
v_isShared_1955_ = v_isSharedCheck_2005_;
goto v_resetjp_1953_;
}
else
{
lean_inc(v_a_1952_);
lean_dec(v___x_1951_);
v___x_1954_ = lean_box(0);
v_isShared_1955_ = v_isSharedCheck_2005_;
goto v_resetjp_1953_;
}
v_resetjp_1953_:
{
lean_object* v_fst_1956_; lean_object* v_snd_1957_; lean_object* v_st_1959_; lean_object* v___y_1960_; 
v_fst_1956_ = lean_ctor_get(v_a_1952_, 0);
lean_inc(v_fst_1956_);
v_snd_1957_ = lean_ctor_get(v_a_1952_, 1);
lean_inc(v_snd_1957_);
lean_dec(v_a_1952_);
if (lean_obj_tag(v_fst_1956_) == 1)
{
uint8_t v___x_1965_; 
lean_del_object(v___x_1949_);
v___x_1965_ = lean_unbox(v_snd_1957_);
lean_dec(v_snd_1957_);
if (v___x_1965_ == 0)
{
v_st_1959_ = v___x_1936_;
v___y_1960_ = v_a_1934_;
goto v___jp_1958_;
}
else
{
lean_object* v___x_1966_; lean_object* v_producers_1967_; lean_object* v_waiters_1968_; lean_object* v_capacity_1969_; lean_object* v_size_1970_; lean_object* v_buffer_1971_; lean_object* v_write_1972_; lean_object* v_read_1973_; lean_object* v_receivers_1974_; lean_object* v_nextId_1975_; uint8_t v_closed_1976_; lean_object* v_pos_1977_; lean_object* v___x_1978_; 
v___x_1966_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v___x_1936_);
v_producers_1967_ = lean_ctor_get(v___x_1966_, 0);
v_waiters_1968_ = lean_ctor_get(v___x_1966_, 1);
v_capacity_1969_ = lean_ctor_get(v___x_1966_, 2);
v_size_1970_ = lean_ctor_get(v___x_1966_, 3);
v_buffer_1971_ = lean_ctor_get(v___x_1966_, 4);
v_write_1972_ = lean_ctor_get(v___x_1966_, 5);
v_read_1973_ = lean_ctor_get(v___x_1966_, 6);
v_receivers_1974_ = lean_ctor_get(v___x_1966_, 7);
v_nextId_1975_ = lean_ctor_get(v___x_1966_, 8);
v_closed_1976_ = lean_ctor_get_uint8(v___x_1966_, sizeof(void*)*10);
v_pos_1977_ = lean_ctor_get(v___x_1966_, 9);
lean_inc_ref(v_producers_1967_);
v___x_1978_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_1967_);
if (lean_obj_tag(v___x_1978_) == 1)
{
lean_object* v___x_1980_; uint8_t v_isShared_1981_; uint8_t v_isSharedCheck_1990_; 
lean_inc(v_pos_1977_);
lean_inc(v_nextId_1975_);
lean_inc(v_receivers_1974_);
lean_inc(v_read_1973_);
lean_inc(v_write_1972_);
lean_inc_ref(v_buffer_1971_);
lean_inc(v_size_1970_);
lean_inc(v_capacity_1969_);
lean_inc_ref(v_waiters_1968_);
v_isSharedCheck_1990_ = !lean_is_exclusive(v___x_1966_);
if (v_isSharedCheck_1990_ == 0)
{
lean_object* v_unused_1991_; lean_object* v_unused_1992_; lean_object* v_unused_1993_; lean_object* v_unused_1994_; lean_object* v_unused_1995_; lean_object* v_unused_1996_; lean_object* v_unused_1997_; lean_object* v_unused_1998_; lean_object* v_unused_1999_; lean_object* v_unused_2000_; 
v_unused_1991_ = lean_ctor_get(v___x_1966_, 9);
lean_dec(v_unused_1991_);
v_unused_1992_ = lean_ctor_get(v___x_1966_, 8);
lean_dec(v_unused_1992_);
v_unused_1993_ = lean_ctor_get(v___x_1966_, 7);
lean_dec(v_unused_1993_);
v_unused_1994_ = lean_ctor_get(v___x_1966_, 6);
lean_dec(v_unused_1994_);
v_unused_1995_ = lean_ctor_get(v___x_1966_, 5);
lean_dec(v_unused_1995_);
v_unused_1996_ = lean_ctor_get(v___x_1966_, 4);
lean_dec(v_unused_1996_);
v_unused_1997_ = lean_ctor_get(v___x_1966_, 3);
lean_dec(v_unused_1997_);
v_unused_1998_ = lean_ctor_get(v___x_1966_, 2);
lean_dec(v_unused_1998_);
v_unused_1999_ = lean_ctor_get(v___x_1966_, 1);
lean_dec(v_unused_1999_);
v_unused_2000_ = lean_ctor_get(v___x_1966_, 0);
lean_dec(v_unused_2000_);
v___x_1980_ = v___x_1966_;
v_isShared_1981_ = v_isSharedCheck_1990_;
goto v_resetjp_1979_;
}
else
{
lean_dec(v___x_1966_);
v___x_1980_ = lean_box(0);
v_isShared_1981_ = v_isSharedCheck_1990_;
goto v_resetjp_1979_;
}
v_resetjp_1979_:
{
lean_object* v_val_1982_; lean_object* v_fst_1983_; lean_object* v_snd_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1988_; 
v_val_1982_ = lean_ctor_get(v___x_1978_, 0);
lean_inc(v_val_1982_);
lean_dec_ref_known(v___x_1978_, 1);
v_fst_1983_ = lean_ctor_get(v_val_1982_, 0);
lean_inc(v_fst_1983_);
v_snd_1984_ = lean_ctor_get(v_val_1982_, 1);
lean_inc(v_snd_1984_);
lean_dec(v_val_1982_);
v___x_1985_ = lean_box(v___x_1944_);
v___x_1986_ = lean_io_promise_resolve(v___x_1985_, v_fst_1983_);
lean_dec(v_fst_1983_);
if (v_isShared_1981_ == 0)
{
lean_ctor_set(v___x_1980_, 0, v_snd_1984_);
v___x_1988_ = v___x_1980_;
goto v_reusejp_1987_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v_snd_1984_);
lean_ctor_set(v_reuseFailAlloc_1989_, 1, v_waiters_1968_);
lean_ctor_set(v_reuseFailAlloc_1989_, 2, v_capacity_1969_);
lean_ctor_set(v_reuseFailAlloc_1989_, 3, v_size_1970_);
lean_ctor_set(v_reuseFailAlloc_1989_, 4, v_buffer_1971_);
lean_ctor_set(v_reuseFailAlloc_1989_, 5, v_write_1972_);
lean_ctor_set(v_reuseFailAlloc_1989_, 6, v_read_1973_);
lean_ctor_set(v_reuseFailAlloc_1989_, 7, v_receivers_1974_);
lean_ctor_set(v_reuseFailAlloc_1989_, 8, v_nextId_1975_);
lean_ctor_set(v_reuseFailAlloc_1989_, 9, v_pos_1977_);
lean_ctor_set_uint8(v_reuseFailAlloc_1989_, sizeof(void*)*10, v_closed_1976_);
v___x_1988_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1987_;
}
v_reusejp_1987_:
{
v_st_1959_ = v___x_1988_;
v___y_1960_ = v_a_1934_;
goto v___jp_1958_;
}
}
}
else
{
lean_dec(v___x_1978_);
v_st_1959_ = v___x_1966_;
v___y_1960_ = v_a_1934_;
goto v___jp_1958_;
}
}
}
else
{
lean_object* v___x_2001_; lean_object* v___x_2003_; 
lean_dec(v_snd_1957_);
lean_dec(v_fst_1956_);
lean_del_object(v___x_1954_);
lean_dec(v___x_1936_);
v___x_2001_ = lean_box(0);
if (v_isShared_1950_ == 0)
{
lean_ctor_set(v___x_1949_, 0, v___x_2001_);
v___x_2003_ = v___x_1949_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v___x_2001_);
v___x_2003_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
return v___x_2003_;
}
}
v___jp_1958_:
{
lean_object* v___x_1961_; lean_object* v___x_1963_; 
v___x_1961_ = lean_st_ref_swap(v___y_1960_, v_st_1959_);
lean_dec(v___x_1961_);
if (v_isShared_1955_ == 0)
{
lean_ctor_set(v___x_1954_, 0, v_fst_1956_);
v___x_1963_ = v___x_1954_;
goto v_reusejp_1962_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v_fst_1956_);
v___x_1963_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1962_;
}
v_reusejp_1962_:
{
return v___x_1963_;
}
}
}
}
}
else
{
lean_object* v___x_2007_; lean_object* v___x_2009_; 
lean_dec(v___x_1936_);
v___x_2007_ = lean_box(0);
if (v_isShared_1941_ == 0)
{
lean_ctor_set(v___x_1940_, 0, v___x_2007_);
v___x_2009_ = v___x_1940_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2010_; 
v_reuseFailAlloc_2010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2010_, 0, v___x_2007_);
v___x_2009_ = v_reuseFailAlloc_2010_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
return v___x_2009_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg___boxed(lean_object* v_next_2012_, lean_object* v_a_2013_, lean_object* v___y_2014_){
_start:
{
lean_object* v_res_2015_; 
v_res_2015_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_next_2012_, v_a_2013_);
lean_dec(v_a_2013_);
lean_dec(v_next_2012_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(lean_object* v_a_2016_, lean_object* v___y_2017_){
_start:
{
lean_object* v_fst_2019_; lean_object* v_snd_2020_; lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2057_; 
v_fst_2019_ = lean_ctor_get(v_a_2016_, 0);
v_snd_2020_ = lean_ctor_get(v_a_2016_, 1);
v_isSharedCheck_2057_ = !lean_is_exclusive(v_a_2016_);
if (v_isSharedCheck_2057_ == 0)
{
v___x_2022_ = v_a_2016_;
v_isShared_2023_ = v_isSharedCheck_2057_;
goto v_resetjp_2021_;
}
else
{
lean_inc(v_snd_2020_);
lean_inc(v_fst_2019_);
lean_dec(v_a_2016_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2057_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v_size_2029_; lean_object* v_pos_2030_; uint8_t v___x_2031_; 
v_size_2029_ = lean_ctor_get(v_fst_2019_, 3);
v_pos_2030_ = lean_ctor_get(v_fst_2019_, 9);
v___x_2031_ = lean_nat_dec_lt(v_snd_2020_, v_pos_2030_);
if (v___x_2031_ == 0)
{
goto v___jp_2024_;
}
else
{
lean_object* v___x_2032_; uint8_t v___x_2033_; 
v___x_2032_ = lean_unsigned_to_nat(0u);
v___x_2033_ = lean_nat_dec_lt(v___x_2032_, v_size_2029_);
if (v___x_2033_ == 0)
{
goto v___jp_2024_;
}
else
{
lean_object* v___x_2034_; 
lean_del_object(v___x_2022_);
v___x_2034_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_snd_2020_, v___y_2017_);
if (lean_ptr_tag(v___x_2034_) == 0)
{
lean_object* v_a_2035_; lean_object* v___x_2037_; uint8_t v_isShared_2038_; uint8_t v_isSharedCheck_2048_; 
v_a_2035_ = lean_ctor_get(v___x_2034_, 0);
v_isSharedCheck_2048_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2037_ = v___x_2034_;
v_isShared_2038_ = v_isSharedCheck_2048_;
goto v_resetjp_2036_;
}
else
{
lean_inc(v_a_2035_);
lean_dec(v___x_2034_);
v___x_2037_ = lean_box(0);
v_isShared_2038_ = v_isSharedCheck_2048_;
goto v_resetjp_2036_;
}
v_resetjp_2036_:
{
if (lean_obj_tag(v_a_2035_) == 1)
{
lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; 
lean_dec_ref_known(v_a_2035_, 1);
lean_del_object(v___x_2037_);
lean_dec(v_fst_2019_);
v___x_2039_ = lean_st_ref_get(v___y_2017_);
v___x_2040_ = lean_unsigned_to_nat(1u);
v___x_2041_ = lean_nat_add(v_snd_2020_, v___x_2040_);
lean_dec(v_snd_2020_);
v___x_2042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2042_, 0, v___x_2039_);
lean_ctor_set(v___x_2042_, 1, v___x_2041_);
v_a_2016_ = v___x_2042_;
goto _start;
}
else
{
lean_object* v___x_2044_; lean_object* v___x_2046_; 
lean_dec(v_a_2035_);
v___x_2044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2044_, 0, v_fst_2019_);
lean_ctor_set(v___x_2044_, 1, v_snd_2020_);
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 0, v___x_2044_);
v___x_2046_ = v___x_2037_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v___x_2044_);
v___x_2046_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
return v___x_2046_;
}
}
}
}
else
{
lean_object* v_a_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2056_; 
lean_dec(v_snd_2020_);
lean_dec(v_fst_2019_);
v_a_2049_ = lean_ctor_get(v___x_2034_, 0);
v_isSharedCheck_2056_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2056_ == 0)
{
v___x_2051_ = v___x_2034_;
v_isShared_2052_ = v_isSharedCheck_2056_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_a_2049_);
lean_dec(v___x_2034_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2056_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
lean_object* v___x_2054_; 
if (v_isShared_2052_ == 0)
{
v___x_2054_ = v___x_2051_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2055_; 
v_reuseFailAlloc_2055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2055_, 0, v_a_2049_);
v___x_2054_ = v_reuseFailAlloc_2055_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
return v___x_2054_;
}
}
}
}
}
v___jp_2024_:
{
lean_object* v___x_2026_; 
if (v_isShared_2023_ == 0)
{
v___x_2026_ = v___x_2022_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v_fst_2019_);
lean_ctor_set(v_reuseFailAlloc_2028_, 1, v_snd_2020_);
v___x_2026_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
lean_object* v___x_2027_; 
v___x_2027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2027_, 0, v___x_2026_);
return v___x_2027_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg___boxed(lean_object* v_a_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_){
_start:
{
lean_object* v_res_2061_; 
v_res_2061_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(v_a_2058_, v___y_2059_);
lean_dec(v___y_2059_);
return v_res_2061_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(lean_object* v_t_2062_, lean_object* v_k_2063_){
_start:
{
if (!lean_is_scalar(v_t_2062_))
{
lean_object* v_k_2064_; lean_object* v_v_2065_; lean_object* v_l_2066_; lean_object* v_r_2067_; uint8_t v___x_2068_; 
v_k_2064_ = lean_ctor_get(v_t_2062_, 1);
v_v_2065_ = lean_ctor_get(v_t_2062_, 2);
v_l_2066_ = lean_ctor_get(v_t_2062_, 3);
v_r_2067_ = lean_ctor_get(v_t_2062_, 4);
v___x_2068_ = lean_nat_dec_lt(v_k_2063_, v_k_2064_);
if (v___x_2068_ == 0)
{
uint8_t v___x_2069_; 
v___x_2069_ = lean_nat_dec_eq(v_k_2063_, v_k_2064_);
if (v___x_2069_ == 0)
{
v_t_2062_ = v_r_2067_;
goto _start;
}
else
{
lean_object* v___x_2071_; 
lean_inc(v_v_2065_);
v___x_2071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2071_, 0, v_v_2065_);
return v___x_2071_;
}
}
else
{
v_t_2062_ = v_l_2066_;
goto _start;
}
}
else
{
lean_object* v___x_2073_; 
v___x_2073_ = lean_box(0);
return v___x_2073_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg___boxed(lean_object* v_t_2074_, lean_object* v_k_2075_){
_start:
{
lean_object* v_res_2076_; 
v_res_2076_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_t_2074_, v_k_2075_);
lean_dec(v_k_2075_);
lean_dec(v_t_2074_);
return v_res_2076_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(lean_object* v_k_2077_, lean_object* v_t_2078_){
_start:
{
if (!lean_is_scalar(v_t_2078_))
{
lean_object* v_k_2079_; lean_object* v_v_2080_; lean_object* v_l_2081_; lean_object* v_r_2082_; lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2737_; 
v_k_2079_ = lean_ctor_get(v_t_2078_, 1);
v_v_2080_ = lean_ctor_get(v_t_2078_, 2);
v_l_2081_ = lean_ctor_get(v_t_2078_, 3);
v_r_2082_ = lean_ctor_get(v_t_2078_, 4);
v_isSharedCheck_2737_ = !lean_is_exclusive(v_t_2078_);
if (v_isSharedCheck_2737_ == 0)
{
lean_object* v_unused_2738_; 
v_unused_2738_ = lean_ctor_get(v_t_2078_, 0);
lean_dec(v_unused_2738_);
v___x_2084_ = v_t_2078_;
v_isShared_2085_ = v_isSharedCheck_2737_;
goto v_resetjp_2083_;
}
else
{
lean_inc(v_r_2082_);
lean_inc(v_l_2081_);
lean_inc(v_v_2080_);
lean_inc(v_k_2079_);
lean_dec(v_t_2078_);
v___x_2084_ = lean_box(0);
v_isShared_2085_ = v_isSharedCheck_2737_;
goto v_resetjp_2083_;
}
v_resetjp_2083_:
{
uint8_t v___x_2086_; 
v___x_2086_ = lean_nat_dec_lt(v_k_2077_, v_k_2079_);
if (v___x_2086_ == 0)
{
uint8_t v___x_2087_; 
v___x_2087_ = lean_nat_dec_eq(v_k_2077_, v_k_2079_);
if (v___x_2087_ == 0)
{
lean_object* v_impl_2088_; lean_object* v___x_2089_; 
v_impl_2088_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_2077_, v_r_2082_);
v___x_2089_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2088_))
{
if (!lean_is_scalar(v_l_2081_))
{
lean_object* v_size_2090_; lean_object* v_size_2091_; lean_object* v_k_2092_; lean_object* v_v_2093_; lean_object* v_l_2094_; lean_object* v_r_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v_size_2090_ = lean_ctor_get(v_impl_2088_, 0);
v_size_2091_ = lean_ctor_get(v_l_2081_, 0);
v_k_2092_ = lean_ctor_get(v_l_2081_, 1);
v_v_2093_ = lean_ctor_get(v_l_2081_, 2);
v_l_2094_ = lean_ctor_get(v_l_2081_, 3);
v_r_2095_ = lean_ctor_get(v_l_2081_, 4);
lean_inc(v_r_2095_);
v___x_2096_ = lean_unsigned_to_nat(3u);
v___x_2097_ = lean_nat_mul(v___x_2096_, v_size_2090_);
v___x_2098_ = lean_nat_dec_lt(v___x_2097_, v_size_2091_);
lean_dec(v___x_2097_);
if (v___x_2098_ == 0)
{
lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2102_; 
lean_dec(v_r_2095_);
v___x_2099_ = lean_nat_add(v___x_2089_, v_size_2091_);
v___x_2100_ = lean_nat_add(v___x_2099_, v_size_2090_);
lean_dec(v___x_2099_);
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v_impl_2088_);
lean_ctor_set(v___x_2084_, 0, v___x_2100_);
v___x_2102_ = v___x_2084_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v___x_2100_);
lean_ctor_set(v_reuseFailAlloc_2103_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2103_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2103_, 3, v_l_2081_);
lean_ctor_set(v_reuseFailAlloc_2103_, 4, v_impl_2088_);
v___x_2102_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
return v___x_2102_;
}
}
else
{
lean_object* v___x_2105_; uint8_t v_isShared_2106_; uint8_t v_isSharedCheck_2169_; 
lean_inc(v_l_2094_);
lean_inc(v_v_2093_);
lean_inc(v_k_2092_);
lean_inc(v_size_2091_);
v_isSharedCheck_2169_ = !lean_is_exclusive(v_l_2081_);
if (v_isSharedCheck_2169_ == 0)
{
lean_object* v_unused_2170_; lean_object* v_unused_2171_; lean_object* v_unused_2172_; lean_object* v_unused_2173_; lean_object* v_unused_2174_; 
v_unused_2170_ = lean_ctor_get(v_l_2081_, 4);
lean_dec(v_unused_2170_);
v_unused_2171_ = lean_ctor_get(v_l_2081_, 3);
lean_dec(v_unused_2171_);
v_unused_2172_ = lean_ctor_get(v_l_2081_, 2);
lean_dec(v_unused_2172_);
v_unused_2173_ = lean_ctor_get(v_l_2081_, 1);
lean_dec(v_unused_2173_);
v_unused_2174_ = lean_ctor_get(v_l_2081_, 0);
lean_dec(v_unused_2174_);
v___x_2105_ = v_l_2081_;
v_isShared_2106_ = v_isSharedCheck_2169_;
goto v_resetjp_2104_;
}
else
{
lean_dec(v_l_2081_);
v___x_2105_ = lean_box(0);
v_isShared_2106_ = v_isSharedCheck_2169_;
goto v_resetjp_2104_;
}
v_resetjp_2104_:
{
lean_object* v_size_2107_; lean_object* v_size_2108_; lean_object* v_k_2109_; lean_object* v_v_2110_; lean_object* v_l_2111_; lean_object* v_r_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; uint8_t v___x_2115_; 
v_size_2107_ = lean_ctor_get(v_l_2094_, 0);
v_size_2108_ = lean_ctor_get(v_r_2095_, 0);
v_k_2109_ = lean_ctor_get(v_r_2095_, 1);
v_v_2110_ = lean_ctor_get(v_r_2095_, 2);
v_l_2111_ = lean_ctor_get(v_r_2095_, 3);
v_r_2112_ = lean_ctor_get(v_r_2095_, 4);
v___x_2113_ = lean_unsigned_to_nat(2u);
v___x_2114_ = lean_nat_mul(v___x_2113_, v_size_2107_);
v___x_2115_ = lean_nat_dec_lt(v_size_2108_, v___x_2114_);
lean_dec(v___x_2114_);
if (v___x_2115_ == 0)
{
lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2144_; 
lean_inc(v_r_2112_);
lean_inc(v_l_2111_);
lean_inc(v_v_2110_);
lean_inc(v_k_2109_);
v_isSharedCheck_2144_ = !lean_is_exclusive(v_r_2095_);
if (v_isSharedCheck_2144_ == 0)
{
lean_object* v_unused_2145_; lean_object* v_unused_2146_; lean_object* v_unused_2147_; lean_object* v_unused_2148_; lean_object* v_unused_2149_; 
v_unused_2145_ = lean_ctor_get(v_r_2095_, 4);
lean_dec(v_unused_2145_);
v_unused_2146_ = lean_ctor_get(v_r_2095_, 3);
lean_dec(v_unused_2146_);
v_unused_2147_ = lean_ctor_get(v_r_2095_, 2);
lean_dec(v_unused_2147_);
v_unused_2148_ = lean_ctor_get(v_r_2095_, 1);
lean_dec(v_unused_2148_);
v_unused_2149_ = lean_ctor_get(v_r_2095_, 0);
lean_dec(v_unused_2149_);
v___x_2117_ = v_r_2095_;
v_isShared_2118_ = v_isSharedCheck_2144_;
goto v_resetjp_2116_;
}
else
{
lean_dec(v_r_2095_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2144_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___y_2122_; lean_object* v___y_2123_; lean_object* v___y_2124_; lean_object* v___x_2132_; lean_object* v___y_2134_; 
v___x_2119_ = lean_nat_add(v___x_2089_, v_size_2091_);
lean_dec(v_size_2091_);
v___x_2120_ = lean_nat_add(v___x_2119_, v_size_2090_);
lean_dec(v___x_2119_);
v___x_2132_ = lean_nat_add(v___x_2089_, v_size_2107_);
if (!lean_is_scalar(v_l_2111_))
{
lean_object* v_size_2142_; 
v_size_2142_ = lean_ctor_get(v_l_2111_, 0);
lean_inc(v_size_2142_);
v___y_2134_ = v_size_2142_;
goto v___jp_2133_;
}
else
{
lean_object* v___x_2143_; 
v___x_2143_ = lean_unsigned_to_nat(0u);
v___y_2134_ = v___x_2143_;
goto v___jp_2133_;
}
v___jp_2121_:
{
lean_object* v___x_2125_; lean_object* v___x_2127_; 
v___x_2125_ = lean_nat_add(v___y_2123_, v___y_2124_);
lean_dec(v___y_2124_);
lean_dec(v___y_2123_);
if (v_isShared_2118_ == 0)
{
lean_ctor_set(v___x_2117_, 4, v_impl_2088_);
lean_ctor_set(v___x_2117_, 3, v_r_2112_);
lean_ctor_set(v___x_2117_, 2, v_v_2080_);
lean_ctor_set(v___x_2117_, 1, v_k_2079_);
lean_ctor_set(v___x_2117_, 0, v___x_2125_);
v___x_2127_ = v___x_2117_;
goto v_reusejp_2126_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v___x_2125_);
lean_ctor_set(v_reuseFailAlloc_2131_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2131_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2131_, 3, v_r_2112_);
lean_ctor_set(v_reuseFailAlloc_2131_, 4, v_impl_2088_);
v___x_2127_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2126_;
}
v_reusejp_2126_:
{
lean_object* v___x_2129_; 
if (v_isShared_2106_ == 0)
{
lean_ctor_set(v___x_2105_, 4, v___x_2127_);
lean_ctor_set(v___x_2105_, 3, v___y_2122_);
lean_ctor_set(v___x_2105_, 2, v_v_2110_);
lean_ctor_set(v___x_2105_, 1, v_k_2109_);
lean_ctor_set(v___x_2105_, 0, v___x_2120_);
v___x_2129_ = v___x_2105_;
goto v_reusejp_2128_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v___x_2120_);
lean_ctor_set(v_reuseFailAlloc_2130_, 1, v_k_2109_);
lean_ctor_set(v_reuseFailAlloc_2130_, 2, v_v_2110_);
lean_ctor_set(v_reuseFailAlloc_2130_, 3, v___y_2122_);
lean_ctor_set(v_reuseFailAlloc_2130_, 4, v___x_2127_);
v___x_2129_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2128_;
}
v_reusejp_2128_:
{
return v___x_2129_;
}
}
}
v___jp_2133_:
{
lean_object* v___x_2135_; lean_object* v___x_2137_; 
v___x_2135_ = lean_nat_add(v___x_2132_, v___y_2134_);
lean_dec(v___y_2134_);
lean_dec(v___x_2132_);
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v_l_2111_);
lean_ctor_set(v___x_2084_, 3, v_l_2094_);
lean_ctor_set(v___x_2084_, 2, v_v_2093_);
lean_ctor_set(v___x_2084_, 1, v_k_2092_);
lean_ctor_set(v___x_2084_, 0, v___x_2135_);
v___x_2137_ = v___x_2084_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2135_);
lean_ctor_set(v_reuseFailAlloc_2141_, 1, v_k_2092_);
lean_ctor_set(v_reuseFailAlloc_2141_, 2, v_v_2093_);
lean_ctor_set(v_reuseFailAlloc_2141_, 3, v_l_2094_);
lean_ctor_set(v_reuseFailAlloc_2141_, 4, v_l_2111_);
v___x_2137_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2136_;
}
v_reusejp_2136_:
{
lean_object* v___x_2138_; 
v___x_2138_ = lean_nat_add(v___x_2089_, v_size_2090_);
if (!lean_is_scalar(v_r_2112_))
{
lean_object* v_size_2139_; 
v_size_2139_ = lean_ctor_get(v_r_2112_, 0);
lean_inc(v_size_2139_);
v___y_2122_ = v___x_2137_;
v___y_2123_ = v___x_2138_;
v___y_2124_ = v_size_2139_;
goto v___jp_2121_;
}
else
{
lean_object* v___x_2140_; 
v___x_2140_ = lean_unsigned_to_nat(0u);
v___y_2122_ = v___x_2137_;
v___y_2123_ = v___x_2138_;
v___y_2124_ = v___x_2140_;
goto v___jp_2121_;
}
}
}
}
}
else
{
lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2155_; 
lean_del_object(v___x_2084_);
v___x_2150_ = lean_nat_add(v___x_2089_, v_size_2091_);
lean_dec(v_size_2091_);
v___x_2151_ = lean_nat_add(v___x_2150_, v_size_2090_);
lean_dec(v___x_2150_);
v___x_2152_ = lean_nat_add(v___x_2089_, v_size_2090_);
v___x_2153_ = lean_nat_add(v___x_2152_, v_size_2108_);
lean_dec(v___x_2152_);
lean_inc_ref(v_impl_2088_);
if (v_isShared_2106_ == 0)
{
lean_ctor_set(v___x_2105_, 4, v_impl_2088_);
lean_ctor_set(v___x_2105_, 3, v_r_2095_);
lean_ctor_set(v___x_2105_, 2, v_v_2080_);
lean_ctor_set(v___x_2105_, 1, v_k_2079_);
lean_ctor_set(v___x_2105_, 0, v___x_2153_);
v___x_2155_ = v___x_2105_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v___x_2153_);
lean_ctor_set(v_reuseFailAlloc_2168_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2168_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2168_, 3, v_r_2095_);
lean_ctor_set(v_reuseFailAlloc_2168_, 4, v_impl_2088_);
v___x_2155_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
lean_object* v___x_2157_; uint8_t v_isShared_2158_; uint8_t v_isSharedCheck_2162_; 
v_isSharedCheck_2162_ = !lean_is_exclusive(v_impl_2088_);
if (v_isSharedCheck_2162_ == 0)
{
lean_object* v_unused_2163_; lean_object* v_unused_2164_; lean_object* v_unused_2165_; lean_object* v_unused_2166_; lean_object* v_unused_2167_; 
v_unused_2163_ = lean_ctor_get(v_impl_2088_, 4);
lean_dec(v_unused_2163_);
v_unused_2164_ = lean_ctor_get(v_impl_2088_, 3);
lean_dec(v_unused_2164_);
v_unused_2165_ = lean_ctor_get(v_impl_2088_, 2);
lean_dec(v_unused_2165_);
v_unused_2166_ = lean_ctor_get(v_impl_2088_, 1);
lean_dec(v_unused_2166_);
v_unused_2167_ = lean_ctor_get(v_impl_2088_, 0);
lean_dec(v_unused_2167_);
v___x_2157_ = v_impl_2088_;
v_isShared_2158_ = v_isSharedCheck_2162_;
goto v_resetjp_2156_;
}
else
{
lean_dec(v_impl_2088_);
v___x_2157_ = lean_box(0);
v_isShared_2158_ = v_isSharedCheck_2162_;
goto v_resetjp_2156_;
}
v_resetjp_2156_:
{
lean_object* v___x_2160_; 
if (v_isShared_2158_ == 0)
{
lean_ctor_set(v___x_2157_, 4, v___x_2155_);
lean_ctor_set(v___x_2157_, 3, v_l_2094_);
lean_ctor_set(v___x_2157_, 2, v_v_2093_);
lean_ctor_set(v___x_2157_, 1, v_k_2092_);
lean_ctor_set(v___x_2157_, 0, v___x_2151_);
v___x_2160_ = v___x_2157_;
goto v_reusejp_2159_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v___x_2151_);
lean_ctor_set(v_reuseFailAlloc_2161_, 1, v_k_2092_);
lean_ctor_set(v_reuseFailAlloc_2161_, 2, v_v_2093_);
lean_ctor_set(v_reuseFailAlloc_2161_, 3, v_l_2094_);
lean_ctor_set(v_reuseFailAlloc_2161_, 4, v___x_2155_);
v___x_2160_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2159_;
}
v_reusejp_2159_:
{
return v___x_2160_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2175_; lean_object* v___x_2176_; lean_object* v___x_2178_; 
v_size_2175_ = lean_ctor_get(v_impl_2088_, 0);
v___x_2176_ = lean_nat_add(v___x_2089_, v_size_2175_);
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v_impl_2088_);
lean_ctor_set(v___x_2084_, 0, v___x_2176_);
v___x_2178_ = v___x_2084_;
goto v_reusejp_2177_;
}
else
{
lean_object* v_reuseFailAlloc_2179_; 
v_reuseFailAlloc_2179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2179_, 0, v___x_2176_);
lean_ctor_set(v_reuseFailAlloc_2179_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2179_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2179_, 3, v_l_2081_);
lean_ctor_set(v_reuseFailAlloc_2179_, 4, v_impl_2088_);
v___x_2178_ = v_reuseFailAlloc_2179_;
goto v_reusejp_2177_;
}
v_reusejp_2177_:
{
return v___x_2178_;
}
}
}
else
{
if (!lean_is_scalar(v_l_2081_))
{
lean_object* v_l_2180_; 
v_l_2180_ = lean_ctor_get(v_l_2081_, 3);
if (!lean_is_scalar(v_l_2180_))
{
lean_object* v_r_2181_; 
lean_inc_ref(v_l_2180_);
v_r_2181_ = lean_ctor_get(v_l_2081_, 4);
lean_inc(v_r_2181_);
if (!lean_is_scalar(v_r_2181_))
{
lean_object* v_size_2182_; lean_object* v_k_2183_; lean_object* v_v_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2197_; 
v_size_2182_ = lean_ctor_get(v_l_2081_, 0);
v_k_2183_ = lean_ctor_get(v_l_2081_, 1);
v_v_2184_ = lean_ctor_get(v_l_2081_, 2);
v_isSharedCheck_2197_ = !lean_is_exclusive(v_l_2081_);
if (v_isSharedCheck_2197_ == 0)
{
lean_object* v_unused_2198_; lean_object* v_unused_2199_; 
v_unused_2198_ = lean_ctor_get(v_l_2081_, 4);
lean_dec(v_unused_2198_);
v_unused_2199_ = lean_ctor_get(v_l_2081_, 3);
lean_dec(v_unused_2199_);
v___x_2186_ = v_l_2081_;
v_isShared_2187_ = v_isSharedCheck_2197_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_v_2184_);
lean_inc(v_k_2183_);
lean_inc(v_size_2182_);
lean_dec(v_l_2081_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2197_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
lean_object* v_size_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2192_; 
v_size_2188_ = lean_ctor_get(v_r_2181_, 0);
v___x_2189_ = lean_nat_add(v___x_2089_, v_size_2182_);
lean_dec(v_size_2182_);
v___x_2190_ = lean_nat_add(v___x_2089_, v_size_2188_);
if (v_isShared_2187_ == 0)
{
lean_ctor_set(v___x_2186_, 4, v_impl_2088_);
lean_ctor_set(v___x_2186_, 3, v_r_2181_);
lean_ctor_set(v___x_2186_, 2, v_v_2080_);
lean_ctor_set(v___x_2186_, 1, v_k_2079_);
lean_ctor_set(v___x_2186_, 0, v___x_2190_);
v___x_2192_ = v___x_2186_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v___x_2190_);
lean_ctor_set(v_reuseFailAlloc_2196_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2196_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2196_, 3, v_r_2181_);
lean_ctor_set(v_reuseFailAlloc_2196_, 4, v_impl_2088_);
v___x_2192_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
lean_object* v___x_2194_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v___x_2192_);
lean_ctor_set(v___x_2084_, 3, v_l_2180_);
lean_ctor_set(v___x_2084_, 2, v_v_2184_);
lean_ctor_set(v___x_2084_, 1, v_k_2183_);
lean_ctor_set(v___x_2084_, 0, v___x_2189_);
v___x_2194_ = v___x_2084_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v___x_2189_);
lean_ctor_set(v_reuseFailAlloc_2195_, 1, v_k_2183_);
lean_ctor_set(v_reuseFailAlloc_2195_, 2, v_v_2184_);
lean_ctor_set(v_reuseFailAlloc_2195_, 3, v_l_2180_);
lean_ctor_set(v_reuseFailAlloc_2195_, 4, v___x_2192_);
v___x_2194_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
return v___x_2194_;
}
}
}
}
else
{
lean_object* v_k_2200_; lean_object* v_v_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2212_; 
v_k_2200_ = lean_ctor_get(v_l_2081_, 1);
v_v_2201_ = lean_ctor_get(v_l_2081_, 2);
v_isSharedCheck_2212_ = !lean_is_exclusive(v_l_2081_);
if (v_isSharedCheck_2212_ == 0)
{
lean_object* v_unused_2213_; lean_object* v_unused_2214_; lean_object* v_unused_2215_; 
v_unused_2213_ = lean_ctor_get(v_l_2081_, 4);
lean_dec(v_unused_2213_);
v_unused_2214_ = lean_ctor_get(v_l_2081_, 3);
lean_dec(v_unused_2214_);
v_unused_2215_ = lean_ctor_get(v_l_2081_, 0);
lean_dec(v_unused_2215_);
v___x_2203_ = v_l_2081_;
v_isShared_2204_ = v_isSharedCheck_2212_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_v_2201_);
lean_inc(v_k_2200_);
lean_dec(v_l_2081_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2212_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2205_; lean_object* v___x_2207_; 
v___x_2205_ = lean_unsigned_to_nat(3u);
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 3, v_r_2181_);
lean_ctor_set(v___x_2203_, 2, v_v_2080_);
lean_ctor_set(v___x_2203_, 1, v_k_2079_);
lean_ctor_set(v___x_2203_, 0, v___x_2089_);
v___x_2207_ = v___x_2203_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v___x_2089_);
lean_ctor_set(v_reuseFailAlloc_2211_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2211_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2211_, 3, v_r_2181_);
lean_ctor_set(v_reuseFailAlloc_2211_, 4, v_r_2181_);
v___x_2207_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
lean_object* v___x_2209_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v___x_2207_);
lean_ctor_set(v___x_2084_, 3, v_l_2180_);
lean_ctor_set(v___x_2084_, 2, v_v_2201_);
lean_ctor_set(v___x_2084_, 1, v_k_2200_);
lean_ctor_set(v___x_2084_, 0, v___x_2205_);
v___x_2209_ = v___x_2084_;
goto v_reusejp_2208_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v___x_2205_);
lean_ctor_set(v_reuseFailAlloc_2210_, 1, v_k_2200_);
lean_ctor_set(v_reuseFailAlloc_2210_, 2, v_v_2201_);
lean_ctor_set(v_reuseFailAlloc_2210_, 3, v_l_2180_);
lean_ctor_set(v_reuseFailAlloc_2210_, 4, v___x_2207_);
v___x_2209_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2208_;
}
v_reusejp_2208_:
{
return v___x_2209_;
}
}
}
}
}
else
{
lean_object* v_r_2216_; 
v_r_2216_ = lean_ctor_get(v_l_2081_, 4);
lean_inc(v_r_2216_);
if (!lean_is_scalar(v_r_2216_))
{
lean_object* v_k_2217_; lean_object* v_v_2218_; lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2241_; 
lean_inc(v_l_2180_);
v_k_2217_ = lean_ctor_get(v_l_2081_, 1);
v_v_2218_ = lean_ctor_get(v_l_2081_, 2);
v_isSharedCheck_2241_ = !lean_is_exclusive(v_l_2081_);
if (v_isSharedCheck_2241_ == 0)
{
lean_object* v_unused_2242_; lean_object* v_unused_2243_; lean_object* v_unused_2244_; 
v_unused_2242_ = lean_ctor_get(v_l_2081_, 4);
lean_dec(v_unused_2242_);
v_unused_2243_ = lean_ctor_get(v_l_2081_, 3);
lean_dec(v_unused_2243_);
v_unused_2244_ = lean_ctor_get(v_l_2081_, 0);
lean_dec(v_unused_2244_);
v___x_2220_ = v_l_2081_;
v_isShared_2221_ = v_isSharedCheck_2241_;
goto v_resetjp_2219_;
}
else
{
lean_inc(v_v_2218_);
lean_inc(v_k_2217_);
lean_dec(v_l_2081_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2241_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
lean_object* v_k_2222_; lean_object* v_v_2223_; lean_object* v___x_2225_; uint8_t v_isShared_2226_; uint8_t v_isSharedCheck_2237_; 
v_k_2222_ = lean_ctor_get(v_r_2216_, 1);
v_v_2223_ = lean_ctor_get(v_r_2216_, 2);
v_isSharedCheck_2237_ = !lean_is_exclusive(v_r_2216_);
if (v_isSharedCheck_2237_ == 0)
{
lean_object* v_unused_2238_; lean_object* v_unused_2239_; lean_object* v_unused_2240_; 
v_unused_2238_ = lean_ctor_get(v_r_2216_, 4);
lean_dec(v_unused_2238_);
v_unused_2239_ = lean_ctor_get(v_r_2216_, 3);
lean_dec(v_unused_2239_);
v_unused_2240_ = lean_ctor_get(v_r_2216_, 0);
lean_dec(v_unused_2240_);
v___x_2225_ = v_r_2216_;
v_isShared_2226_ = v_isSharedCheck_2237_;
goto v_resetjp_2224_;
}
else
{
lean_inc(v_v_2223_);
lean_inc(v_k_2222_);
lean_dec(v_r_2216_);
v___x_2225_ = lean_box(0);
v_isShared_2226_ = v_isSharedCheck_2237_;
goto v_resetjp_2224_;
}
v_resetjp_2224_:
{
lean_object* v___x_2227_; lean_object* v___x_2229_; 
v___x_2227_ = lean_unsigned_to_nat(3u);
if (v_isShared_2226_ == 0)
{
lean_ctor_set(v___x_2225_, 4, v_l_2180_);
lean_ctor_set(v___x_2225_, 3, v_l_2180_);
lean_ctor_set(v___x_2225_, 2, v_v_2218_);
lean_ctor_set(v___x_2225_, 1, v_k_2217_);
lean_ctor_set(v___x_2225_, 0, v___x_2089_);
v___x_2229_ = v___x_2225_;
goto v_reusejp_2228_;
}
else
{
lean_object* v_reuseFailAlloc_2236_; 
v_reuseFailAlloc_2236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2236_, 0, v___x_2089_);
lean_ctor_set(v_reuseFailAlloc_2236_, 1, v_k_2217_);
lean_ctor_set(v_reuseFailAlloc_2236_, 2, v_v_2218_);
lean_ctor_set(v_reuseFailAlloc_2236_, 3, v_l_2180_);
lean_ctor_set(v_reuseFailAlloc_2236_, 4, v_l_2180_);
v___x_2229_ = v_reuseFailAlloc_2236_;
goto v_reusejp_2228_;
}
v_reusejp_2228_:
{
lean_object* v___x_2231_; 
if (v_isShared_2221_ == 0)
{
lean_ctor_set(v___x_2220_, 4, v_l_2180_);
lean_ctor_set(v___x_2220_, 2, v_v_2080_);
lean_ctor_set(v___x_2220_, 1, v_k_2079_);
lean_ctor_set(v___x_2220_, 0, v___x_2089_);
v___x_2231_ = v___x_2220_;
goto v_reusejp_2230_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v___x_2089_);
lean_ctor_set(v_reuseFailAlloc_2235_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2235_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2235_, 3, v_l_2180_);
lean_ctor_set(v_reuseFailAlloc_2235_, 4, v_l_2180_);
v___x_2231_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2230_;
}
v_reusejp_2230_:
{
lean_object* v___x_2233_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v___x_2231_);
lean_ctor_set(v___x_2084_, 3, v___x_2229_);
lean_ctor_set(v___x_2084_, 2, v_v_2223_);
lean_ctor_set(v___x_2084_, 1, v_k_2222_);
lean_ctor_set(v___x_2084_, 0, v___x_2227_);
v___x_2233_ = v___x_2084_;
goto v_reusejp_2232_;
}
else
{
lean_object* v_reuseFailAlloc_2234_; 
v_reuseFailAlloc_2234_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2234_, 0, v___x_2227_);
lean_ctor_set(v_reuseFailAlloc_2234_, 1, v_k_2222_);
lean_ctor_set(v_reuseFailAlloc_2234_, 2, v_v_2223_);
lean_ctor_set(v_reuseFailAlloc_2234_, 3, v___x_2229_);
lean_ctor_set(v_reuseFailAlloc_2234_, 4, v___x_2231_);
v___x_2233_ = v_reuseFailAlloc_2234_;
goto v_reusejp_2232_;
}
v_reusejp_2232_:
{
return v___x_2233_;
}
}
}
}
}
}
else
{
lean_object* v___x_2245_; lean_object* v___x_2247_; 
v___x_2245_ = lean_unsigned_to_nat(2u);
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v_r_2216_);
lean_ctor_set(v___x_2084_, 0, v___x_2245_);
v___x_2247_ = v___x_2084_;
goto v_reusejp_2246_;
}
else
{
lean_object* v_reuseFailAlloc_2248_; 
v_reuseFailAlloc_2248_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2248_, 0, v___x_2245_);
lean_ctor_set(v_reuseFailAlloc_2248_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2248_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2248_, 3, v_l_2081_);
lean_ctor_set(v_reuseFailAlloc_2248_, 4, v_r_2216_);
v___x_2247_ = v_reuseFailAlloc_2248_;
goto v_reusejp_2246_;
}
v_reusejp_2246_:
{
return v___x_2247_;
}
}
}
}
else
{
lean_object* v___x_2250_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v_l_2081_);
lean_ctor_set(v___x_2084_, 0, v___x_2089_);
v___x_2250_ = v___x_2084_;
goto v_reusejp_2249_;
}
else
{
lean_object* v_reuseFailAlloc_2251_; 
v_reuseFailAlloc_2251_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2251_, 0, v___x_2089_);
lean_ctor_set(v_reuseFailAlloc_2251_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2251_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2251_, 3, v_l_2081_);
lean_ctor_set(v_reuseFailAlloc_2251_, 4, v_l_2081_);
v___x_2250_ = v_reuseFailAlloc_2251_;
goto v_reusejp_2249_;
}
v_reusejp_2249_:
{
return v___x_2250_;
}
}
}
}
else
{
lean_del_object(v___x_2084_);
lean_dec(v_v_2080_);
lean_dec(v_k_2079_);
if (!lean_is_scalar(v_l_2081_))
{
if (!lean_is_scalar(v_r_2082_))
{
lean_object* v_size_2252_; lean_object* v_k_2253_; lean_object* v_v_2254_; lean_object* v_l_2255_; lean_object* v_r_2256_; lean_object* v_size_2257_; lean_object* v_k_2258_; lean_object* v_v_2259_; lean_object* v_l_2260_; lean_object* v_r_2261_; lean_object* v___x_2262_; uint8_t v___x_2263_; 
v_size_2252_ = lean_ctor_get(v_l_2081_, 0);
v_k_2253_ = lean_ctor_get(v_l_2081_, 1);
v_v_2254_ = lean_ctor_get(v_l_2081_, 2);
v_l_2255_ = lean_ctor_get(v_l_2081_, 3);
v_r_2256_ = lean_ctor_get(v_l_2081_, 4);
lean_inc(v_r_2256_);
v_size_2257_ = lean_ctor_get(v_r_2082_, 0);
v_k_2258_ = lean_ctor_get(v_r_2082_, 1);
v_v_2259_ = lean_ctor_get(v_r_2082_, 2);
v_l_2260_ = lean_ctor_get(v_r_2082_, 3);
lean_inc(v_l_2260_);
v_r_2261_ = lean_ctor_get(v_r_2082_, 4);
v___x_2262_ = lean_unsigned_to_nat(1u);
v___x_2263_ = lean_nat_dec_lt(v_size_2252_, v_size_2257_);
if (v___x_2263_ == 0)
{
lean_object* v___x_2265_; uint8_t v_isShared_2266_; uint8_t v_isSharedCheck_2399_; 
lean_inc(v_l_2255_);
lean_inc(v_v_2254_);
lean_inc(v_k_2253_);
v_isSharedCheck_2399_ = !lean_is_exclusive(v_l_2081_);
if (v_isSharedCheck_2399_ == 0)
{
lean_object* v_unused_2400_; lean_object* v_unused_2401_; lean_object* v_unused_2402_; lean_object* v_unused_2403_; lean_object* v_unused_2404_; 
v_unused_2400_ = lean_ctor_get(v_l_2081_, 4);
lean_dec(v_unused_2400_);
v_unused_2401_ = lean_ctor_get(v_l_2081_, 3);
lean_dec(v_unused_2401_);
v_unused_2402_ = lean_ctor_get(v_l_2081_, 2);
lean_dec(v_unused_2402_);
v_unused_2403_ = lean_ctor_get(v_l_2081_, 1);
lean_dec(v_unused_2403_);
v_unused_2404_ = lean_ctor_get(v_l_2081_, 0);
lean_dec(v_unused_2404_);
v___x_2265_ = v_l_2081_;
v_isShared_2266_ = v_isSharedCheck_2399_;
goto v_resetjp_2264_;
}
else
{
lean_dec(v_l_2081_);
v___x_2265_ = lean_box(0);
v_isShared_2266_ = v_isSharedCheck_2399_;
goto v_resetjp_2264_;
}
v_resetjp_2264_:
{
lean_object* v___x_2267_; lean_object* v_tree_2268_; 
v___x_2267_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2253_, v_v_2254_, v_l_2255_, v_r_2256_);
v_tree_2268_ = lean_ctor_get(v___x_2267_, 2);
if (!lean_is_scalar(v_tree_2268_))
{
lean_object* v_k_2269_; lean_object* v_v_2270_; lean_object* v_size_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; uint8_t v___x_2274_; 
lean_inc_ref(v_tree_2268_);
v_k_2269_ = lean_ctor_get(v___x_2267_, 0);
lean_inc(v_k_2269_);
v_v_2270_ = lean_ctor_get(v___x_2267_, 1);
lean_inc(v_v_2270_);
lean_dec_ref(v___x_2267_);
v_size_2271_ = lean_ctor_get(v_tree_2268_, 0);
v___x_2272_ = lean_unsigned_to_nat(3u);
v___x_2273_ = lean_nat_mul(v___x_2272_, v_size_2271_);
v___x_2274_ = lean_nat_dec_lt(v___x_2273_, v_size_2257_);
lean_dec(v___x_2273_);
if (v___x_2274_ == 0)
{
lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2278_; 
lean_dec(v_l_2260_);
v___x_2275_ = lean_nat_add(v___x_2262_, v_size_2271_);
v___x_2276_ = lean_nat_add(v___x_2275_, v_size_2257_);
lean_dec(v___x_2275_);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 4, v_r_2082_);
lean_ctor_set(v___x_2265_, 3, v_tree_2268_);
lean_ctor_set(v___x_2265_, 2, v_v_2270_);
lean_ctor_set(v___x_2265_, 1, v_k_2269_);
lean_ctor_set(v___x_2265_, 0, v___x_2276_);
v___x_2278_ = v___x_2265_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v___x_2276_);
lean_ctor_set(v_reuseFailAlloc_2279_, 1, v_k_2269_);
lean_ctor_set(v_reuseFailAlloc_2279_, 2, v_v_2270_);
lean_ctor_set(v_reuseFailAlloc_2279_, 3, v_tree_2268_);
lean_ctor_set(v_reuseFailAlloc_2279_, 4, v_r_2082_);
v___x_2278_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
return v___x_2278_;
}
}
else
{
lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2334_; 
lean_inc(v_r_2261_);
lean_inc(v_v_2259_);
lean_inc(v_k_2258_);
lean_inc(v_size_2257_);
v_isSharedCheck_2334_ = !lean_is_exclusive(v_r_2082_);
if (v_isSharedCheck_2334_ == 0)
{
lean_object* v_unused_2335_; lean_object* v_unused_2336_; lean_object* v_unused_2337_; lean_object* v_unused_2338_; lean_object* v_unused_2339_; 
v_unused_2335_ = lean_ctor_get(v_r_2082_, 4);
lean_dec(v_unused_2335_);
v_unused_2336_ = lean_ctor_get(v_r_2082_, 3);
lean_dec(v_unused_2336_);
v_unused_2337_ = lean_ctor_get(v_r_2082_, 2);
lean_dec(v_unused_2337_);
v_unused_2338_ = lean_ctor_get(v_r_2082_, 1);
lean_dec(v_unused_2338_);
v_unused_2339_ = lean_ctor_get(v_r_2082_, 0);
lean_dec(v_unused_2339_);
v___x_2281_ = v_r_2082_;
v_isShared_2282_ = v_isSharedCheck_2334_;
goto v_resetjp_2280_;
}
else
{
lean_dec(v_r_2082_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2334_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v_size_2283_; lean_object* v_k_2284_; lean_object* v_v_2285_; lean_object* v_l_2286_; lean_object* v_r_2287_; lean_object* v_size_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; uint8_t v___x_2291_; 
v_size_2283_ = lean_ctor_get(v_l_2260_, 0);
v_k_2284_ = lean_ctor_get(v_l_2260_, 1);
v_v_2285_ = lean_ctor_get(v_l_2260_, 2);
v_l_2286_ = lean_ctor_get(v_l_2260_, 3);
v_r_2287_ = lean_ctor_get(v_l_2260_, 4);
v_size_2288_ = lean_ctor_get(v_r_2261_, 0);
v___x_2289_ = lean_unsigned_to_nat(2u);
v___x_2290_ = lean_nat_mul(v___x_2289_, v_size_2288_);
v___x_2291_ = lean_nat_dec_lt(v_size_2283_, v___x_2290_);
lean_dec(v___x_2290_);
if (v___x_2291_ == 0)
{
lean_object* v___x_2293_; uint8_t v_isShared_2294_; uint8_t v_isSharedCheck_2319_; 
lean_inc(v_r_2287_);
lean_inc(v_l_2286_);
lean_inc(v_v_2285_);
lean_inc(v_k_2284_);
v_isSharedCheck_2319_ = !lean_is_exclusive(v_l_2260_);
if (v_isSharedCheck_2319_ == 0)
{
lean_object* v_unused_2320_; lean_object* v_unused_2321_; lean_object* v_unused_2322_; lean_object* v_unused_2323_; lean_object* v_unused_2324_; 
v_unused_2320_ = lean_ctor_get(v_l_2260_, 4);
lean_dec(v_unused_2320_);
v_unused_2321_ = lean_ctor_get(v_l_2260_, 3);
lean_dec(v_unused_2321_);
v_unused_2322_ = lean_ctor_get(v_l_2260_, 2);
lean_dec(v_unused_2322_);
v_unused_2323_ = lean_ctor_get(v_l_2260_, 1);
lean_dec(v_unused_2323_);
v_unused_2324_ = lean_ctor_get(v_l_2260_, 0);
lean_dec(v_unused_2324_);
v___x_2293_ = v_l_2260_;
v_isShared_2294_ = v_isSharedCheck_2319_;
goto v_resetjp_2292_;
}
else
{
lean_dec(v_l_2260_);
v___x_2293_ = lean_box(0);
v_isShared_2294_ = v_isSharedCheck_2319_;
goto v_resetjp_2292_;
}
v_resetjp_2292_:
{
lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2309_; 
v___x_2295_ = lean_nat_add(v___x_2262_, v_size_2271_);
v___x_2296_ = lean_nat_add(v___x_2295_, v_size_2257_);
lean_dec(v_size_2257_);
if (!lean_is_scalar(v_l_2286_))
{
lean_object* v_size_2317_; 
v_size_2317_ = lean_ctor_get(v_l_2286_, 0);
lean_inc(v_size_2317_);
v___y_2309_ = v_size_2317_;
goto v___jp_2308_;
}
else
{
lean_object* v___x_2318_; 
v___x_2318_ = lean_unsigned_to_nat(0u);
v___y_2309_ = v___x_2318_;
goto v___jp_2308_;
}
v___jp_2297_:
{
lean_object* v___x_2301_; lean_object* v___x_2303_; 
v___x_2301_ = lean_nat_add(v___y_2299_, v___y_2300_);
lean_dec(v___y_2300_);
lean_dec(v___y_2299_);
if (v_isShared_2294_ == 0)
{
lean_ctor_set(v___x_2293_, 4, v_r_2261_);
lean_ctor_set(v___x_2293_, 3, v_r_2287_);
lean_ctor_set(v___x_2293_, 2, v_v_2259_);
lean_ctor_set(v___x_2293_, 1, v_k_2258_);
lean_ctor_set(v___x_2293_, 0, v___x_2301_);
v___x_2303_ = v___x_2293_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2307_; 
v_reuseFailAlloc_2307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2307_, 0, v___x_2301_);
lean_ctor_set(v_reuseFailAlloc_2307_, 1, v_k_2258_);
lean_ctor_set(v_reuseFailAlloc_2307_, 2, v_v_2259_);
lean_ctor_set(v_reuseFailAlloc_2307_, 3, v_r_2287_);
lean_ctor_set(v_reuseFailAlloc_2307_, 4, v_r_2261_);
v___x_2303_ = v_reuseFailAlloc_2307_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
lean_object* v___x_2305_; 
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 4, v___x_2303_);
lean_ctor_set(v___x_2281_, 3, v___y_2298_);
lean_ctor_set(v___x_2281_, 2, v_v_2285_);
lean_ctor_set(v___x_2281_, 1, v_k_2284_);
lean_ctor_set(v___x_2281_, 0, v___x_2296_);
v___x_2305_ = v___x_2281_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v___x_2296_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v_k_2284_);
lean_ctor_set(v_reuseFailAlloc_2306_, 2, v_v_2285_);
lean_ctor_set(v_reuseFailAlloc_2306_, 3, v___y_2298_);
lean_ctor_set(v_reuseFailAlloc_2306_, 4, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
return v___x_2305_;
}
}
}
v___jp_2308_:
{
lean_object* v___x_2310_; lean_object* v___x_2312_; 
v___x_2310_ = lean_nat_add(v___x_2295_, v___y_2309_);
lean_dec(v___y_2309_);
lean_dec(v___x_2295_);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 4, v_l_2286_);
lean_ctor_set(v___x_2265_, 3, v_tree_2268_);
lean_ctor_set(v___x_2265_, 2, v_v_2270_);
lean_ctor_set(v___x_2265_, 1, v_k_2269_);
lean_ctor_set(v___x_2265_, 0, v___x_2310_);
v___x_2312_ = v___x_2265_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2316_; 
v_reuseFailAlloc_2316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2316_, 0, v___x_2310_);
lean_ctor_set(v_reuseFailAlloc_2316_, 1, v_k_2269_);
lean_ctor_set(v_reuseFailAlloc_2316_, 2, v_v_2270_);
lean_ctor_set(v_reuseFailAlloc_2316_, 3, v_tree_2268_);
lean_ctor_set(v_reuseFailAlloc_2316_, 4, v_l_2286_);
v___x_2312_ = v_reuseFailAlloc_2316_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
lean_object* v___x_2313_; 
v___x_2313_ = lean_nat_add(v___x_2262_, v_size_2288_);
if (!lean_is_scalar(v_r_2287_))
{
lean_object* v_size_2314_; 
v_size_2314_ = lean_ctor_get(v_r_2287_, 0);
lean_inc(v_size_2314_);
v___y_2298_ = v___x_2312_;
v___y_2299_ = v___x_2313_;
v___y_2300_ = v_size_2314_;
goto v___jp_2297_;
}
else
{
lean_object* v___x_2315_; 
v___x_2315_ = lean_unsigned_to_nat(0u);
v___y_2298_ = v___x_2312_;
v___y_2299_ = v___x_2313_;
v___y_2300_ = v___x_2315_;
goto v___jp_2297_;
}
}
}
}
}
else
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2329_; 
v___x_2325_ = lean_nat_add(v___x_2262_, v_size_2271_);
v___x_2326_ = lean_nat_add(v___x_2325_, v_size_2257_);
lean_dec(v_size_2257_);
v___x_2327_ = lean_nat_add(v___x_2325_, v_size_2283_);
lean_dec(v___x_2325_);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 4, v_l_2260_);
lean_ctor_set(v___x_2281_, 3, v_tree_2268_);
lean_ctor_set(v___x_2281_, 2, v_v_2270_);
lean_ctor_set(v___x_2281_, 1, v_k_2269_);
lean_ctor_set(v___x_2281_, 0, v___x_2327_);
v___x_2329_ = v___x_2281_;
goto v_reusejp_2328_;
}
else
{
lean_object* v_reuseFailAlloc_2333_; 
v_reuseFailAlloc_2333_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2333_, 0, v___x_2327_);
lean_ctor_set(v_reuseFailAlloc_2333_, 1, v_k_2269_);
lean_ctor_set(v_reuseFailAlloc_2333_, 2, v_v_2270_);
lean_ctor_set(v_reuseFailAlloc_2333_, 3, v_tree_2268_);
lean_ctor_set(v_reuseFailAlloc_2333_, 4, v_l_2260_);
v___x_2329_ = v_reuseFailAlloc_2333_;
goto v_reusejp_2328_;
}
v_reusejp_2328_:
{
lean_object* v___x_2331_; 
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 4, v_r_2261_);
lean_ctor_set(v___x_2265_, 3, v___x_2329_);
lean_ctor_set(v___x_2265_, 2, v_v_2259_);
lean_ctor_set(v___x_2265_, 1, v_k_2258_);
lean_ctor_set(v___x_2265_, 0, v___x_2326_);
v___x_2331_ = v___x_2265_;
goto v_reusejp_2330_;
}
else
{
lean_object* v_reuseFailAlloc_2332_; 
v_reuseFailAlloc_2332_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2332_, 0, v___x_2326_);
lean_ctor_set(v_reuseFailAlloc_2332_, 1, v_k_2258_);
lean_ctor_set(v_reuseFailAlloc_2332_, 2, v_v_2259_);
lean_ctor_set(v_reuseFailAlloc_2332_, 3, v___x_2329_);
lean_ctor_set(v_reuseFailAlloc_2332_, 4, v_r_2261_);
v___x_2331_ = v_reuseFailAlloc_2332_;
goto v_reusejp_2330_;
}
v_reusejp_2330_:
{
return v___x_2331_;
}
}
}
}
}
}
else
{
lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2393_; 
lean_inc(v_r_2261_);
lean_inc(v_v_2259_);
lean_inc(v_k_2258_);
lean_inc(v_size_2257_);
v_isSharedCheck_2393_ = !lean_is_exclusive(v_r_2082_);
if (v_isSharedCheck_2393_ == 0)
{
lean_object* v_unused_2394_; lean_object* v_unused_2395_; lean_object* v_unused_2396_; lean_object* v_unused_2397_; lean_object* v_unused_2398_; 
v_unused_2394_ = lean_ctor_get(v_r_2082_, 4);
lean_dec(v_unused_2394_);
v_unused_2395_ = lean_ctor_get(v_r_2082_, 3);
lean_dec(v_unused_2395_);
v_unused_2396_ = lean_ctor_get(v_r_2082_, 2);
lean_dec(v_unused_2396_);
v_unused_2397_ = lean_ctor_get(v_r_2082_, 1);
lean_dec(v_unused_2397_);
v_unused_2398_ = lean_ctor_get(v_r_2082_, 0);
lean_dec(v_unused_2398_);
v___x_2341_ = v_r_2082_;
v_isShared_2342_ = v_isSharedCheck_2393_;
goto v_resetjp_2340_;
}
else
{
lean_dec(v_r_2082_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2393_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
if (!lean_is_scalar(v_l_2260_))
{
if (!lean_is_scalar(v_r_2261_))
{
lean_object* v_k_2343_; lean_object* v_v_2344_; lean_object* v_size_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2349_; 
lean_inc(v_tree_2268_);
v_k_2343_ = lean_ctor_get(v___x_2267_, 0);
lean_inc(v_k_2343_);
v_v_2344_ = lean_ctor_get(v___x_2267_, 1);
lean_inc(v_v_2344_);
lean_dec_ref(v___x_2267_);
v_size_2345_ = lean_ctor_get(v_l_2260_, 0);
v___x_2346_ = lean_nat_add(v___x_2262_, v_size_2257_);
lean_dec(v_size_2257_);
v___x_2347_ = lean_nat_add(v___x_2262_, v_size_2345_);
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 4, v_l_2260_);
lean_ctor_set(v___x_2341_, 3, v_tree_2268_);
lean_ctor_set(v___x_2341_, 2, v_v_2344_);
lean_ctor_set(v___x_2341_, 1, v_k_2343_);
lean_ctor_set(v___x_2341_, 0, v___x_2347_);
v___x_2349_ = v___x_2341_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v___x_2347_);
lean_ctor_set(v_reuseFailAlloc_2353_, 1, v_k_2343_);
lean_ctor_set(v_reuseFailAlloc_2353_, 2, v_v_2344_);
lean_ctor_set(v_reuseFailAlloc_2353_, 3, v_tree_2268_);
lean_ctor_set(v_reuseFailAlloc_2353_, 4, v_l_2260_);
v___x_2349_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
lean_object* v___x_2351_; 
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 4, v_r_2261_);
lean_ctor_set(v___x_2265_, 3, v___x_2349_);
lean_ctor_set(v___x_2265_, 2, v_v_2259_);
lean_ctor_set(v___x_2265_, 1, v_k_2258_);
lean_ctor_set(v___x_2265_, 0, v___x_2346_);
v___x_2351_ = v___x_2265_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v___x_2346_);
lean_ctor_set(v_reuseFailAlloc_2352_, 1, v_k_2258_);
lean_ctor_set(v_reuseFailAlloc_2352_, 2, v_v_2259_);
lean_ctor_set(v_reuseFailAlloc_2352_, 3, v___x_2349_);
lean_ctor_set(v_reuseFailAlloc_2352_, 4, v_r_2261_);
v___x_2351_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
return v___x_2351_;
}
}
}
else
{
lean_object* v_k_2354_; lean_object* v_v_2355_; lean_object* v_k_2356_; lean_object* v_v_2357_; lean_object* v___x_2359_; uint8_t v_isShared_2360_; uint8_t v_isSharedCheck_2371_; 
lean_dec(v_size_2257_);
v_k_2354_ = lean_ctor_get(v___x_2267_, 0);
lean_inc(v_k_2354_);
v_v_2355_ = lean_ctor_get(v___x_2267_, 1);
lean_inc(v_v_2355_);
lean_dec_ref(v___x_2267_);
v_k_2356_ = lean_ctor_get(v_l_2260_, 1);
v_v_2357_ = lean_ctor_get(v_l_2260_, 2);
v_isSharedCheck_2371_ = !lean_is_exclusive(v_l_2260_);
if (v_isSharedCheck_2371_ == 0)
{
lean_object* v_unused_2372_; lean_object* v_unused_2373_; lean_object* v_unused_2374_; 
v_unused_2372_ = lean_ctor_get(v_l_2260_, 4);
lean_dec(v_unused_2372_);
v_unused_2373_ = lean_ctor_get(v_l_2260_, 3);
lean_dec(v_unused_2373_);
v_unused_2374_ = lean_ctor_get(v_l_2260_, 0);
lean_dec(v_unused_2374_);
v___x_2359_ = v_l_2260_;
v_isShared_2360_ = v_isSharedCheck_2371_;
goto v_resetjp_2358_;
}
else
{
lean_inc(v_v_2357_);
lean_inc(v_k_2356_);
lean_dec(v_l_2260_);
v___x_2359_ = lean_box(0);
v_isShared_2360_ = v_isSharedCheck_2371_;
goto v_resetjp_2358_;
}
v_resetjp_2358_:
{
lean_object* v___x_2361_; lean_object* v___x_2363_; 
v___x_2361_ = lean_unsigned_to_nat(3u);
if (v_isShared_2360_ == 0)
{
lean_ctor_set(v___x_2359_, 4, v_r_2261_);
lean_ctor_set(v___x_2359_, 3, v_r_2261_);
lean_ctor_set(v___x_2359_, 2, v_v_2355_);
lean_ctor_set(v___x_2359_, 1, v_k_2354_);
lean_ctor_set(v___x_2359_, 0, v___x_2262_);
v___x_2363_ = v___x_2359_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v___x_2262_);
lean_ctor_set(v_reuseFailAlloc_2370_, 1, v_k_2354_);
lean_ctor_set(v_reuseFailAlloc_2370_, 2, v_v_2355_);
lean_ctor_set(v_reuseFailAlloc_2370_, 3, v_r_2261_);
lean_ctor_set(v_reuseFailAlloc_2370_, 4, v_r_2261_);
v___x_2363_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
lean_object* v___x_2365_; 
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 3, v_r_2261_);
lean_ctor_set(v___x_2341_, 0, v___x_2262_);
v___x_2365_ = v___x_2341_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v___x_2262_);
lean_ctor_set(v_reuseFailAlloc_2369_, 1, v_k_2258_);
lean_ctor_set(v_reuseFailAlloc_2369_, 2, v_v_2259_);
lean_ctor_set(v_reuseFailAlloc_2369_, 3, v_r_2261_);
lean_ctor_set(v_reuseFailAlloc_2369_, 4, v_r_2261_);
v___x_2365_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
lean_object* v___x_2367_; 
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 4, v___x_2365_);
lean_ctor_set(v___x_2265_, 3, v___x_2363_);
lean_ctor_set(v___x_2265_, 2, v_v_2357_);
lean_ctor_set(v___x_2265_, 1, v_k_2356_);
lean_ctor_set(v___x_2265_, 0, v___x_2361_);
v___x_2367_ = v___x_2265_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v___x_2361_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v_k_2356_);
lean_ctor_set(v_reuseFailAlloc_2368_, 2, v_v_2357_);
lean_ctor_set(v_reuseFailAlloc_2368_, 3, v___x_2363_);
lean_ctor_set(v_reuseFailAlloc_2368_, 4, v___x_2365_);
v___x_2367_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
return v___x_2367_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2261_))
{
lean_object* v_k_2375_; lean_object* v_v_2376_; lean_object* v___x_2377_; lean_object* v___x_2379_; 
lean_dec(v_size_2257_);
v_k_2375_ = lean_ctor_get(v___x_2267_, 0);
lean_inc(v_k_2375_);
v_v_2376_ = lean_ctor_get(v___x_2267_, 1);
lean_inc(v_v_2376_);
lean_dec_ref(v___x_2267_);
v___x_2377_ = lean_unsigned_to_nat(3u);
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 4, v_l_2260_);
lean_ctor_set(v___x_2341_, 2, v_v_2376_);
lean_ctor_set(v___x_2341_, 1, v_k_2375_);
lean_ctor_set(v___x_2341_, 0, v___x_2262_);
v___x_2379_ = v___x_2341_;
goto v_reusejp_2378_;
}
else
{
lean_object* v_reuseFailAlloc_2383_; 
v_reuseFailAlloc_2383_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2383_, 0, v___x_2262_);
lean_ctor_set(v_reuseFailAlloc_2383_, 1, v_k_2375_);
lean_ctor_set(v_reuseFailAlloc_2383_, 2, v_v_2376_);
lean_ctor_set(v_reuseFailAlloc_2383_, 3, v_l_2260_);
lean_ctor_set(v_reuseFailAlloc_2383_, 4, v_l_2260_);
v___x_2379_ = v_reuseFailAlloc_2383_;
goto v_reusejp_2378_;
}
v_reusejp_2378_:
{
lean_object* v___x_2381_; 
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 4, v_r_2261_);
lean_ctor_set(v___x_2265_, 3, v___x_2379_);
lean_ctor_set(v___x_2265_, 2, v_v_2259_);
lean_ctor_set(v___x_2265_, 1, v_k_2258_);
lean_ctor_set(v___x_2265_, 0, v___x_2377_);
v___x_2381_ = v___x_2265_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v___x_2377_);
lean_ctor_set(v_reuseFailAlloc_2382_, 1, v_k_2258_);
lean_ctor_set(v_reuseFailAlloc_2382_, 2, v_v_2259_);
lean_ctor_set(v_reuseFailAlloc_2382_, 3, v___x_2379_);
lean_ctor_set(v_reuseFailAlloc_2382_, 4, v_r_2261_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
}
else
{
lean_object* v_k_2384_; lean_object* v_v_2385_; lean_object* v___x_2387_; 
v_k_2384_ = lean_ctor_get(v___x_2267_, 0);
lean_inc(v_k_2384_);
v_v_2385_ = lean_ctor_get(v___x_2267_, 1);
lean_inc(v_v_2385_);
lean_dec_ref(v___x_2267_);
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 3, v_r_2261_);
v___x_2387_ = v___x_2341_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v_size_2257_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v_k_2258_);
lean_ctor_set(v_reuseFailAlloc_2392_, 2, v_v_2259_);
lean_ctor_set(v_reuseFailAlloc_2392_, 3, v_r_2261_);
lean_ctor_set(v_reuseFailAlloc_2392_, 4, v_r_2261_);
v___x_2387_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
lean_object* v___x_2388_; lean_object* v___x_2390_; 
v___x_2388_ = lean_unsigned_to_nat(2u);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 4, v___x_2387_);
lean_ctor_set(v___x_2265_, 3, v_r_2261_);
lean_ctor_set(v___x_2265_, 2, v_v_2385_);
lean_ctor_set(v___x_2265_, 1, v_k_2384_);
lean_ctor_set(v___x_2265_, 0, v___x_2388_);
v___x_2390_ = v___x_2265_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v___x_2388_);
lean_ctor_set(v_reuseFailAlloc_2391_, 1, v_k_2384_);
lean_ctor_set(v_reuseFailAlloc_2391_, 2, v_v_2385_);
lean_ctor_set(v_reuseFailAlloc_2391_, 3, v_r_2261_);
lean_ctor_set(v_reuseFailAlloc_2391_, 4, v___x_2387_);
v___x_2390_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
return v___x_2390_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_2406_; uint8_t v_isShared_2407_; uint8_t v_isSharedCheck_2557_; 
lean_inc(v_r_2261_);
lean_inc(v_v_2259_);
lean_inc(v_k_2258_);
v_isSharedCheck_2557_ = !lean_is_exclusive(v_r_2082_);
if (v_isSharedCheck_2557_ == 0)
{
lean_object* v_unused_2558_; lean_object* v_unused_2559_; lean_object* v_unused_2560_; lean_object* v_unused_2561_; lean_object* v_unused_2562_; 
v_unused_2558_ = lean_ctor_get(v_r_2082_, 4);
lean_dec(v_unused_2558_);
v_unused_2559_ = lean_ctor_get(v_r_2082_, 3);
lean_dec(v_unused_2559_);
v_unused_2560_ = lean_ctor_get(v_r_2082_, 2);
lean_dec(v_unused_2560_);
v_unused_2561_ = lean_ctor_get(v_r_2082_, 1);
lean_dec(v_unused_2561_);
v_unused_2562_ = lean_ctor_get(v_r_2082_, 0);
lean_dec(v_unused_2562_);
v___x_2406_ = v_r_2082_;
v_isShared_2407_ = v_isSharedCheck_2557_;
goto v_resetjp_2405_;
}
else
{
lean_dec(v_r_2082_);
v___x_2406_ = lean_box(0);
v_isShared_2407_ = v_isSharedCheck_2557_;
goto v_resetjp_2405_;
}
v_resetjp_2405_:
{
lean_object* v___x_2408_; lean_object* v_tree_2409_; 
v___x_2408_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2258_, v_v_2259_, v_l_2260_, v_r_2261_);
v_tree_2409_ = lean_ctor_get(v___x_2408_, 2);
lean_inc(v_tree_2409_);
if (!lean_is_scalar(v_tree_2409_))
{
lean_object* v_k_2410_; lean_object* v_v_2411_; lean_object* v_size_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; uint8_t v___x_2415_; 
v_k_2410_ = lean_ctor_get(v___x_2408_, 0);
lean_inc(v_k_2410_);
v_v_2411_ = lean_ctor_get(v___x_2408_, 1);
lean_inc(v_v_2411_);
lean_dec_ref(v___x_2408_);
v_size_2412_ = lean_ctor_get(v_tree_2409_, 0);
v___x_2413_ = lean_unsigned_to_nat(3u);
v___x_2414_ = lean_nat_mul(v___x_2413_, v_size_2412_);
v___x_2415_ = lean_nat_dec_lt(v___x_2414_, v_size_2252_);
lean_dec(v___x_2414_);
if (v___x_2415_ == 0)
{
lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2419_; 
lean_dec(v_r_2256_);
v___x_2416_ = lean_nat_add(v___x_2262_, v_size_2252_);
v___x_2417_ = lean_nat_add(v___x_2416_, v_size_2412_);
lean_dec(v___x_2416_);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 4, v_tree_2409_);
lean_ctor_set(v___x_2406_, 3, v_l_2081_);
lean_ctor_set(v___x_2406_, 2, v_v_2411_);
lean_ctor_set(v___x_2406_, 1, v_k_2410_);
lean_ctor_set(v___x_2406_, 0, v___x_2417_);
v___x_2419_ = v___x_2406_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v___x_2417_);
lean_ctor_set(v_reuseFailAlloc_2420_, 1, v_k_2410_);
lean_ctor_set(v_reuseFailAlloc_2420_, 2, v_v_2411_);
lean_ctor_set(v_reuseFailAlloc_2420_, 3, v_l_2081_);
lean_ctor_set(v_reuseFailAlloc_2420_, 4, v_tree_2409_);
v___x_2419_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
return v___x_2419_;
}
}
else
{
lean_object* v___x_2422_; uint8_t v_isShared_2423_; uint8_t v_isSharedCheck_2486_; 
lean_inc(v_l_2255_);
lean_inc(v_v_2254_);
lean_inc(v_k_2253_);
lean_inc(v_size_2252_);
v_isSharedCheck_2486_ = !lean_is_exclusive(v_l_2081_);
if (v_isSharedCheck_2486_ == 0)
{
lean_object* v_unused_2487_; lean_object* v_unused_2488_; lean_object* v_unused_2489_; lean_object* v_unused_2490_; lean_object* v_unused_2491_; 
v_unused_2487_ = lean_ctor_get(v_l_2081_, 4);
lean_dec(v_unused_2487_);
v_unused_2488_ = lean_ctor_get(v_l_2081_, 3);
lean_dec(v_unused_2488_);
v_unused_2489_ = lean_ctor_get(v_l_2081_, 2);
lean_dec(v_unused_2489_);
v_unused_2490_ = lean_ctor_get(v_l_2081_, 1);
lean_dec(v_unused_2490_);
v_unused_2491_ = lean_ctor_get(v_l_2081_, 0);
lean_dec(v_unused_2491_);
v___x_2422_ = v_l_2081_;
v_isShared_2423_ = v_isSharedCheck_2486_;
goto v_resetjp_2421_;
}
else
{
lean_dec(v_l_2081_);
v___x_2422_ = lean_box(0);
v_isShared_2423_ = v_isSharedCheck_2486_;
goto v_resetjp_2421_;
}
v_resetjp_2421_:
{
lean_object* v_size_2424_; lean_object* v_size_2425_; lean_object* v_k_2426_; lean_object* v_v_2427_; lean_object* v_l_2428_; lean_object* v_r_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; uint8_t v___x_2432_; 
v_size_2424_ = lean_ctor_get(v_l_2255_, 0);
v_size_2425_ = lean_ctor_get(v_r_2256_, 0);
v_k_2426_ = lean_ctor_get(v_r_2256_, 1);
v_v_2427_ = lean_ctor_get(v_r_2256_, 2);
v_l_2428_ = lean_ctor_get(v_r_2256_, 3);
v_r_2429_ = lean_ctor_get(v_r_2256_, 4);
v___x_2430_ = lean_unsigned_to_nat(2u);
v___x_2431_ = lean_nat_mul(v___x_2430_, v_size_2424_);
v___x_2432_ = lean_nat_dec_lt(v_size_2425_, v___x_2431_);
lean_dec(v___x_2431_);
if (v___x_2432_ == 0)
{
lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2470_; 
lean_inc(v_r_2429_);
lean_inc(v_l_2428_);
lean_inc(v_v_2427_);
lean_inc(v_k_2426_);
lean_del_object(v___x_2422_);
v_isSharedCheck_2470_ = !lean_is_exclusive(v_r_2256_);
if (v_isSharedCheck_2470_ == 0)
{
lean_object* v_unused_2471_; lean_object* v_unused_2472_; lean_object* v_unused_2473_; lean_object* v_unused_2474_; lean_object* v_unused_2475_; 
v_unused_2471_ = lean_ctor_get(v_r_2256_, 4);
lean_dec(v_unused_2471_);
v_unused_2472_ = lean_ctor_get(v_r_2256_, 3);
lean_dec(v_unused_2472_);
v_unused_2473_ = lean_ctor_get(v_r_2256_, 2);
lean_dec(v_unused_2473_);
v_unused_2474_ = lean_ctor_get(v_r_2256_, 1);
lean_dec(v_unused_2474_);
v_unused_2475_ = lean_ctor_get(v_r_2256_, 0);
lean_dec(v_unused_2475_);
v___x_2434_ = v_r_2256_;
v_isShared_2435_ = v_isSharedCheck_2470_;
goto v_resetjp_2433_;
}
else
{
lean_dec(v_r_2256_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2470_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___y_2439_; lean_object* v___y_2440_; lean_object* v___y_2441_; lean_object* v___x_2458_; lean_object* v___y_2460_; 
v___x_2436_ = lean_nat_add(v___x_2262_, v_size_2252_);
lean_dec(v_size_2252_);
v___x_2437_ = lean_nat_add(v___x_2436_, v_size_2412_);
lean_dec(v___x_2436_);
v___x_2458_ = lean_nat_add(v___x_2262_, v_size_2424_);
if (!lean_is_scalar(v_l_2428_))
{
lean_object* v_size_2468_; 
v_size_2468_ = lean_ctor_get(v_l_2428_, 0);
lean_inc(v_size_2468_);
v___y_2460_ = v_size_2468_;
goto v___jp_2459_;
}
else
{
lean_object* v___x_2469_; 
v___x_2469_ = lean_unsigned_to_nat(0u);
v___y_2460_ = v___x_2469_;
goto v___jp_2459_;
}
v___jp_2438_:
{
lean_object* v___x_2442_; lean_object* v___x_2444_; 
v___x_2442_ = lean_nat_add(v___y_2439_, v___y_2441_);
lean_dec(v___y_2441_);
lean_dec(v___y_2439_);
lean_inc_ref(v_tree_2409_);
if (v_isShared_2435_ == 0)
{
lean_ctor_set(v___x_2434_, 4, v_tree_2409_);
lean_ctor_set(v___x_2434_, 3, v_r_2429_);
lean_ctor_set(v___x_2434_, 2, v_v_2411_);
lean_ctor_set(v___x_2434_, 1, v_k_2410_);
lean_ctor_set(v___x_2434_, 0, v___x_2442_);
v___x_2444_ = v___x_2434_;
goto v_reusejp_2443_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v___x_2442_);
lean_ctor_set(v_reuseFailAlloc_2457_, 1, v_k_2410_);
lean_ctor_set(v_reuseFailAlloc_2457_, 2, v_v_2411_);
lean_ctor_set(v_reuseFailAlloc_2457_, 3, v_r_2429_);
lean_ctor_set(v_reuseFailAlloc_2457_, 4, v_tree_2409_);
v___x_2444_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2443_;
}
v_reusejp_2443_:
{
lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2451_; 
v_isSharedCheck_2451_ = !lean_is_exclusive(v_tree_2409_);
if (v_isSharedCheck_2451_ == 0)
{
lean_object* v_unused_2452_; lean_object* v_unused_2453_; lean_object* v_unused_2454_; lean_object* v_unused_2455_; lean_object* v_unused_2456_; 
v_unused_2452_ = lean_ctor_get(v_tree_2409_, 4);
lean_dec(v_unused_2452_);
v_unused_2453_ = lean_ctor_get(v_tree_2409_, 3);
lean_dec(v_unused_2453_);
v_unused_2454_ = lean_ctor_get(v_tree_2409_, 2);
lean_dec(v_unused_2454_);
v_unused_2455_ = lean_ctor_get(v_tree_2409_, 1);
lean_dec(v_unused_2455_);
v_unused_2456_ = lean_ctor_get(v_tree_2409_, 0);
lean_dec(v_unused_2456_);
v___x_2446_ = v_tree_2409_;
v_isShared_2447_ = v_isSharedCheck_2451_;
goto v_resetjp_2445_;
}
else
{
lean_dec(v_tree_2409_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2451_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v___x_2449_; 
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 4, v___x_2444_);
lean_ctor_set(v___x_2446_, 3, v___y_2440_);
lean_ctor_set(v___x_2446_, 2, v_v_2427_);
lean_ctor_set(v___x_2446_, 1, v_k_2426_);
lean_ctor_set(v___x_2446_, 0, v___x_2437_);
v___x_2449_ = v___x_2446_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v___x_2437_);
lean_ctor_set(v_reuseFailAlloc_2450_, 1, v_k_2426_);
lean_ctor_set(v_reuseFailAlloc_2450_, 2, v_v_2427_);
lean_ctor_set(v_reuseFailAlloc_2450_, 3, v___y_2440_);
lean_ctor_set(v_reuseFailAlloc_2450_, 4, v___x_2444_);
v___x_2449_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
return v___x_2449_;
}
}
}
}
v___jp_2459_:
{
lean_object* v___x_2461_; lean_object* v___x_2463_; 
v___x_2461_ = lean_nat_add(v___x_2458_, v___y_2460_);
lean_dec(v___y_2460_);
lean_dec(v___x_2458_);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 4, v_l_2428_);
lean_ctor_set(v___x_2406_, 3, v_l_2255_);
lean_ctor_set(v___x_2406_, 2, v_v_2254_);
lean_ctor_set(v___x_2406_, 1, v_k_2253_);
lean_ctor_set(v___x_2406_, 0, v___x_2461_);
v___x_2463_ = v___x_2406_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v___x_2461_);
lean_ctor_set(v_reuseFailAlloc_2467_, 1, v_k_2253_);
lean_ctor_set(v_reuseFailAlloc_2467_, 2, v_v_2254_);
lean_ctor_set(v_reuseFailAlloc_2467_, 3, v_l_2255_);
lean_ctor_set(v_reuseFailAlloc_2467_, 4, v_l_2428_);
v___x_2463_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
lean_object* v___x_2464_; 
v___x_2464_ = lean_nat_add(v___x_2262_, v_size_2412_);
if (!lean_is_scalar(v_r_2429_))
{
lean_object* v_size_2465_; 
v_size_2465_ = lean_ctor_get(v_r_2429_, 0);
lean_inc(v_size_2465_);
v___y_2439_ = v___x_2464_;
v___y_2440_ = v___x_2463_;
v___y_2441_ = v_size_2465_;
goto v___jp_2438_;
}
else
{
lean_object* v___x_2466_; 
v___x_2466_ = lean_unsigned_to_nat(0u);
v___y_2439_ = v___x_2464_;
v___y_2440_ = v___x_2463_;
v___y_2441_ = v___x_2466_;
goto v___jp_2438_;
}
}
}
}
}
else
{
lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2481_; 
v___x_2476_ = lean_nat_add(v___x_2262_, v_size_2252_);
lean_dec(v_size_2252_);
v___x_2477_ = lean_nat_add(v___x_2476_, v_size_2412_);
lean_dec(v___x_2476_);
v___x_2478_ = lean_nat_add(v___x_2262_, v_size_2412_);
v___x_2479_ = lean_nat_add(v___x_2478_, v_size_2425_);
lean_dec(v___x_2478_);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 4, v_tree_2409_);
lean_ctor_set(v___x_2406_, 3, v_r_2256_);
lean_ctor_set(v___x_2406_, 2, v_v_2411_);
lean_ctor_set(v___x_2406_, 1, v_k_2410_);
lean_ctor_set(v___x_2406_, 0, v___x_2479_);
v___x_2481_ = v___x_2406_;
goto v_reusejp_2480_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v___x_2479_);
lean_ctor_set(v_reuseFailAlloc_2485_, 1, v_k_2410_);
lean_ctor_set(v_reuseFailAlloc_2485_, 2, v_v_2411_);
lean_ctor_set(v_reuseFailAlloc_2485_, 3, v_r_2256_);
lean_ctor_set(v_reuseFailAlloc_2485_, 4, v_tree_2409_);
v___x_2481_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2480_;
}
v_reusejp_2480_:
{
lean_object* v___x_2483_; 
if (v_isShared_2423_ == 0)
{
lean_ctor_set(v___x_2422_, 4, v___x_2481_);
lean_ctor_set(v___x_2422_, 0, v___x_2477_);
v___x_2483_ = v___x_2422_;
goto v_reusejp_2482_;
}
else
{
lean_object* v_reuseFailAlloc_2484_; 
v_reuseFailAlloc_2484_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2484_, 0, v___x_2477_);
lean_ctor_set(v_reuseFailAlloc_2484_, 1, v_k_2253_);
lean_ctor_set(v_reuseFailAlloc_2484_, 2, v_v_2254_);
lean_ctor_set(v_reuseFailAlloc_2484_, 3, v_l_2255_);
lean_ctor_set(v_reuseFailAlloc_2484_, 4, v___x_2481_);
v___x_2483_ = v_reuseFailAlloc_2484_;
goto v_reusejp_2482_;
}
v_reusejp_2482_:
{
return v___x_2483_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_2255_))
{
lean_object* v___x_2493_; uint8_t v_isShared_2494_; uint8_t v_isSharedCheck_2515_; 
lean_inc_ref(v_l_2255_);
lean_inc(v_v_2254_);
lean_inc(v_k_2253_);
lean_inc(v_size_2252_);
v_isSharedCheck_2515_ = !lean_is_exclusive(v_l_2081_);
if (v_isSharedCheck_2515_ == 0)
{
lean_object* v_unused_2516_; lean_object* v_unused_2517_; lean_object* v_unused_2518_; lean_object* v_unused_2519_; lean_object* v_unused_2520_; 
v_unused_2516_ = lean_ctor_get(v_l_2081_, 4);
lean_dec(v_unused_2516_);
v_unused_2517_ = lean_ctor_get(v_l_2081_, 3);
lean_dec(v_unused_2517_);
v_unused_2518_ = lean_ctor_get(v_l_2081_, 2);
lean_dec(v_unused_2518_);
v_unused_2519_ = lean_ctor_get(v_l_2081_, 1);
lean_dec(v_unused_2519_);
v_unused_2520_ = lean_ctor_get(v_l_2081_, 0);
lean_dec(v_unused_2520_);
v___x_2493_ = v_l_2081_;
v_isShared_2494_ = v_isSharedCheck_2515_;
goto v_resetjp_2492_;
}
else
{
lean_dec(v_l_2081_);
v___x_2493_ = lean_box(0);
v_isShared_2494_ = v_isSharedCheck_2515_;
goto v_resetjp_2492_;
}
v_resetjp_2492_:
{
if (!lean_is_scalar(v_r_2256_))
{
lean_object* v_k_2495_; lean_object* v_v_2496_; lean_object* v_size_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2501_; 
v_k_2495_ = lean_ctor_get(v___x_2408_, 0);
lean_inc(v_k_2495_);
v_v_2496_ = lean_ctor_get(v___x_2408_, 1);
lean_inc(v_v_2496_);
lean_dec_ref(v___x_2408_);
v_size_2497_ = lean_ctor_get(v_r_2256_, 0);
v___x_2498_ = lean_nat_add(v___x_2262_, v_size_2252_);
lean_dec(v_size_2252_);
v___x_2499_ = lean_nat_add(v___x_2262_, v_size_2497_);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 4, v_tree_2409_);
lean_ctor_set(v___x_2406_, 3, v_r_2256_);
lean_ctor_set(v___x_2406_, 2, v_v_2496_);
lean_ctor_set(v___x_2406_, 1, v_k_2495_);
lean_ctor_set(v___x_2406_, 0, v___x_2499_);
v___x_2501_ = v___x_2406_;
goto v_reusejp_2500_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2499_);
lean_ctor_set(v_reuseFailAlloc_2505_, 1, v_k_2495_);
lean_ctor_set(v_reuseFailAlloc_2505_, 2, v_v_2496_);
lean_ctor_set(v_reuseFailAlloc_2505_, 3, v_r_2256_);
lean_ctor_set(v_reuseFailAlloc_2505_, 4, v_tree_2409_);
v___x_2501_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2500_;
}
v_reusejp_2500_:
{
lean_object* v___x_2503_; 
if (v_isShared_2494_ == 0)
{
lean_ctor_set(v___x_2493_, 4, v___x_2501_);
lean_ctor_set(v___x_2493_, 0, v___x_2498_);
v___x_2503_ = v___x_2493_;
goto v_reusejp_2502_;
}
else
{
lean_object* v_reuseFailAlloc_2504_; 
v_reuseFailAlloc_2504_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2504_, 0, v___x_2498_);
lean_ctor_set(v_reuseFailAlloc_2504_, 1, v_k_2253_);
lean_ctor_set(v_reuseFailAlloc_2504_, 2, v_v_2254_);
lean_ctor_set(v_reuseFailAlloc_2504_, 3, v_l_2255_);
lean_ctor_set(v_reuseFailAlloc_2504_, 4, v___x_2501_);
v___x_2503_ = v_reuseFailAlloc_2504_;
goto v_reusejp_2502_;
}
v_reusejp_2502_:
{
return v___x_2503_;
}
}
}
else
{
lean_object* v_k_2506_; lean_object* v_v_2507_; lean_object* v___x_2508_; lean_object* v___x_2510_; 
lean_dec(v_size_2252_);
v_k_2506_ = lean_ctor_get(v___x_2408_, 0);
lean_inc(v_k_2506_);
v_v_2507_ = lean_ctor_get(v___x_2408_, 1);
lean_inc(v_v_2507_);
lean_dec_ref(v___x_2408_);
v___x_2508_ = lean_unsigned_to_nat(3u);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 4, v_r_2256_);
lean_ctor_set(v___x_2406_, 3, v_r_2256_);
lean_ctor_set(v___x_2406_, 2, v_v_2507_);
lean_ctor_set(v___x_2406_, 1, v_k_2506_);
lean_ctor_set(v___x_2406_, 0, v___x_2262_);
v___x_2510_ = v___x_2406_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v___x_2262_);
lean_ctor_set(v_reuseFailAlloc_2514_, 1, v_k_2506_);
lean_ctor_set(v_reuseFailAlloc_2514_, 2, v_v_2507_);
lean_ctor_set(v_reuseFailAlloc_2514_, 3, v_r_2256_);
lean_ctor_set(v_reuseFailAlloc_2514_, 4, v_r_2256_);
v___x_2510_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
lean_object* v___x_2512_; 
if (v_isShared_2494_ == 0)
{
lean_ctor_set(v___x_2493_, 4, v___x_2510_);
lean_ctor_set(v___x_2493_, 0, v___x_2508_);
v___x_2512_ = v___x_2493_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v___x_2508_);
lean_ctor_set(v_reuseFailAlloc_2513_, 1, v_k_2253_);
lean_ctor_set(v_reuseFailAlloc_2513_, 2, v_v_2254_);
lean_ctor_set(v_reuseFailAlloc_2513_, 3, v_l_2255_);
lean_ctor_set(v_reuseFailAlloc_2513_, 4, v___x_2510_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
return v___x_2512_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2256_))
{
lean_object* v___x_2522_; uint8_t v_isShared_2523_; uint8_t v_isSharedCheck_2545_; 
lean_inc(v_l_2255_);
lean_inc(v_v_2254_);
lean_inc(v_k_2253_);
v_isSharedCheck_2545_ = !lean_is_exclusive(v_l_2081_);
if (v_isSharedCheck_2545_ == 0)
{
lean_object* v_unused_2546_; lean_object* v_unused_2547_; lean_object* v_unused_2548_; lean_object* v_unused_2549_; lean_object* v_unused_2550_; 
v_unused_2546_ = lean_ctor_get(v_l_2081_, 4);
lean_dec(v_unused_2546_);
v_unused_2547_ = lean_ctor_get(v_l_2081_, 3);
lean_dec(v_unused_2547_);
v_unused_2548_ = lean_ctor_get(v_l_2081_, 2);
lean_dec(v_unused_2548_);
v_unused_2549_ = lean_ctor_get(v_l_2081_, 1);
lean_dec(v_unused_2549_);
v_unused_2550_ = lean_ctor_get(v_l_2081_, 0);
lean_dec(v_unused_2550_);
v___x_2522_ = v_l_2081_;
v_isShared_2523_ = v_isSharedCheck_2545_;
goto v_resetjp_2521_;
}
else
{
lean_dec(v_l_2081_);
v___x_2522_ = lean_box(0);
v_isShared_2523_ = v_isSharedCheck_2545_;
goto v_resetjp_2521_;
}
v_resetjp_2521_:
{
lean_object* v_k_2524_; lean_object* v_v_2525_; lean_object* v_k_2526_; lean_object* v_v_2527_; lean_object* v___x_2529_; uint8_t v_isShared_2530_; uint8_t v_isSharedCheck_2541_; 
v_k_2524_ = lean_ctor_get(v___x_2408_, 0);
lean_inc(v_k_2524_);
v_v_2525_ = lean_ctor_get(v___x_2408_, 1);
lean_inc(v_v_2525_);
lean_dec_ref(v___x_2408_);
v_k_2526_ = lean_ctor_get(v_r_2256_, 1);
v_v_2527_ = lean_ctor_get(v_r_2256_, 2);
v_isSharedCheck_2541_ = !lean_is_exclusive(v_r_2256_);
if (v_isSharedCheck_2541_ == 0)
{
lean_object* v_unused_2542_; lean_object* v_unused_2543_; lean_object* v_unused_2544_; 
v_unused_2542_ = lean_ctor_get(v_r_2256_, 4);
lean_dec(v_unused_2542_);
v_unused_2543_ = lean_ctor_get(v_r_2256_, 3);
lean_dec(v_unused_2543_);
v_unused_2544_ = lean_ctor_get(v_r_2256_, 0);
lean_dec(v_unused_2544_);
v___x_2529_ = v_r_2256_;
v_isShared_2530_ = v_isSharedCheck_2541_;
goto v_resetjp_2528_;
}
else
{
lean_inc(v_v_2527_);
lean_inc(v_k_2526_);
lean_dec(v_r_2256_);
v___x_2529_ = lean_box(0);
v_isShared_2530_ = v_isSharedCheck_2541_;
goto v_resetjp_2528_;
}
v_resetjp_2528_:
{
lean_object* v___x_2531_; lean_object* v___x_2533_; 
v___x_2531_ = lean_unsigned_to_nat(3u);
if (v_isShared_2530_ == 0)
{
lean_ctor_set(v___x_2529_, 4, v_l_2255_);
lean_ctor_set(v___x_2529_, 3, v_l_2255_);
lean_ctor_set(v___x_2529_, 2, v_v_2254_);
lean_ctor_set(v___x_2529_, 1, v_k_2253_);
lean_ctor_set(v___x_2529_, 0, v___x_2262_);
v___x_2533_ = v___x_2529_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v___x_2262_);
lean_ctor_set(v_reuseFailAlloc_2540_, 1, v_k_2253_);
lean_ctor_set(v_reuseFailAlloc_2540_, 2, v_v_2254_);
lean_ctor_set(v_reuseFailAlloc_2540_, 3, v_l_2255_);
lean_ctor_set(v_reuseFailAlloc_2540_, 4, v_l_2255_);
v___x_2533_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
lean_object* v___x_2535_; 
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 4, v_l_2255_);
lean_ctor_set(v___x_2406_, 3, v_l_2255_);
lean_ctor_set(v___x_2406_, 2, v_v_2525_);
lean_ctor_set(v___x_2406_, 1, v_k_2524_);
lean_ctor_set(v___x_2406_, 0, v___x_2262_);
v___x_2535_ = v___x_2406_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v___x_2262_);
lean_ctor_set(v_reuseFailAlloc_2539_, 1, v_k_2524_);
lean_ctor_set(v_reuseFailAlloc_2539_, 2, v_v_2525_);
lean_ctor_set(v_reuseFailAlloc_2539_, 3, v_l_2255_);
lean_ctor_set(v_reuseFailAlloc_2539_, 4, v_l_2255_);
v___x_2535_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
lean_object* v___x_2537_; 
if (v_isShared_2523_ == 0)
{
lean_ctor_set(v___x_2522_, 4, v___x_2535_);
lean_ctor_set(v___x_2522_, 3, v___x_2533_);
lean_ctor_set(v___x_2522_, 2, v_v_2527_);
lean_ctor_set(v___x_2522_, 1, v_k_2526_);
lean_ctor_set(v___x_2522_, 0, v___x_2531_);
v___x_2537_ = v___x_2522_;
goto v_reusejp_2536_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v___x_2531_);
lean_ctor_set(v_reuseFailAlloc_2538_, 1, v_k_2526_);
lean_ctor_set(v_reuseFailAlloc_2538_, 2, v_v_2527_);
lean_ctor_set(v_reuseFailAlloc_2538_, 3, v___x_2533_);
lean_ctor_set(v_reuseFailAlloc_2538_, 4, v___x_2535_);
v___x_2537_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2536_;
}
v_reusejp_2536_:
{
return v___x_2537_;
}
}
}
}
}
}
else
{
lean_object* v_k_2551_; lean_object* v_v_2552_; lean_object* v___x_2553_; lean_object* v___x_2555_; 
v_k_2551_ = lean_ctor_get(v___x_2408_, 0);
lean_inc(v_k_2551_);
v_v_2552_ = lean_ctor_get(v___x_2408_, 1);
lean_inc(v_v_2552_);
lean_dec_ref(v___x_2408_);
v___x_2553_ = lean_unsigned_to_nat(2u);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 4, v_r_2256_);
lean_ctor_set(v___x_2406_, 3, v_l_2081_);
lean_ctor_set(v___x_2406_, 2, v_v_2552_);
lean_ctor_set(v___x_2406_, 1, v_k_2551_);
lean_ctor_set(v___x_2406_, 0, v___x_2553_);
v___x_2555_ = v___x_2406_;
goto v_reusejp_2554_;
}
else
{
lean_object* v_reuseFailAlloc_2556_; 
v_reuseFailAlloc_2556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2556_, 0, v___x_2553_);
lean_ctor_set(v_reuseFailAlloc_2556_, 1, v_k_2551_);
lean_ctor_set(v_reuseFailAlloc_2556_, 2, v_v_2552_);
lean_ctor_set(v_reuseFailAlloc_2556_, 3, v_l_2081_);
lean_ctor_set(v_reuseFailAlloc_2556_, 4, v_r_2256_);
v___x_2555_ = v_reuseFailAlloc_2556_;
goto v_reusejp_2554_;
}
v_reusejp_2554_:
{
return v___x_2555_;
}
}
}
}
}
}
}
else
{
return v_l_2081_;
}
}
else
{
return v_r_2082_;
}
}
}
else
{
lean_object* v_impl_2563_; lean_object* v___x_2564_; 
v_impl_2563_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_2077_, v_l_2081_);
v___x_2564_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2563_))
{
if (!lean_is_scalar(v_r_2082_))
{
lean_object* v_size_2565_; lean_object* v_size_2566_; lean_object* v_k_2567_; lean_object* v_v_2568_; lean_object* v_l_2569_; lean_object* v_r_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; uint8_t v___x_2573_; 
v_size_2565_ = lean_ctor_get(v_impl_2563_, 0);
v_size_2566_ = lean_ctor_get(v_r_2082_, 0);
v_k_2567_ = lean_ctor_get(v_r_2082_, 1);
v_v_2568_ = lean_ctor_get(v_r_2082_, 2);
v_l_2569_ = lean_ctor_get(v_r_2082_, 3);
lean_inc(v_l_2569_);
v_r_2570_ = lean_ctor_get(v_r_2082_, 4);
v___x_2571_ = lean_unsigned_to_nat(3u);
v___x_2572_ = lean_nat_mul(v___x_2571_, v_size_2565_);
v___x_2573_ = lean_nat_dec_lt(v___x_2572_, v_size_2566_);
lean_dec(v___x_2572_);
if (v___x_2573_ == 0)
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2577_; 
lean_dec(v_l_2569_);
v___x_2574_ = lean_nat_add(v___x_2564_, v_size_2565_);
v___x_2575_ = lean_nat_add(v___x_2574_, v_size_2566_);
lean_dec(v___x_2574_);
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 3, v_impl_2563_);
lean_ctor_set(v___x_2084_, 0, v___x_2575_);
v___x_2577_ = v___x_2084_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v___x_2575_);
lean_ctor_set(v_reuseFailAlloc_2578_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2578_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2578_, 3, v_impl_2563_);
lean_ctor_set(v_reuseFailAlloc_2578_, 4, v_r_2082_);
v___x_2577_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
return v___x_2577_;
}
}
else
{
lean_object* v___x_2580_; uint8_t v_isShared_2581_; uint8_t v_isSharedCheck_2642_; 
lean_inc(v_r_2570_);
lean_inc(v_v_2568_);
lean_inc(v_k_2567_);
lean_inc(v_size_2566_);
v_isSharedCheck_2642_ = !lean_is_exclusive(v_r_2082_);
if (v_isSharedCheck_2642_ == 0)
{
lean_object* v_unused_2643_; lean_object* v_unused_2644_; lean_object* v_unused_2645_; lean_object* v_unused_2646_; lean_object* v_unused_2647_; 
v_unused_2643_ = lean_ctor_get(v_r_2082_, 4);
lean_dec(v_unused_2643_);
v_unused_2644_ = lean_ctor_get(v_r_2082_, 3);
lean_dec(v_unused_2644_);
v_unused_2645_ = lean_ctor_get(v_r_2082_, 2);
lean_dec(v_unused_2645_);
v_unused_2646_ = lean_ctor_get(v_r_2082_, 1);
lean_dec(v_unused_2646_);
v_unused_2647_ = lean_ctor_get(v_r_2082_, 0);
lean_dec(v_unused_2647_);
v___x_2580_ = v_r_2082_;
v_isShared_2581_ = v_isSharedCheck_2642_;
goto v_resetjp_2579_;
}
else
{
lean_dec(v_r_2082_);
v___x_2580_ = lean_box(0);
v_isShared_2581_ = v_isSharedCheck_2642_;
goto v_resetjp_2579_;
}
v_resetjp_2579_:
{
lean_object* v_size_2582_; lean_object* v_k_2583_; lean_object* v_v_2584_; lean_object* v_l_2585_; lean_object* v_r_2586_; lean_object* v_size_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; uint8_t v___x_2590_; 
v_size_2582_ = lean_ctor_get(v_l_2569_, 0);
v_k_2583_ = lean_ctor_get(v_l_2569_, 1);
v_v_2584_ = lean_ctor_get(v_l_2569_, 2);
v_l_2585_ = lean_ctor_get(v_l_2569_, 3);
v_r_2586_ = lean_ctor_get(v_l_2569_, 4);
v_size_2587_ = lean_ctor_get(v_r_2570_, 0);
v___x_2588_ = lean_unsigned_to_nat(2u);
v___x_2589_ = lean_nat_mul(v___x_2588_, v_size_2587_);
v___x_2590_ = lean_nat_dec_lt(v_size_2582_, v___x_2589_);
lean_dec(v___x_2589_);
if (v___x_2590_ == 0)
{
lean_object* v___x_2592_; uint8_t v_isShared_2593_; uint8_t v_isSharedCheck_2618_; 
lean_inc(v_r_2586_);
lean_inc(v_l_2585_);
lean_inc(v_v_2584_);
lean_inc(v_k_2583_);
v_isSharedCheck_2618_ = !lean_is_exclusive(v_l_2569_);
if (v_isSharedCheck_2618_ == 0)
{
lean_object* v_unused_2619_; lean_object* v_unused_2620_; lean_object* v_unused_2621_; lean_object* v_unused_2622_; lean_object* v_unused_2623_; 
v_unused_2619_ = lean_ctor_get(v_l_2569_, 4);
lean_dec(v_unused_2619_);
v_unused_2620_ = lean_ctor_get(v_l_2569_, 3);
lean_dec(v_unused_2620_);
v_unused_2621_ = lean_ctor_get(v_l_2569_, 2);
lean_dec(v_unused_2621_);
v_unused_2622_ = lean_ctor_get(v_l_2569_, 1);
lean_dec(v_unused_2622_);
v_unused_2623_ = lean_ctor_get(v_l_2569_, 0);
lean_dec(v_unused_2623_);
v___x_2592_ = v_l_2569_;
v_isShared_2593_ = v_isSharedCheck_2618_;
goto v_resetjp_2591_;
}
else
{
lean_dec(v_l_2569_);
v___x_2592_ = lean_box(0);
v_isShared_2593_ = v_isSharedCheck_2618_;
goto v_resetjp_2591_;
}
v_resetjp_2591_:
{
lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2608_; 
v___x_2594_ = lean_nat_add(v___x_2564_, v_size_2565_);
v___x_2595_ = lean_nat_add(v___x_2594_, v_size_2566_);
lean_dec(v_size_2566_);
if (!lean_is_scalar(v_l_2585_))
{
lean_object* v_size_2616_; 
v_size_2616_ = lean_ctor_get(v_l_2585_, 0);
lean_inc(v_size_2616_);
v___y_2608_ = v_size_2616_;
goto v___jp_2607_;
}
else
{
lean_object* v___x_2617_; 
v___x_2617_ = lean_unsigned_to_nat(0u);
v___y_2608_ = v___x_2617_;
goto v___jp_2607_;
}
v___jp_2596_:
{
lean_object* v___x_2600_; lean_object* v___x_2602_; 
v___x_2600_ = lean_nat_add(v___y_2598_, v___y_2599_);
lean_dec(v___y_2599_);
lean_dec(v___y_2598_);
if (v_isShared_2593_ == 0)
{
lean_ctor_set(v___x_2592_, 4, v_r_2570_);
lean_ctor_set(v___x_2592_, 3, v_r_2586_);
lean_ctor_set(v___x_2592_, 2, v_v_2568_);
lean_ctor_set(v___x_2592_, 1, v_k_2567_);
lean_ctor_set(v___x_2592_, 0, v___x_2600_);
v___x_2602_ = v___x_2592_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2606_; 
v_reuseFailAlloc_2606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2606_, 0, v___x_2600_);
lean_ctor_set(v_reuseFailAlloc_2606_, 1, v_k_2567_);
lean_ctor_set(v_reuseFailAlloc_2606_, 2, v_v_2568_);
lean_ctor_set(v_reuseFailAlloc_2606_, 3, v_r_2586_);
lean_ctor_set(v_reuseFailAlloc_2606_, 4, v_r_2570_);
v___x_2602_ = v_reuseFailAlloc_2606_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
lean_object* v___x_2604_; 
if (v_isShared_2581_ == 0)
{
lean_ctor_set(v___x_2580_, 4, v___x_2602_);
lean_ctor_set(v___x_2580_, 3, v___y_2597_);
lean_ctor_set(v___x_2580_, 2, v_v_2584_);
lean_ctor_set(v___x_2580_, 1, v_k_2583_);
lean_ctor_set(v___x_2580_, 0, v___x_2595_);
v___x_2604_ = v___x_2580_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2605_; 
v_reuseFailAlloc_2605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2605_, 0, v___x_2595_);
lean_ctor_set(v_reuseFailAlloc_2605_, 1, v_k_2583_);
lean_ctor_set(v_reuseFailAlloc_2605_, 2, v_v_2584_);
lean_ctor_set(v_reuseFailAlloc_2605_, 3, v___y_2597_);
lean_ctor_set(v_reuseFailAlloc_2605_, 4, v___x_2602_);
v___x_2604_ = v_reuseFailAlloc_2605_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
return v___x_2604_;
}
}
}
v___jp_2607_:
{
lean_object* v___x_2609_; lean_object* v___x_2611_; 
v___x_2609_ = lean_nat_add(v___x_2594_, v___y_2608_);
lean_dec(v___y_2608_);
lean_dec(v___x_2594_);
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v_l_2585_);
lean_ctor_set(v___x_2084_, 3, v_impl_2563_);
lean_ctor_set(v___x_2084_, 0, v___x_2609_);
v___x_2611_ = v___x_2084_;
goto v_reusejp_2610_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v___x_2609_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2615_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2615_, 3, v_impl_2563_);
lean_ctor_set(v_reuseFailAlloc_2615_, 4, v_l_2585_);
v___x_2611_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2610_;
}
v_reusejp_2610_:
{
lean_object* v___x_2612_; 
v___x_2612_ = lean_nat_add(v___x_2564_, v_size_2587_);
if (!lean_is_scalar(v_r_2586_))
{
lean_object* v_size_2613_; 
v_size_2613_ = lean_ctor_get(v_r_2586_, 0);
lean_inc(v_size_2613_);
v___y_2597_ = v___x_2611_;
v___y_2598_ = v___x_2612_;
v___y_2599_ = v_size_2613_;
goto v___jp_2596_;
}
else
{
lean_object* v___x_2614_; 
v___x_2614_ = lean_unsigned_to_nat(0u);
v___y_2597_ = v___x_2611_;
v___y_2598_ = v___x_2612_;
v___y_2599_ = v___x_2614_;
goto v___jp_2596_;
}
}
}
}
}
else
{
lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2628_; 
lean_del_object(v___x_2084_);
v___x_2624_ = lean_nat_add(v___x_2564_, v_size_2565_);
v___x_2625_ = lean_nat_add(v___x_2624_, v_size_2566_);
lean_dec(v_size_2566_);
v___x_2626_ = lean_nat_add(v___x_2624_, v_size_2582_);
lean_dec(v___x_2624_);
lean_inc_ref(v_impl_2563_);
if (v_isShared_2581_ == 0)
{
lean_ctor_set(v___x_2580_, 4, v_l_2569_);
lean_ctor_set(v___x_2580_, 3, v_impl_2563_);
lean_ctor_set(v___x_2580_, 2, v_v_2080_);
lean_ctor_set(v___x_2580_, 1, v_k_2079_);
lean_ctor_set(v___x_2580_, 0, v___x_2626_);
v___x_2628_ = v___x_2580_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2641_; 
v_reuseFailAlloc_2641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2641_, 0, v___x_2626_);
lean_ctor_set(v_reuseFailAlloc_2641_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2641_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2641_, 3, v_impl_2563_);
lean_ctor_set(v_reuseFailAlloc_2641_, 4, v_l_2569_);
v___x_2628_ = v_reuseFailAlloc_2641_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2635_; 
v_isSharedCheck_2635_ = !lean_is_exclusive(v_impl_2563_);
if (v_isSharedCheck_2635_ == 0)
{
lean_object* v_unused_2636_; lean_object* v_unused_2637_; lean_object* v_unused_2638_; lean_object* v_unused_2639_; lean_object* v_unused_2640_; 
v_unused_2636_ = lean_ctor_get(v_impl_2563_, 4);
lean_dec(v_unused_2636_);
v_unused_2637_ = lean_ctor_get(v_impl_2563_, 3);
lean_dec(v_unused_2637_);
v_unused_2638_ = lean_ctor_get(v_impl_2563_, 2);
lean_dec(v_unused_2638_);
v_unused_2639_ = lean_ctor_get(v_impl_2563_, 1);
lean_dec(v_unused_2639_);
v_unused_2640_ = lean_ctor_get(v_impl_2563_, 0);
lean_dec(v_unused_2640_);
v___x_2630_ = v_impl_2563_;
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
else
{
lean_dec(v_impl_2563_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___x_2633_; 
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 4, v_r_2570_);
lean_ctor_set(v___x_2630_, 3, v___x_2628_);
lean_ctor_set(v___x_2630_, 2, v_v_2568_);
lean_ctor_set(v___x_2630_, 1, v_k_2567_);
lean_ctor_set(v___x_2630_, 0, v___x_2625_);
v___x_2633_ = v___x_2630_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v___x_2625_);
lean_ctor_set(v_reuseFailAlloc_2634_, 1, v_k_2567_);
lean_ctor_set(v_reuseFailAlloc_2634_, 2, v_v_2568_);
lean_ctor_set(v_reuseFailAlloc_2634_, 3, v___x_2628_);
lean_ctor_set(v_reuseFailAlloc_2634_, 4, v_r_2570_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_2648_; lean_object* v___x_2649_; lean_object* v___x_2651_; 
v_size_2648_ = lean_ctor_get(v_impl_2563_, 0);
v___x_2649_ = lean_nat_add(v___x_2564_, v_size_2648_);
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 3, v_impl_2563_);
lean_ctor_set(v___x_2084_, 0, v___x_2649_);
v___x_2651_ = v___x_2084_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v___x_2649_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2652_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2652_, 3, v_impl_2563_);
lean_ctor_set(v_reuseFailAlloc_2652_, 4, v_r_2082_);
v___x_2651_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
return v___x_2651_;
}
}
}
else
{
if (!lean_is_scalar(v_r_2082_))
{
lean_object* v_l_2653_; 
v_l_2653_ = lean_ctor_get(v_r_2082_, 3);
lean_inc(v_l_2653_);
if (!lean_is_scalar(v_l_2653_))
{
lean_object* v_r_2654_; 
v_r_2654_ = lean_ctor_get(v_r_2082_, 4);
lean_inc(v_r_2654_);
if (!lean_is_scalar(v_r_2654_))
{
lean_object* v_size_2655_; lean_object* v_k_2656_; lean_object* v_v_2657_; lean_object* v___x_2659_; uint8_t v_isShared_2660_; uint8_t v_isSharedCheck_2670_; 
v_size_2655_ = lean_ctor_get(v_r_2082_, 0);
v_k_2656_ = lean_ctor_get(v_r_2082_, 1);
v_v_2657_ = lean_ctor_get(v_r_2082_, 2);
v_isSharedCheck_2670_ = !lean_is_exclusive(v_r_2082_);
if (v_isSharedCheck_2670_ == 0)
{
lean_object* v_unused_2671_; lean_object* v_unused_2672_; 
v_unused_2671_ = lean_ctor_get(v_r_2082_, 4);
lean_dec(v_unused_2671_);
v_unused_2672_ = lean_ctor_get(v_r_2082_, 3);
lean_dec(v_unused_2672_);
v___x_2659_ = v_r_2082_;
v_isShared_2660_ = v_isSharedCheck_2670_;
goto v_resetjp_2658_;
}
else
{
lean_inc(v_v_2657_);
lean_inc(v_k_2656_);
lean_inc(v_size_2655_);
lean_dec(v_r_2082_);
v___x_2659_ = lean_box(0);
v_isShared_2660_ = v_isSharedCheck_2670_;
goto v_resetjp_2658_;
}
v_resetjp_2658_:
{
lean_object* v_size_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2665_; 
v_size_2661_ = lean_ctor_get(v_l_2653_, 0);
v___x_2662_ = lean_nat_add(v___x_2564_, v_size_2655_);
lean_dec(v_size_2655_);
v___x_2663_ = lean_nat_add(v___x_2564_, v_size_2661_);
if (v_isShared_2660_ == 0)
{
lean_ctor_set(v___x_2659_, 4, v_l_2653_);
lean_ctor_set(v___x_2659_, 3, v_impl_2563_);
lean_ctor_set(v___x_2659_, 2, v_v_2080_);
lean_ctor_set(v___x_2659_, 1, v_k_2079_);
lean_ctor_set(v___x_2659_, 0, v___x_2663_);
v___x_2665_ = v___x_2659_;
goto v_reusejp_2664_;
}
else
{
lean_object* v_reuseFailAlloc_2669_; 
v_reuseFailAlloc_2669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2669_, 0, v___x_2663_);
lean_ctor_set(v_reuseFailAlloc_2669_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2669_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2669_, 3, v_impl_2563_);
lean_ctor_set(v_reuseFailAlloc_2669_, 4, v_l_2653_);
v___x_2665_ = v_reuseFailAlloc_2669_;
goto v_reusejp_2664_;
}
v_reusejp_2664_:
{
lean_object* v___x_2667_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v_r_2654_);
lean_ctor_set(v___x_2084_, 3, v___x_2665_);
lean_ctor_set(v___x_2084_, 2, v_v_2657_);
lean_ctor_set(v___x_2084_, 1, v_k_2656_);
lean_ctor_set(v___x_2084_, 0, v___x_2662_);
v___x_2667_ = v___x_2084_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v___x_2662_);
lean_ctor_set(v_reuseFailAlloc_2668_, 1, v_k_2656_);
lean_ctor_set(v_reuseFailAlloc_2668_, 2, v_v_2657_);
lean_ctor_set(v_reuseFailAlloc_2668_, 3, v___x_2665_);
lean_ctor_set(v_reuseFailAlloc_2668_, 4, v_r_2654_);
v___x_2667_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
return v___x_2667_;
}
}
}
}
else
{
lean_object* v_k_2673_; lean_object* v_v_2674_; lean_object* v___x_2676_; uint8_t v_isShared_2677_; uint8_t v_isSharedCheck_2697_; 
v_k_2673_ = lean_ctor_get(v_r_2082_, 1);
v_v_2674_ = lean_ctor_get(v_r_2082_, 2);
v_isSharedCheck_2697_ = !lean_is_exclusive(v_r_2082_);
if (v_isSharedCheck_2697_ == 0)
{
lean_object* v_unused_2698_; lean_object* v_unused_2699_; lean_object* v_unused_2700_; 
v_unused_2698_ = lean_ctor_get(v_r_2082_, 4);
lean_dec(v_unused_2698_);
v_unused_2699_ = lean_ctor_get(v_r_2082_, 3);
lean_dec(v_unused_2699_);
v_unused_2700_ = lean_ctor_get(v_r_2082_, 0);
lean_dec(v_unused_2700_);
v___x_2676_ = v_r_2082_;
v_isShared_2677_ = v_isSharedCheck_2697_;
goto v_resetjp_2675_;
}
else
{
lean_inc(v_v_2674_);
lean_inc(v_k_2673_);
lean_dec(v_r_2082_);
v___x_2676_ = lean_box(0);
v_isShared_2677_ = v_isSharedCheck_2697_;
goto v_resetjp_2675_;
}
v_resetjp_2675_:
{
lean_object* v_k_2678_; lean_object* v_v_2679_; lean_object* v___x_2681_; uint8_t v_isShared_2682_; uint8_t v_isSharedCheck_2693_; 
v_k_2678_ = lean_ctor_get(v_l_2653_, 1);
v_v_2679_ = lean_ctor_get(v_l_2653_, 2);
v_isSharedCheck_2693_ = !lean_is_exclusive(v_l_2653_);
if (v_isSharedCheck_2693_ == 0)
{
lean_object* v_unused_2694_; lean_object* v_unused_2695_; lean_object* v_unused_2696_; 
v_unused_2694_ = lean_ctor_get(v_l_2653_, 4);
lean_dec(v_unused_2694_);
v_unused_2695_ = lean_ctor_get(v_l_2653_, 3);
lean_dec(v_unused_2695_);
v_unused_2696_ = lean_ctor_get(v_l_2653_, 0);
lean_dec(v_unused_2696_);
v___x_2681_ = v_l_2653_;
v_isShared_2682_ = v_isSharedCheck_2693_;
goto v_resetjp_2680_;
}
else
{
lean_inc(v_v_2679_);
lean_inc(v_k_2678_);
lean_dec(v_l_2653_);
v___x_2681_ = lean_box(0);
v_isShared_2682_ = v_isSharedCheck_2693_;
goto v_resetjp_2680_;
}
v_resetjp_2680_:
{
lean_object* v___x_2683_; lean_object* v___x_2685_; 
v___x_2683_ = lean_unsigned_to_nat(3u);
if (v_isShared_2682_ == 0)
{
lean_ctor_set(v___x_2681_, 4, v_r_2654_);
lean_ctor_set(v___x_2681_, 3, v_r_2654_);
lean_ctor_set(v___x_2681_, 2, v_v_2080_);
lean_ctor_set(v___x_2681_, 1, v_k_2079_);
lean_ctor_set(v___x_2681_, 0, v___x_2564_);
v___x_2685_ = v___x_2681_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2692_; 
v_reuseFailAlloc_2692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2692_, 0, v___x_2564_);
lean_ctor_set(v_reuseFailAlloc_2692_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2692_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2692_, 3, v_r_2654_);
lean_ctor_set(v_reuseFailAlloc_2692_, 4, v_r_2654_);
v___x_2685_ = v_reuseFailAlloc_2692_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
lean_object* v___x_2687_; 
if (v_isShared_2677_ == 0)
{
lean_ctor_set(v___x_2676_, 3, v_r_2654_);
lean_ctor_set(v___x_2676_, 0, v___x_2564_);
v___x_2687_ = v___x_2676_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v___x_2564_);
lean_ctor_set(v_reuseFailAlloc_2691_, 1, v_k_2673_);
lean_ctor_set(v_reuseFailAlloc_2691_, 2, v_v_2674_);
lean_ctor_set(v_reuseFailAlloc_2691_, 3, v_r_2654_);
lean_ctor_set(v_reuseFailAlloc_2691_, 4, v_r_2654_);
v___x_2687_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
lean_object* v___x_2689_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v___x_2687_);
lean_ctor_set(v___x_2084_, 3, v___x_2685_);
lean_ctor_set(v___x_2084_, 2, v_v_2679_);
lean_ctor_set(v___x_2084_, 1, v_k_2678_);
lean_ctor_set(v___x_2084_, 0, v___x_2683_);
v___x_2689_ = v___x_2084_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v___x_2683_);
lean_ctor_set(v_reuseFailAlloc_2690_, 1, v_k_2678_);
lean_ctor_set(v_reuseFailAlloc_2690_, 2, v_v_2679_);
lean_ctor_set(v_reuseFailAlloc_2690_, 3, v___x_2685_);
lean_ctor_set(v_reuseFailAlloc_2690_, 4, v___x_2687_);
v___x_2689_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
return v___x_2689_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2701_; 
v_r_2701_ = lean_ctor_get(v_r_2082_, 4);
lean_inc(v_r_2701_);
if (!lean_is_scalar(v_r_2701_))
{
lean_object* v_k_2702_; lean_object* v_v_2703_; lean_object* v___x_2705_; uint8_t v_isShared_2706_; uint8_t v_isSharedCheck_2714_; 
v_k_2702_ = lean_ctor_get(v_r_2082_, 1);
v_v_2703_ = lean_ctor_get(v_r_2082_, 2);
v_isSharedCheck_2714_ = !lean_is_exclusive(v_r_2082_);
if (v_isSharedCheck_2714_ == 0)
{
lean_object* v_unused_2715_; lean_object* v_unused_2716_; lean_object* v_unused_2717_; 
v_unused_2715_ = lean_ctor_get(v_r_2082_, 4);
lean_dec(v_unused_2715_);
v_unused_2716_ = lean_ctor_get(v_r_2082_, 3);
lean_dec(v_unused_2716_);
v_unused_2717_ = lean_ctor_get(v_r_2082_, 0);
lean_dec(v_unused_2717_);
v___x_2705_ = v_r_2082_;
v_isShared_2706_ = v_isSharedCheck_2714_;
goto v_resetjp_2704_;
}
else
{
lean_inc(v_v_2703_);
lean_inc(v_k_2702_);
lean_dec(v_r_2082_);
v___x_2705_ = lean_box(0);
v_isShared_2706_ = v_isSharedCheck_2714_;
goto v_resetjp_2704_;
}
v_resetjp_2704_:
{
lean_object* v___x_2707_; lean_object* v___x_2709_; 
v___x_2707_ = lean_unsigned_to_nat(3u);
if (v_isShared_2706_ == 0)
{
lean_ctor_set(v___x_2705_, 4, v_l_2653_);
lean_ctor_set(v___x_2705_, 2, v_v_2080_);
lean_ctor_set(v___x_2705_, 1, v_k_2079_);
lean_ctor_set(v___x_2705_, 0, v___x_2564_);
v___x_2709_ = v___x_2705_;
goto v_reusejp_2708_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v___x_2564_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2713_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2713_, 3, v_l_2653_);
lean_ctor_set(v_reuseFailAlloc_2713_, 4, v_l_2653_);
v___x_2709_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2708_;
}
v_reusejp_2708_:
{
lean_object* v___x_2711_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v_r_2701_);
lean_ctor_set(v___x_2084_, 3, v___x_2709_);
lean_ctor_set(v___x_2084_, 2, v_v_2703_);
lean_ctor_set(v___x_2084_, 1, v_k_2702_);
lean_ctor_set(v___x_2084_, 0, v___x_2707_);
v___x_2711_ = v___x_2084_;
goto v_reusejp_2710_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v___x_2707_);
lean_ctor_set(v_reuseFailAlloc_2712_, 1, v_k_2702_);
lean_ctor_set(v_reuseFailAlloc_2712_, 2, v_v_2703_);
lean_ctor_set(v_reuseFailAlloc_2712_, 3, v___x_2709_);
lean_ctor_set(v_reuseFailAlloc_2712_, 4, v_r_2701_);
v___x_2711_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2710_;
}
v_reusejp_2710_:
{
return v___x_2711_;
}
}
}
}
else
{
lean_object* v_size_2718_; lean_object* v_k_2719_; lean_object* v_v_2720_; lean_object* v___x_2722_; uint8_t v_isShared_2723_; uint8_t v_isSharedCheck_2731_; 
v_size_2718_ = lean_ctor_get(v_r_2082_, 0);
v_k_2719_ = lean_ctor_get(v_r_2082_, 1);
v_v_2720_ = lean_ctor_get(v_r_2082_, 2);
v_isSharedCheck_2731_ = !lean_is_exclusive(v_r_2082_);
if (v_isSharedCheck_2731_ == 0)
{
lean_object* v_unused_2732_; lean_object* v_unused_2733_; 
v_unused_2732_ = lean_ctor_get(v_r_2082_, 4);
lean_dec(v_unused_2732_);
v_unused_2733_ = lean_ctor_get(v_r_2082_, 3);
lean_dec(v_unused_2733_);
v___x_2722_ = v_r_2082_;
v_isShared_2723_ = v_isSharedCheck_2731_;
goto v_resetjp_2721_;
}
else
{
lean_inc(v_v_2720_);
lean_inc(v_k_2719_);
lean_inc(v_size_2718_);
lean_dec(v_r_2082_);
v___x_2722_ = lean_box(0);
v_isShared_2723_ = v_isSharedCheck_2731_;
goto v_resetjp_2721_;
}
v_resetjp_2721_:
{
lean_object* v___x_2725_; 
if (v_isShared_2723_ == 0)
{
lean_ctor_set(v___x_2722_, 3, v_r_2701_);
v___x_2725_ = v___x_2722_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2730_; 
v_reuseFailAlloc_2730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2730_, 0, v_size_2718_);
lean_ctor_set(v_reuseFailAlloc_2730_, 1, v_k_2719_);
lean_ctor_set(v_reuseFailAlloc_2730_, 2, v_v_2720_);
lean_ctor_set(v_reuseFailAlloc_2730_, 3, v_r_2701_);
lean_ctor_set(v_reuseFailAlloc_2730_, 4, v_r_2701_);
v___x_2725_ = v_reuseFailAlloc_2730_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
lean_object* v___x_2726_; lean_object* v___x_2728_; 
v___x_2726_ = lean_unsigned_to_nat(2u);
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v___x_2725_);
lean_ctor_set(v___x_2084_, 3, v_r_2701_);
lean_ctor_set(v___x_2084_, 0, v___x_2726_);
v___x_2728_ = v___x_2084_;
goto v_reusejp_2727_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v___x_2726_);
lean_ctor_set(v_reuseFailAlloc_2729_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2729_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2729_, 3, v_r_2701_);
lean_ctor_set(v_reuseFailAlloc_2729_, 4, v___x_2725_);
v___x_2728_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2727_;
}
v_reusejp_2727_:
{
return v___x_2728_;
}
}
}
}
}
}
else
{
lean_object* v___x_2735_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 3, v_r_2082_);
lean_ctor_set(v___x_2084_, 0, v___x_2564_);
v___x_2735_ = v___x_2084_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v___x_2564_);
lean_ctor_set(v_reuseFailAlloc_2736_, 1, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2736_, 2, v_v_2080_);
lean_ctor_set(v_reuseFailAlloc_2736_, 3, v_r_2082_);
lean_ctor_set(v_reuseFailAlloc_2736_, 4, v_r_2082_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
}
}
}
else
{
return v_t_2078_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg___boxed(lean_object* v_k_2739_, lean_object* v_t_2740_){
_start:
{
lean_object* v_res_2741_; 
v_res_2741_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_2739_, v_t_2740_);
lean_dec(v_k_2739_);
return v_res_2741_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0(lean_object* v_id_2747_, lean_object* v___y_2748_){
_start:
{
lean_object* v___x_2750_; lean_object* v_receivers_2751_; lean_object* v___x_2752_; 
v___x_2750_ = lean_st_ref_get(v___y_2748_);
v_receivers_2751_ = lean_ctor_get(v___x_2750_, 7);
v___x_2752_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_2751_, v_id_2747_);
if (lean_obj_tag(v___x_2752_) == 1)
{
lean_object* v_val_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; 
v_val_2753_ = lean_ctor_get(v___x_2752_, 0);
lean_inc(v_val_2753_);
lean_dec_ref_known(v___x_2752_, 1);
v___x_2754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2750_);
lean_ctor_set(v___x_2754_, 1, v_val_2753_);
v___x_2755_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(v___x_2754_, v___y_2748_);
if (lean_ptr_tag(v___x_2755_) == 0)
{
lean_object* v_a_2756_; lean_object* v_fst_2757_; lean_object* v_producers_2758_; lean_object* v_waiters_2759_; lean_object* v_capacity_2760_; lean_object* v_size_2761_; lean_object* v_buffer_2762_; lean_object* v_write_2763_; lean_object* v_read_2764_; lean_object* v_receivers_2765_; lean_object* v_nextId_2766_; uint8_t v_closed_2767_; lean_object* v_pos_2768_; lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2812_; 
v_a_2756_ = lean_ctor_get(v___x_2755_, 0);
lean_inc(v_a_2756_);
lean_dec_ref_known(v___x_2755_, 1);
v_fst_2757_ = lean_ctor_get(v_a_2756_, 0);
lean_inc(v_fst_2757_);
lean_dec(v_a_2756_);
v_producers_2758_ = lean_ctor_get(v_fst_2757_, 0);
v_waiters_2759_ = lean_ctor_get(v_fst_2757_, 1);
v_capacity_2760_ = lean_ctor_get(v_fst_2757_, 2);
v_size_2761_ = lean_ctor_get(v_fst_2757_, 3);
v_buffer_2762_ = lean_ctor_get(v_fst_2757_, 4);
v_write_2763_ = lean_ctor_get(v_fst_2757_, 5);
v_read_2764_ = lean_ctor_get(v_fst_2757_, 6);
v_receivers_2765_ = lean_ctor_get(v_fst_2757_, 7);
v_nextId_2766_ = lean_ctor_get(v_fst_2757_, 8);
v_closed_2767_ = lean_ctor_get_uint8(v_fst_2757_, sizeof(void*)*10);
v_pos_2768_ = lean_ctor_get(v_fst_2757_, 9);
v_isSharedCheck_2812_ = !lean_is_exclusive(v_fst_2757_);
if (v_isSharedCheck_2812_ == 0)
{
v___x_2770_ = v_fst_2757_;
v_isShared_2771_ = v_isSharedCheck_2812_;
goto v_resetjp_2769_;
}
else
{
lean_inc(v_pos_2768_);
lean_inc(v_nextId_2766_);
lean_inc(v_receivers_2765_);
lean_inc(v_read_2764_);
lean_inc(v_write_2763_);
lean_inc(v_buffer_2762_);
lean_inc(v_size_2761_);
lean_inc(v_capacity_2760_);
lean_inc(v_waiters_2759_);
lean_inc(v_producers_2758_);
lean_dec(v_fst_2757_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2812_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
lean_object* v___x_2772_; lean_object* v___x_2773_; 
v___x_2772_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_id_2747_, v_receivers_2765_);
v___x_2773_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(v_id_2747_, v_waiters_2759_, v___y_2748_);
if (lean_ptr_tag(v___x_2773_) == 0)
{
lean_object* v_a_2774_; lean_object* v___x_2776_; uint8_t v_isShared_2777_; uint8_t v_isSharedCheck_2803_; 
v_a_2774_ = lean_ctor_get(v___x_2773_, 0);
v_isSharedCheck_2803_ = !lean_is_exclusive(v___x_2773_);
if (v_isSharedCheck_2803_ == 0)
{
v___x_2776_ = v___x_2773_;
v_isShared_2777_ = v_isSharedCheck_2803_;
goto v_resetjp_2775_;
}
else
{
lean_inc(v_a_2774_);
lean_dec(v___x_2773_);
v___x_2776_ = lean_box(0);
v_isShared_2777_ = v_isSharedCheck_2803_;
goto v_resetjp_2775_;
}
v_resetjp_2775_:
{
lean_object* v_producers_2779_; lean_object* v___y_2780_; 
if (!lean_is_scalar(v___x_2772_))
{
v_producers_2779_ = v_producers_2758_;
v___y_2780_ = v___y_2748_;
goto v___jp_2778_;
}
else
{
lean_object* v___x_2789_; lean_object* v___x_2790_; size_t v_sz_2791_; size_t v___x_2792_; lean_object* v___x_2793_; 
v___x_2789_ = l_Std_Queue_toArray___redArg(v_producers_2758_);
v___x_2790_ = lean_box(0);
v_sz_2791_ = lean_array_size(v___x_2789_);
v___x_2792_ = ((size_t)0ULL);
v___x_2793_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(v___x_2789_, v_sz_2791_, v___x_2792_, v___x_2790_);
lean_dec_ref(v___x_2789_);
if (lean_ptr_tag(v___x_2793_) == 0)
{
lean_object* v___x_2794_; 
lean_dec_ref_known(v___x_2793_, 1);
v___x_2794_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg___closed__2);
v_producers_2779_ = v___x_2794_;
v___y_2780_ = v___y_2748_;
goto v___jp_2778_;
}
else
{
lean_object* v_a_2795_; lean_object* v___x_2797_; uint8_t v_isShared_2798_; uint8_t v_isSharedCheck_2802_; 
lean_del_object(v___x_2776_);
lean_dec(v_a_2774_);
lean_del_object(v___x_2770_);
lean_dec(v_pos_2768_);
lean_dec(v_nextId_2766_);
lean_dec(v_read_2764_);
lean_dec(v_write_2763_);
lean_dec_ref(v_buffer_2762_);
lean_dec(v_size_2761_);
lean_dec(v_capacity_2760_);
v_a_2795_ = lean_ctor_get(v___x_2793_, 0);
v_isSharedCheck_2802_ = !lean_is_exclusive(v___x_2793_);
if (v_isSharedCheck_2802_ == 0)
{
v___x_2797_ = v___x_2793_;
v_isShared_2798_ = v_isSharedCheck_2802_;
goto v_resetjp_2796_;
}
else
{
lean_inc(v_a_2795_);
lean_dec(v___x_2793_);
v___x_2797_ = lean_box(0);
v_isShared_2798_ = v_isSharedCheck_2802_;
goto v_resetjp_2796_;
}
v_resetjp_2796_:
{
lean_object* v___x_2800_; 
if (v_isShared_2798_ == 0)
{
v___x_2800_ = v___x_2797_;
goto v_reusejp_2799_;
}
else
{
lean_object* v_reuseFailAlloc_2801_; 
v_reuseFailAlloc_2801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2801_, 0, v_a_2795_);
v___x_2800_ = v_reuseFailAlloc_2801_;
goto v_reusejp_2799_;
}
v_reusejp_2799_:
{
return v___x_2800_;
}
}
}
}
v___jp_2778_:
{
lean_object* v___x_2782_; 
if (v_isShared_2771_ == 0)
{
lean_ctor_set(v___x_2770_, 7, v___x_2772_);
lean_ctor_set(v___x_2770_, 1, v_a_2774_);
lean_ctor_set(v___x_2770_, 0, v_producers_2779_);
v___x_2782_ = v___x_2770_;
goto v_reusejp_2781_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v_producers_2779_);
lean_ctor_set(v_reuseFailAlloc_2788_, 1, v_a_2774_);
lean_ctor_set(v_reuseFailAlloc_2788_, 2, v_capacity_2760_);
lean_ctor_set(v_reuseFailAlloc_2788_, 3, v_size_2761_);
lean_ctor_set(v_reuseFailAlloc_2788_, 4, v_buffer_2762_);
lean_ctor_set(v_reuseFailAlloc_2788_, 5, v_write_2763_);
lean_ctor_set(v_reuseFailAlloc_2788_, 6, v_read_2764_);
lean_ctor_set(v_reuseFailAlloc_2788_, 7, v___x_2772_);
lean_ctor_set(v_reuseFailAlloc_2788_, 8, v_nextId_2766_);
lean_ctor_set(v_reuseFailAlloc_2788_, 9, v_pos_2768_);
lean_ctor_set_uint8(v_reuseFailAlloc_2788_, sizeof(void*)*10, v_closed_2767_);
v___x_2782_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2781_;
}
v_reusejp_2781_:
{
lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2786_; 
v___x_2783_ = lean_st_ref_swap(v___y_2780_, v___x_2782_);
lean_dec(v___x_2783_);
v___x_2784_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__0));
if (v_isShared_2777_ == 0)
{
lean_ctor_set(v___x_2776_, 0, v___x_2784_);
v___x_2786_ = v___x_2776_;
goto v_reusejp_2785_;
}
else
{
lean_object* v_reuseFailAlloc_2787_; 
v_reuseFailAlloc_2787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2787_, 0, v___x_2784_);
v___x_2786_ = v_reuseFailAlloc_2787_;
goto v_reusejp_2785_;
}
v_reusejp_2785_:
{
return v___x_2786_;
}
}
}
}
}
else
{
lean_object* v_a_2804_; lean_object* v___x_2806_; uint8_t v_isShared_2807_; uint8_t v_isSharedCheck_2811_; 
lean_dec(v___x_2772_);
lean_del_object(v___x_2770_);
lean_dec(v_pos_2768_);
lean_dec(v_nextId_2766_);
lean_dec(v_read_2764_);
lean_dec(v_write_2763_);
lean_dec_ref(v_buffer_2762_);
lean_dec(v_size_2761_);
lean_dec(v_capacity_2760_);
lean_dec_ref(v_producers_2758_);
v_a_2804_ = lean_ctor_get(v___x_2773_, 0);
v_isSharedCheck_2811_ = !lean_is_exclusive(v___x_2773_);
if (v_isSharedCheck_2811_ == 0)
{
v___x_2806_ = v___x_2773_;
v_isShared_2807_ = v_isSharedCheck_2811_;
goto v_resetjp_2805_;
}
else
{
lean_inc(v_a_2804_);
lean_dec(v___x_2773_);
v___x_2806_ = lean_box(0);
v_isShared_2807_ = v_isSharedCheck_2811_;
goto v_resetjp_2805_;
}
v_resetjp_2805_:
{
lean_object* v___x_2809_; 
if (v_isShared_2807_ == 0)
{
v___x_2809_ = v___x_2806_;
goto v_reusejp_2808_;
}
else
{
lean_object* v_reuseFailAlloc_2810_; 
v_reuseFailAlloc_2810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2810_, 0, v_a_2804_);
v___x_2809_ = v_reuseFailAlloc_2810_;
goto v_reusejp_2808_;
}
v_reusejp_2808_:
{
return v___x_2809_;
}
}
}
}
}
else
{
lean_object* v_a_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_2820_; 
v_a_2813_ = lean_ctor_get(v___x_2755_, 0);
v_isSharedCheck_2820_ = !lean_is_exclusive(v___x_2755_);
if (v_isSharedCheck_2820_ == 0)
{
v___x_2815_ = v___x_2755_;
v_isShared_2816_ = v_isSharedCheck_2820_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_a_2813_);
lean_dec(v___x_2755_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_2820_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
lean_object* v___x_2818_; 
if (v_isShared_2816_ == 0)
{
v___x_2818_ = v___x_2815_;
goto v_reusejp_2817_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v_a_2813_);
v___x_2818_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2817_;
}
v_reusejp_2817_:
{
return v___x_2818_;
}
}
}
}
else
{
lean_object* v___x_2821_; lean_object* v___x_2822_; 
lean_dec(v___x_2752_);
lean_dec(v___x_2750_);
v___x_2821_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___closed__1));
v___x_2822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2822_, 0, v___x_2821_);
return v___x_2822_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___boxed(lean_object* v_id_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_){
_start:
{
lean_object* v_res_2826_; 
v_res_2826_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0(v_id_2823_, v___y_2824_);
lean_dec(v___y_2824_);
lean_dec(v_id_2823_);
return v_res_2826_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(lean_object* v_bd_2827_){
_start:
{
lean_object* v_state_2829_; lean_object* v_id_2830_; lean_object* v___f_2831_; lean_object* v___x_2832_; 
v_state_2829_ = lean_ctor_get(v_bd_2827_, 0);
lean_inc_ref(v_state_2829_);
v_id_2830_ = lean_ctor_get(v_bd_2827_, 1);
lean_inc(v_id_2830_);
lean_dec_ref(v_bd_2827_);
v___f_2831_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2831_, 0, v_id_2830_);
v___x_2832_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_state_2829_, v___f_2831_);
if (lean_ptr_tag(v___x_2832_) == 0)
{
lean_object* v_a_2833_; lean_object* v___x_2835_; uint8_t v_isShared_2836_; uint8_t v_isSharedCheck_2857_; 
v_a_2833_ = lean_ctor_get(v___x_2832_, 0);
v_isSharedCheck_2857_ = !lean_is_exclusive(v___x_2832_);
if (v_isSharedCheck_2857_ == 0)
{
v___x_2835_ = v___x_2832_;
v_isShared_2836_ = v_isSharedCheck_2857_;
goto v_resetjp_2834_;
}
else
{
lean_inc(v_a_2833_);
lean_dec(v___x_2832_);
v___x_2835_ = lean_box(0);
v_isShared_2836_ = v_isSharedCheck_2857_;
goto v_resetjp_2834_;
}
v_resetjp_2834_:
{
lean_object* v___y_2838_; 
if (lean_obj_tag(v_a_2833_) == 0)
{
lean_object* v_a_2843_; uint8_t v___x_2844_; 
v_a_2843_ = lean_ctor_get(v_a_2833_, 0);
lean_inc(v_a_2843_);
lean_dec_ref_known(v_a_2833_, 1);
v___x_2844_ = lean_unbox(v_a_2843_);
lean_dec(v_a_2843_);
switch(v___x_2844_)
{
case 0:
{
lean_object* v___x_2845_; 
v___x_2845_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__0));
v___y_2838_ = v___x_2845_;
goto v___jp_2837_;
}
case 1:
{
lean_object* v___x_2846_; 
v___x_2846_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__1));
v___y_2838_ = v___x_2846_;
goto v___jp_2837_;
}
case 2:
{
lean_object* v___x_2847_; 
v___x_2847_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__2));
v___y_2838_ = v___x_2847_;
goto v___jp_2837_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2849_; uint8_t v_isShared_2850_; uint8_t v_isSharedCheck_2855_; 
lean_del_object(v___x_2835_);
v_isSharedCheck_2855_ = !lean_is_exclusive(v_a_2833_);
if (v_isSharedCheck_2855_ == 0)
{
lean_object* v_unused_2856_; 
v_unused_2856_ = lean_ctor_get(v_a_2833_, 0);
lean_dec(v_unused_2856_);
v___x_2849_ = v_a_2833_;
v_isShared_2850_ = v_isSharedCheck_2855_;
goto v_resetjp_2848_;
}
else
{
lean_dec(v_a_2833_);
v___x_2849_ = lean_box(0);
v_isShared_2850_ = v_isSharedCheck_2855_;
goto v_resetjp_2848_;
}
v_resetjp_2848_:
{
lean_object* v___x_2851_; lean_object* v___x_2853_; 
v___x_2851_ = lean_box(0);
if (v_isShared_2850_ == 0)
{
lean_ctor_set_tag(v___x_2849_, 0);
lean_ctor_set(v___x_2849_, 0, v___x_2851_);
v___x_2853_ = v___x_2849_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v___x_2851_);
v___x_2853_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
return v___x_2853_;
}
}
}
v___jp_2837_:
{
lean_object* v___x_2839_; lean_object* v___x_2841_; 
lean_inc_ref(v___y_2838_);
v___x_2839_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2839_, 0, v___y_2838_);
if (v_isShared_2836_ == 0)
{
lean_ctor_set_tag(v___x_2835_, 1);
lean_ctor_set(v___x_2835_, 0, v___x_2839_);
v___x_2841_ = v___x_2835_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2842_; 
v_reuseFailAlloc_2842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2842_, 0, v___x_2839_);
v___x_2841_ = v_reuseFailAlloc_2842_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
return v___x_2841_;
}
}
}
}
else
{
lean_object* v_a_2858_; lean_object* v___x_2860_; uint8_t v_isShared_2861_; uint8_t v_isSharedCheck_2865_; 
v_a_2858_ = lean_ctor_get(v___x_2832_, 0);
v_isSharedCheck_2865_ = !lean_is_exclusive(v___x_2832_);
if (v_isSharedCheck_2865_ == 0)
{
v___x_2860_ = v___x_2832_;
v_isShared_2861_ = v_isSharedCheck_2865_;
goto v_resetjp_2859_;
}
else
{
lean_inc(v_a_2858_);
lean_dec(v___x_2832_);
v___x_2860_ = lean_box(0);
v_isShared_2861_ = v_isSharedCheck_2865_;
goto v_resetjp_2859_;
}
v_resetjp_2859_:
{
lean_object* v___x_2863_; 
if (v_isShared_2861_ == 0)
{
v___x_2863_ = v___x_2860_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2864_; 
v_reuseFailAlloc_2864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2864_, 0, v_a_2858_);
v___x_2863_ = v_reuseFailAlloc_2864_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
return v___x_2863_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg___boxed(lean_object* v_bd_2866_, lean_object* v_a_2867_){
_start:
{
lean_object* v_res_2868_; 
v_res_2868_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_bd_2866_);
return v_res_2868_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe(lean_object* v_00_u03b1_2869_, lean_object* v_bd_2870_){
_start:
{
lean_object* v___x_2872_; 
v___x_2872_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_bd_2870_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___boxed(lean_object* v_00_u03b1_2873_, lean_object* v_bd_2874_, lean_object* v_a_2875_){
_start:
{
lean_object* v_res_2876_; 
v_res_2876_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe(v_00_u03b1_2873_, v_bd_2874_);
return v_res_2876_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0(lean_object* v_00_u03b1_2877_, lean_object* v_a_2878_){
_start:
{
lean_object* v___x_2880_; 
v___x_2880_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___redArg(v_a_2878_);
return v___x_2880_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2881_, lean_object* v_a_2882_, lean_object* v___y_2883_){
_start:
{
lean_object* v_res_2884_; 
v_res_2884_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__0(v_00_u03b1_2881_, v_a_2882_);
lean_dec(v_a_2882_);
return v_res_2884_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1(lean_object* v_00_u03b1_2885_, lean_object* v_place_2886_, lean_object* v_a_2887_){
_start:
{
lean_object* v___x_2889_; 
v___x_2889_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v_place_2886_, v_a_2887_);
return v___x_2889_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2890_, lean_object* v_place_2891_, lean_object* v_a_2892_, lean_object* v___y_2893_){
_start:
{
lean_object* v_res_2894_; 
v_res_2894_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1(v_00_u03b1_2890_, v_place_2891_, v_a_2892_);
lean_dec(v_a_2892_);
lean_dec(v_place_2891_);
return v_res_2894_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2(lean_object* v_00_u03b1_2895_, lean_object* v_slot_2896_, lean_object* v_next_2897_, lean_object* v_a_2898_){
_start:
{
lean_object* v___x_2900_; 
v___x_2900_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___redArg(v_slot_2896_, v_next_2897_);
return v___x_2900_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2901_, lean_object* v_slot_2902_, lean_object* v_next_2903_, lean_object* v_a_2904_, lean_object* v___y_2905_){
_start:
{
lean_object* v_res_2906_; 
v_res_2906_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__2(v_00_u03b1_2901_, v_slot_2902_, v_next_2903_, v_a_2904_);
lean_dec(v_a_2904_);
lean_dec(v_next_2903_);
lean_dec(v_slot_2902_);
return v_res_2906_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0(lean_object* v_00_u03b1_2907_, lean_object* v_next_2908_, lean_object* v_a_2909_){
_start:
{
lean_object* v___x_2911_; 
v___x_2911_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_next_2908_, v_a_2909_);
return v___x_2911_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___boxed(lean_object* v_00_u03b1_2912_, lean_object* v_next_2913_, lean_object* v_a_2914_, lean_object* v___y_2915_){
_start:
{
lean_object* v_res_2916_; 
v_res_2916_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0(v_00_u03b1_2912_, v_next_2913_, v_a_2914_);
lean_dec(v_a_2914_);
lean_dec(v_next_2913_);
return v_res_2916_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1(lean_object* v_00_u03b4_2917_, lean_object* v_t_2918_, lean_object* v_k_2919_){
_start:
{
lean_object* v___x_2920_; 
v___x_2920_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_t_2918_, v_k_2919_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___boxed(lean_object* v_00_u03b4_2921_, lean_object* v_t_2922_, lean_object* v_k_2923_){
_start:
{
lean_object* v_res_2924_; 
v_res_2924_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1(v_00_u03b4_2921_, v_t_2922_, v_k_2923_);
lean_dec(v_k_2923_);
lean_dec(v_t_2922_);
return v_res_2924_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2(lean_object* v_00_u03b1_2925_, lean_object* v_inst_2926_, lean_object* v_a_2927_, lean_object* v___y_2928_){
_start:
{
lean_object* v___x_2930_; 
v___x_2930_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___redArg(v_a_2927_, v___y_2928_);
return v___x_2930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2___boxed(lean_object* v_00_u03b1_2931_, lean_object* v_inst_2932_, lean_object* v_a_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_){
_start:
{
lean_object* v_res_2936_; 
v_res_2936_ = l___private_Init_While_0__repeatM_erased___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__2(v_00_u03b1_2931_, v_inst_2932_, v_a_2933_, v___y_2934_);
lean_dec(v___y_2934_);
return v_res_2936_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3(lean_object* v_00_u03b2_2937_, lean_object* v_k_2938_, lean_object* v_t_2939_, lean_object* v_h_2940_){
_start:
{
lean_object* v___x_2941_; 
v___x_2941_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___redArg(v_k_2938_, v_t_2939_);
return v___x_2941_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3___boxed(lean_object* v_00_u03b2_2942_, lean_object* v_k_2943_, lean_object* v_t_2944_, lean_object* v_h_2945_){
_start:
{
lean_object* v_res_2946_; 
v_res_2946_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__3(v_00_u03b2_2942_, v_k_2943_, v_t_2944_, v_h_2945_);
lean_dec(v_k_2943_);
return v_res_2946_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4(lean_object* v_00_u03b1_2947_, lean_object* v___x_2948_, lean_object* v_q_2949_, lean_object* v___y_2950_){
_start:
{
lean_object* v___x_2952_; 
v___x_2952_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___redArg(v___x_2948_, v_q_2949_, v___y_2950_);
return v___x_2952_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4___boxed(lean_object* v_00_u03b1_2953_, lean_object* v___x_2954_, lean_object* v_q_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_){
_start:
{
lean_object* v_res_2958_; 
v_res_2958_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4(v_00_u03b1_2953_, v___x_2954_, v_q_2955_, v___y_2956_);
lean_dec(v___y_2956_);
lean_dec(v___x_2954_);
return v_res_2958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5(lean_object* v_00_u03b1_2959_, lean_object* v_as_2960_, size_t v_sz_2961_, size_t v_i_2962_, lean_object* v_b_2963_, lean_object* v___y_2964_){
_start:
{
lean_object* v___x_2966_; 
v___x_2966_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___redArg(v_as_2960_, v_sz_2961_, v_i_2962_, v_b_2963_);
return v___x_2966_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5___boxed(lean_object* v_00_u03b1_2967_, lean_object* v_as_2968_, lean_object* v_sz_2969_, lean_object* v_i_2970_, lean_object* v_b_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_){
_start:
{
size_t v_sz_boxed_2974_; size_t v_i_boxed_2975_; lean_object* v_res_2976_; 
v_sz_boxed_2974_ = lean_unbox_usize(v_sz_2969_);
lean_dec(v_sz_2969_);
v_i_boxed_2975_ = lean_unbox_usize(v_i_2970_);
lean_dec(v_i_2970_);
v_res_2976_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__5(v_00_u03b1_2967_, v_as_2968_, v_sz_boxed_2974_, v_i_boxed_2975_, v_b_2971_, v___y_2972_);
lean_dec(v___y_2972_);
lean_dec_ref(v_as_2968_);
return v_res_2976_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7(lean_object* v_00_u03b1_2977_, lean_object* v___x_2978_, lean_object* v_x_2979_, lean_object* v_x_2980_, lean_object* v___y_2981_){
_start:
{
lean_object* v___x_2983_; 
v___x_2983_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___redArg(v___x_2978_, v_x_2979_, v_x_2980_);
return v___x_2983_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7___boxed(lean_object* v_00_u03b1_2984_, lean_object* v___x_2985_, lean_object* v_x_2986_, lean_object* v_x_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_){
_start:
{
lean_object* v_res_2990_; 
v_res_2990_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__4_spec__7(v_00_u03b1_2984_, v___x_2985_, v_x_2986_, v_x_2987_, v___y_2988_);
lean_dec(v___y_2988_);
lean_dec(v___x_2985_);
return v_res_2990_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0(lean_object* v_x_2991_, lean_object* v_y_2992_){
_start:
{
uint8_t v___x_2993_; 
v___x_2993_ = lean_nat_dec_lt(v_x_2991_, v_y_2992_);
if (v___x_2993_ == 0)
{
uint8_t v___x_2994_; 
v___x_2994_ = lean_nat_dec_eq(v_x_2991_, v_y_2992_);
if (v___x_2994_ == 0)
{
uint8_t v___x_2995_; 
v___x_2995_ = 2;
return v___x_2995_;
}
else
{
uint8_t v___x_2996_; 
v___x_2996_ = 1;
return v___x_2996_;
}
}
else
{
uint8_t v___x_2997_; 
v___x_2997_ = 0;
return v___x_2997_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0___boxed(lean_object* v_x_2998_, lean_object* v_y_2999_){
_start:
{
uint8_t v_res_3000_; lean_object* v_r_3001_; 
v_res_3000_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__0(v_x_2998_, v_y_2999_);
lean_dec(v_y_2999_);
lean_dec(v_x_2998_);
v_r_3001_ = lean_box(v_res_3000_);
return v_r_3001_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1(lean_object* v_x_3002_){
_start:
{
lean_object* v___x_3003_; lean_object* v___x_3004_; 
v___x_3003_ = lean_unsigned_to_nat(1u);
v___x_3004_ = lean_nat_add(v_x_3002_, v___x_3003_);
return v___x_3004_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1___boxed(lean_object* v_x_3005_){
_start:
{
lean_object* v_res_3006_; 
v_res_3006_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__1(v_x_3005_);
lean_dec(v_x_3005_);
return v_res_3006_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__3(lean_object* v___f_3007_, lean_object* v_receiverId_3008_, lean_object* v___f_3009_, lean_object* v_receivers_3010_, lean_object* v_s_3011_){
_start:
{
lean_object* v_producers_3012_; lean_object* v_waiters_3013_; lean_object* v_capacity_3014_; lean_object* v_size_3015_; lean_object* v_buffer_3016_; lean_object* v_write_3017_; lean_object* v_read_3018_; lean_object* v_nextId_3019_; uint8_t v_closed_3020_; lean_object* v_pos_3021_; lean_object* v___x_3023_; uint8_t v_isShared_3024_; uint8_t v_isSharedCheck_3031_; 
v_producers_3012_ = lean_ctor_get(v_s_3011_, 0);
v_waiters_3013_ = lean_ctor_get(v_s_3011_, 1);
v_capacity_3014_ = lean_ctor_get(v_s_3011_, 2);
v_size_3015_ = lean_ctor_get(v_s_3011_, 3);
v_buffer_3016_ = lean_ctor_get(v_s_3011_, 4);
v_write_3017_ = lean_ctor_get(v_s_3011_, 5);
v_read_3018_ = lean_ctor_get(v_s_3011_, 6);
v_nextId_3019_ = lean_ctor_get(v_s_3011_, 8);
v_closed_3020_ = lean_ctor_get_uint8(v_s_3011_, sizeof(void*)*10);
v_pos_3021_ = lean_ctor_get(v_s_3011_, 9);
v_isSharedCheck_3031_ = !lean_is_exclusive(v_s_3011_);
if (v_isSharedCheck_3031_ == 0)
{
lean_object* v_unused_3032_; 
v_unused_3032_ = lean_ctor_get(v_s_3011_, 7);
lean_dec(v_unused_3032_);
v___x_3023_ = v_s_3011_;
v_isShared_3024_ = v_isSharedCheck_3031_;
goto v_resetjp_3022_;
}
else
{
lean_inc(v_pos_3021_);
lean_inc(v_nextId_3019_);
lean_inc(v_read_3018_);
lean_inc(v_write_3017_);
lean_inc(v_buffer_3016_);
lean_inc(v_size_3015_);
lean_inc(v_capacity_3014_);
lean_inc(v_waiters_3013_);
lean_inc(v_producers_3012_);
lean_dec(v_s_3011_);
v___x_3023_ = lean_box(0);
v_isShared_3024_ = v_isSharedCheck_3031_;
goto v_resetjp_3022_;
}
v_resetjp_3022_:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3028_; 
v___x_3025_ = lean_box(0);
v___x_3026_ = l_Std_DTreeMap_Internal_Impl_Const_modify___redArg(v___f_3007_, v_receiverId_3008_, v___f_3009_, v_receivers_3010_);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 7, v___x_3026_);
v___x_3028_ = v___x_3023_;
goto v_reusejp_3027_;
}
else
{
lean_object* v_reuseFailAlloc_3030_; 
v_reuseFailAlloc_3030_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3030_, 0, v_producers_3012_);
lean_ctor_set(v_reuseFailAlloc_3030_, 1, v_waiters_3013_);
lean_ctor_set(v_reuseFailAlloc_3030_, 2, v_capacity_3014_);
lean_ctor_set(v_reuseFailAlloc_3030_, 3, v_size_3015_);
lean_ctor_set(v_reuseFailAlloc_3030_, 4, v_buffer_3016_);
lean_ctor_set(v_reuseFailAlloc_3030_, 5, v_write_3017_);
lean_ctor_set(v_reuseFailAlloc_3030_, 6, v_read_3018_);
lean_ctor_set(v_reuseFailAlloc_3030_, 7, v___x_3026_);
lean_ctor_set(v_reuseFailAlloc_3030_, 8, v_nextId_3019_);
lean_ctor_set(v_reuseFailAlloc_3030_, 9, v_pos_3021_);
lean_ctor_set_uint8(v_reuseFailAlloc_3030_, sizeof(void*)*10, v_closed_3020_);
v___x_3028_ = v_reuseFailAlloc_3030_;
goto v_reusejp_3027_;
}
v_reusejp_3027_:
{
lean_object* v___x_3029_; 
v___x_3029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3029_, 0, v___x_3025_);
lean_ctor_set(v___x_3029_, 1, v___x_3028_);
return v___x_3029_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__2(lean_object* v_toApplicative_3033_, lean_object* v_a_3034_, lean_object* v_a_3035_){
_start:
{
lean_object* v_toPure_3036_; lean_object* v___x_3037_; 
v_toPure_3036_ = lean_ctor_get(v_toApplicative_3033_, 1);
lean_inc(v_toPure_3036_);
lean_dec_ref(v_toApplicative_3033_);
v___x_3037_ = lean_apply_2(v_toPure_3036_, lean_box(0), v_a_3034_);
return v___x_3037_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4(lean_object* v_toApplicative_3038_, lean_object* v_a_3039_, lean_object* v___f_3040_, lean_object* v_inst_3041_, lean_object* v_toBind_3042_, lean_object* v_a_3043_){
_start:
{
if (lean_obj_tag(v_a_3043_) == 1)
{
lean_object* v___f_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___f_3044_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3044_, 0, v_toApplicative_3038_);
lean_closure_set(v___f_3044_, 1, v_a_3043_);
lean_inc(v_a_3039_);
v___x_3045_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_3045_, 0, lean_box(0));
lean_closure_set(v___x_3045_, 1, lean_box(0));
lean_closure_set(v___x_3045_, 2, lean_box(0));
lean_closure_set(v___x_3045_, 3, v_a_3039_);
lean_closure_set(v___x_3045_, 4, v___f_3040_);
v___x_3046_ = lean_apply_2(v_inst_3041_, lean_box(0), v___x_3045_);
v___x_3047_ = lean_apply_4(v_toBind_3042_, lean_box(0), lean_box(0), v___x_3046_, v___f_3044_);
return v___x_3047_;
}
else
{
lean_object* v_toPure_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; 
lean_dec(v_a_3043_);
lean_dec(v_toBind_3042_);
lean_dec(v_inst_3041_);
lean_dec_ref(v___f_3040_);
v_toPure_3048_ = lean_ctor_get(v_toApplicative_3038_, 1);
lean_inc(v_toPure_3048_);
lean_dec_ref(v_toApplicative_3038_);
v___x_3049_ = lean_box(0);
v___x_3050_ = lean_apply_2(v_toPure_3048_, lean_box(0), v___x_3049_);
return v___x_3050_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4___boxed(lean_object* v_toApplicative_3051_, lean_object* v_a_3052_, lean_object* v___f_3053_, lean_object* v_inst_3054_, lean_object* v_toBind_3055_, lean_object* v_a_3056_){
_start:
{
lean_object* v_res_3057_; 
v_res_3057_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4(v_toApplicative_3051_, v_a_3052_, v___f_3053_, v_inst_3054_, v_toBind_3055_, v_a_3056_);
lean_dec(v_a_3052_);
return v_res_3057_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5(lean_object* v___f_3058_, lean_object* v_receiverId_3059_, lean_object* v___f_3060_, lean_object* v___f_3061_, lean_object* v_toApplicative_3062_, lean_object* v_a_3063_, lean_object* v_inst_3064_, lean_object* v_toBind_3065_, lean_object* v_inst_3066_, lean_object* v_inst_3067_, lean_object* v_a_3068_){
_start:
{
lean_object* v_receivers_3069_; lean_object* v___x_3070_; 
v_receivers_3069_ = lean_ctor_get(v_a_3068_, 7);
lean_inc_n(v_receivers_3069_, 2);
lean_dec_ref(v_a_3068_);
lean_inc(v_receiverId_3059_);
v___x_3070_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_3058_, v_receivers_3069_, v_receiverId_3059_);
if (lean_obj_tag(v___x_3070_) == 1)
{
lean_object* v_val_3071_; lean_object* v___f_3072_; lean_object* v___f_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; 
v_val_3071_ = lean_ctor_get(v___x_3070_, 0);
lean_inc(v_val_3071_);
lean_dec_ref_known(v___x_3070_, 1);
v___f_3072_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__3), 5, 4);
lean_closure_set(v___f_3072_, 0, v___f_3060_);
lean_closure_set(v___f_3072_, 1, v_receiverId_3059_);
lean_closure_set(v___f_3072_, 2, v___f_3061_);
lean_closure_set(v___f_3072_, 3, v_receivers_3069_);
lean_inc(v_toBind_3065_);
lean_inc(v_inst_3064_);
lean_inc(v_a_3063_);
v___f_3073_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_3073_, 0, v_toApplicative_3062_);
lean_closure_set(v___f_3073_, 1, v_a_3063_);
lean_closure_set(v___f_3073_, 2, v___f_3072_);
lean_closure_set(v___f_3073_, 3, v_inst_3064_);
lean_closure_set(v___f_3073_, 4, v_toBind_3065_);
v___x_3074_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___redArg(v_inst_3066_, v_inst_3064_, v_inst_3067_, v_val_3071_, v_a_3063_);
v___x_3075_ = lean_apply_4(v_toBind_3065_, lean_box(0), lean_box(0), v___x_3074_, v___f_3073_);
return v___x_3075_;
}
else
{
lean_object* v_toPure_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; 
lean_dec(v___x_3070_);
lean_dec(v_receivers_3069_);
lean_dec(v_inst_3067_);
lean_dec_ref(v_inst_3066_);
lean_dec(v_toBind_3065_);
lean_dec(v_inst_3064_);
lean_dec_ref(v___f_3061_);
lean_dec_ref(v___f_3060_);
lean_dec(v_receiverId_3059_);
v_toPure_3076_ = lean_ctor_get(v_toApplicative_3062_, 1);
lean_inc(v_toPure_3076_);
lean_dec_ref(v_toApplicative_3062_);
v___x_3077_ = lean_box(0);
v___x_3078_ = lean_apply_2(v_toPure_3076_, lean_box(0), v___x_3077_);
return v___x_3078_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5___boxed(lean_object* v___f_3079_, lean_object* v_receiverId_3080_, lean_object* v___f_3081_, lean_object* v___f_3082_, lean_object* v_toApplicative_3083_, lean_object* v_a_3084_, lean_object* v_inst_3085_, lean_object* v_toBind_3086_, lean_object* v_inst_3087_, lean_object* v_inst_3088_, lean_object* v_a_3089_){
_start:
{
lean_object* v_res_3090_; 
v_res_3090_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5(v___f_3079_, v_receiverId_3080_, v___f_3081_, v___f_3082_, v_toApplicative_3083_, v_a_3084_, v_inst_3085_, v_toBind_3086_, v_inst_3087_, v_inst_3088_, v_a_3089_);
lean_dec(v_a_3084_);
return v_res_3090_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(lean_object* v_inst_3093_, lean_object* v_inst_3094_, lean_object* v_inst_3095_, lean_object* v_receiverId_3096_, lean_object* v_a_3097_){
_start:
{
lean_object* v_toApplicative_3098_; lean_object* v_toBind_3099_; lean_object* v___f_3100_; lean_object* v___f_3101_; lean_object* v___f_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; 
v_toApplicative_3098_ = lean_ctor_get(v_inst_3093_, 0);
lean_inc_ref(v_toApplicative_3098_);
v_toBind_3099_ = lean_ctor_get(v_inst_3093_, 1);
lean_inc_n(v_toBind_3099_, 2);
v___f_3100_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0));
v___f_3101_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__1));
lean_inc(v_inst_3094_);
lean_inc_n(v_a_3097_, 2);
v___f_3102_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___lam__5___boxed), 11, 10);
lean_closure_set(v___f_3102_, 0, v___f_3100_);
lean_closure_set(v___f_3102_, 1, v_receiverId_3096_);
lean_closure_set(v___f_3102_, 2, v___f_3100_);
lean_closure_set(v___f_3102_, 3, v___f_3101_);
lean_closure_set(v___f_3102_, 4, v_toApplicative_3098_);
lean_closure_set(v___f_3102_, 5, v_a_3097_);
lean_closure_set(v___f_3102_, 6, v_inst_3094_);
lean_closure_set(v___f_3102_, 7, v_toBind_3099_);
lean_closure_set(v___f_3102_, 8, v_inst_3093_);
lean_closure_set(v___f_3102_, 9, v_inst_3095_);
v___x_3103_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3103_, 0, lean_box(0));
lean_closure_set(v___x_3103_, 1, lean_box(0));
lean_closure_set(v___x_3103_, 2, v_a_3097_);
v___x_3104_ = lean_apply_2(v_inst_3094_, lean_box(0), v___x_3103_);
v___x_3105_ = lean_apply_4(v_toBind_3099_, lean_box(0), lean_box(0), v___x_3104_, v___f_3102_);
return v___x_3105_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___boxed(lean_object* v_inst_3106_, lean_object* v_inst_3107_, lean_object* v_inst_3108_, lean_object* v_receiverId_3109_, lean_object* v_a_3110_){
_start:
{
lean_object* v_res_3111_; 
v_res_3111_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(v_inst_3106_, v_inst_3107_, v_inst_3108_, v_receiverId_3109_, v_a_3110_);
lean_dec(v_a_3110_);
return v_res_3111_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27(lean_object* v_m_3112_, lean_object* v_00_u03b1_3113_, lean_object* v_inst_3114_, lean_object* v_inst_3115_, lean_object* v_inst_3116_, lean_object* v_receiverId_3117_, lean_object* v_a_3118_){
_start:
{
lean_object* v___x_3119_; 
v___x_3119_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg(v_inst_3114_, v_inst_3115_, v_inst_3116_, v_receiverId_3117_, v_a_3118_);
return v___x_3119_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___boxed(lean_object* v_m_3120_, lean_object* v_00_u03b1_3121_, lean_object* v_inst_3122_, lean_object* v_inst_3123_, lean_object* v_inst_3124_, lean_object* v_receiverId_3125_, lean_object* v_a_3126_){
_start:
{
lean_object* v_res_3127_; 
v_res_3127_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27(v_m_3120_, v_00_u03b1_3121_, v_inst_3122_, v_inst_3123_, v_inst_3124_, v_receiverId_3125_, v_a_3126_);
lean_dec(v_a_3126_);
return v_res_3127_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(lean_object* v_k_3128_, lean_object* v_t_3129_){
_start:
{
if (!lean_is_scalar(v_t_3129_))
{
lean_object* v_size_3130_; lean_object* v_k_3131_; lean_object* v_v_3132_; lean_object* v_l_3133_; lean_object* v_r_3134_; lean_object* v___x_3136_; uint8_t v_isShared_3137_; uint8_t v_isSharedCheck_3153_; 
v_size_3130_ = lean_ctor_get(v_t_3129_, 0);
v_k_3131_ = lean_ctor_get(v_t_3129_, 1);
v_v_3132_ = lean_ctor_get(v_t_3129_, 2);
v_l_3133_ = lean_ctor_get(v_t_3129_, 3);
v_r_3134_ = lean_ctor_get(v_t_3129_, 4);
v_isSharedCheck_3153_ = !lean_is_exclusive(v_t_3129_);
if (v_isSharedCheck_3153_ == 0)
{
v___x_3136_ = v_t_3129_;
v_isShared_3137_ = v_isSharedCheck_3153_;
goto v_resetjp_3135_;
}
else
{
lean_inc(v_r_3134_);
lean_inc(v_l_3133_);
lean_inc(v_v_3132_);
lean_inc(v_k_3131_);
lean_inc(v_size_3130_);
lean_dec(v_t_3129_);
v___x_3136_ = lean_box(0);
v_isShared_3137_ = v_isSharedCheck_3153_;
goto v_resetjp_3135_;
}
v_resetjp_3135_:
{
uint8_t v___x_3138_; 
v___x_3138_ = lean_nat_dec_lt(v_k_3128_, v_k_3131_);
if (v___x_3138_ == 0)
{
uint8_t v___x_3139_; 
v___x_3139_ = lean_nat_dec_eq(v_k_3128_, v_k_3131_);
if (v___x_3139_ == 0)
{
lean_object* v___x_3140_; lean_object* v___x_3142_; 
v___x_3140_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_k_3128_, v_r_3134_);
if (v_isShared_3137_ == 0)
{
lean_ctor_set(v___x_3136_, 4, v___x_3140_);
v___x_3142_ = v___x_3136_;
goto v_reusejp_3141_;
}
else
{
lean_object* v_reuseFailAlloc_3143_; 
v_reuseFailAlloc_3143_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3143_, 0, v_size_3130_);
lean_ctor_set(v_reuseFailAlloc_3143_, 1, v_k_3131_);
lean_ctor_set(v_reuseFailAlloc_3143_, 2, v_v_3132_);
lean_ctor_set(v_reuseFailAlloc_3143_, 3, v_l_3133_);
lean_ctor_set(v_reuseFailAlloc_3143_, 4, v___x_3140_);
v___x_3142_ = v_reuseFailAlloc_3143_;
goto v_reusejp_3141_;
}
v_reusejp_3141_:
{
return v___x_3142_;
}
}
else
{
lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3147_; 
lean_dec(v_k_3131_);
v___x_3144_ = lean_unsigned_to_nat(1u);
v___x_3145_ = lean_nat_add(v_v_3132_, v___x_3144_);
lean_dec(v_v_3132_);
if (v_isShared_3137_ == 0)
{
lean_ctor_set(v___x_3136_, 2, v___x_3145_);
lean_ctor_set(v___x_3136_, 1, v_k_3128_);
v___x_3147_ = v___x_3136_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3148_; 
v_reuseFailAlloc_3148_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3148_, 0, v_size_3130_);
lean_ctor_set(v_reuseFailAlloc_3148_, 1, v_k_3128_);
lean_ctor_set(v_reuseFailAlloc_3148_, 2, v___x_3145_);
lean_ctor_set(v_reuseFailAlloc_3148_, 3, v_l_3133_);
lean_ctor_set(v_reuseFailAlloc_3148_, 4, v_r_3134_);
v___x_3147_ = v_reuseFailAlloc_3148_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
return v___x_3147_;
}
}
}
else
{
lean_object* v___x_3149_; lean_object* v___x_3151_; 
v___x_3149_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_k_3128_, v_l_3133_);
if (v_isShared_3137_ == 0)
{
lean_ctor_set(v___x_3136_, 3, v___x_3149_);
v___x_3151_ = v___x_3136_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v_size_3130_);
lean_ctor_set(v_reuseFailAlloc_3152_, 1, v_k_3131_);
lean_ctor_set(v_reuseFailAlloc_3152_, 2, v_v_3132_);
lean_ctor_set(v_reuseFailAlloc_3152_, 3, v___x_3149_);
lean_ctor_set(v_reuseFailAlloc_3152_, 4, v_r_3134_);
v___x_3151_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
return v___x_3151_;
}
}
}
}
else
{
lean_dec(v_k_3128_);
return v_t_3129_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(lean_object* v_slot_3154_, lean_object* v_next_3155_){
_start:
{
lean_object* v___x_3157_; lean_object* v_fst_3159_; lean_object* v_snd_3160_; lean_object* v_value_3162_; lean_object* v_pos_3163_; lean_object* v_remaining_3164_; uint8_t v___x_3165_; 
v___x_3157_ = lean_st_ref_take(v_slot_3154_);
v_value_3162_ = lean_ctor_get(v___x_3157_, 0);
v_pos_3163_ = lean_ctor_get(v___x_3157_, 1);
v_remaining_3164_ = lean_ctor_get(v___x_3157_, 2);
v___x_3165_ = lean_nat_dec_eq(v_next_3155_, v_pos_3163_);
if (v___x_3165_ == 0)
{
lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; 
v___x_3166_ = lean_box(0);
v___x_3167_ = lean_box(v___x_3165_);
v___x_3168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3168_, 0, v___x_3166_);
lean_ctor_set(v___x_3168_, 1, v___x_3167_);
v_fst_3159_ = v___x_3168_;
v_snd_3160_ = v___x_3157_;
goto v___jp_3158_;
}
else
{
lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3187_; 
lean_inc(v_remaining_3164_);
lean_inc(v_pos_3163_);
lean_inc(v_value_3162_);
v_isSharedCheck_3187_ = !lean_is_exclusive(v___x_3157_);
if (v_isSharedCheck_3187_ == 0)
{
lean_object* v_unused_3188_; lean_object* v_unused_3189_; lean_object* v_unused_3190_; 
v_unused_3188_ = lean_ctor_get(v___x_3157_, 2);
lean_dec(v_unused_3188_);
v_unused_3189_ = lean_ctor_get(v___x_3157_, 1);
lean_dec(v_unused_3189_);
v_unused_3190_ = lean_ctor_get(v___x_3157_, 0);
lean_dec(v_unused_3190_);
v___x_3170_ = v___x_3157_;
v_isShared_3171_ = v_isSharedCheck_3187_;
goto v_resetjp_3169_;
}
else
{
lean_dec(v___x_3157_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3187_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3172_; uint8_t v___x_3173_; 
v___x_3172_ = lean_unsigned_to_nat(1u);
v___x_3173_ = lean_nat_dec_eq(v_remaining_3164_, v___x_3172_);
if (v___x_3173_ == 0)
{
lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3178_; 
v___x_3174_ = lean_box(v___x_3173_);
lean_inc(v_value_3162_);
v___x_3175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3175_, 0, v_value_3162_);
lean_ctor_set(v___x_3175_, 1, v___x_3174_);
v___x_3176_ = lean_nat_sub(v_remaining_3164_, v___x_3172_);
lean_dec(v_remaining_3164_);
if (v_isShared_3171_ == 0)
{
lean_ctor_set(v___x_3170_, 2, v___x_3176_);
v___x_3178_ = v___x_3170_;
goto v_reusejp_3177_;
}
else
{
lean_object* v_reuseFailAlloc_3179_; 
v_reuseFailAlloc_3179_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3179_, 0, v_value_3162_);
lean_ctor_set(v_reuseFailAlloc_3179_, 1, v_pos_3163_);
lean_ctor_set(v_reuseFailAlloc_3179_, 2, v___x_3176_);
v___x_3178_ = v_reuseFailAlloc_3179_;
goto v_reusejp_3177_;
}
v_reusejp_3177_:
{
v_fst_3159_ = v___x_3175_;
v_snd_3160_ = v___x_3178_;
goto v___jp_3158_;
}
}
else
{
lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3185_; 
lean_dec(v_remaining_3164_);
v___x_3180_ = lean_box(v___x_3165_);
v___x_3181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3181_, 0, v_value_3162_);
lean_ctor_set(v___x_3181_, 1, v___x_3180_);
v___x_3182_ = lean_box(0);
v___x_3183_ = lean_unsigned_to_nat(0u);
if (v_isShared_3171_ == 0)
{
lean_ctor_set(v___x_3170_, 2, v___x_3183_);
lean_ctor_set(v___x_3170_, 0, v___x_3182_);
v___x_3185_ = v___x_3170_;
goto v_reusejp_3184_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v___x_3182_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v_pos_3163_);
lean_ctor_set(v_reuseFailAlloc_3186_, 2, v___x_3183_);
v___x_3185_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3184_;
}
v_reusejp_3184_:
{
v_fst_3159_ = v___x_3181_;
v_snd_3160_ = v___x_3185_;
goto v___jp_3158_;
}
}
}
}
v___jp_3158_:
{
lean_object* v___x_3161_; 
v___x_3161_ = lean_st_ref_put(v_slot_3154_, v_snd_3160_);
return v_fst_3159_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_slot_3191_, lean_object* v_next_3192_, lean_object* v___y_3193_){
_start:
{
lean_object* v_res_3194_; 
v_res_3194_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(v_slot_3191_, v_next_3192_);
lean_dec(v_next_3192_);
lean_dec(v_slot_3191_);
return v_res_3194_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(lean_object* v_a_3195_){
_start:
{
lean_object* v___x_3197_; lean_object* v_size_3198_; lean_object* v___x_3199_; uint8_t v___x_3200_; 
v___x_3197_ = lean_st_ref_get(v_a_3195_);
v_size_3198_ = lean_ctor_get(v___x_3197_, 3);
lean_inc(v_size_3198_);
lean_dec(v___x_3197_);
v___x_3199_ = lean_unsigned_to_nat(0u);
v___x_3200_ = lean_nat_dec_eq(v_size_3198_, v___x_3199_);
lean_dec(v_size_3198_);
return v___x_3200_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_a_3201_, lean_object* v___y_3202_){
_start:
{
uint8_t v_res_3203_; lean_object* v_r_3204_; 
v_res_3203_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(v_a_3201_);
lean_dec(v_a_3201_);
v_r_3204_ = lean_box(v_res_3203_);
return v_r_3204_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(lean_object* v_place_3205_, lean_object* v_a_3206_){
_start:
{
lean_object* v___x_3208_; lean_object* v_capacity_3209_; lean_object* v_buffer_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; 
v___x_3208_ = lean_st_ref_get(v_a_3206_);
v_capacity_3209_ = lean_ctor_get(v___x_3208_, 2);
lean_inc(v_capacity_3209_);
v_buffer_3210_ = lean_ctor_get(v___x_3208_, 4);
lean_inc_ref(v_buffer_3210_);
lean_dec(v___x_3208_);
v___x_3211_ = lean_nat_mod(v_place_3205_, v_capacity_3209_);
lean_dec(v_capacity_3209_);
v___x_3212_ = lean_array_fget(v_buffer_3210_, v___x_3211_);
lean_dec(v___x_3211_);
lean_dec_ref(v_buffer_3210_);
return v___x_3212_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_place_3213_, lean_object* v_a_3214_, lean_object* v___y_3215_){
_start:
{
lean_object* v_res_3216_; 
v_res_3216_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(v_place_3213_, v_a_3214_);
lean_dec(v_a_3214_);
lean_dec(v_place_3213_);
return v_res_3216_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(lean_object* v_next_3217_, lean_object* v_a_3218_){
_start:
{
lean_object* v___x_3220_; uint8_t v___x_3221_; 
v___x_3220_ = lean_st_ref_get(v_a_3218_);
v___x_3221_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(v_a_3218_);
if (v___x_3221_ == 0)
{
lean_object* v_capacity_3222_; uint8_t v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v_fst_3227_; lean_object* v_snd_3228_; lean_object* v_st_3230_; lean_object* v___y_3231_; 
v_capacity_3222_ = lean_ctor_get(v___x_3220_, 2);
v___x_3223_ = 1;
v___x_3224_ = lean_nat_mod(v_next_3217_, v_capacity_3222_);
v___x_3225_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(v___x_3224_, v_a_3218_);
lean_dec(v___x_3224_);
v___x_3226_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(v___x_3225_, v_next_3217_);
lean_dec(v___x_3225_);
v_fst_3227_ = lean_ctor_get(v___x_3226_, 0);
lean_inc(v_fst_3227_);
v_snd_3228_ = lean_ctor_get(v___x_3226_, 1);
lean_inc(v_snd_3228_);
lean_dec_ref(v___x_3226_);
if (lean_obj_tag(v_fst_3227_) == 1)
{
uint8_t v___x_3233_; 
v___x_3233_ = lean_unbox(v_snd_3228_);
lean_dec(v_snd_3228_);
if (v___x_3233_ == 0)
{
v_st_3230_ = v___x_3220_;
v___y_3231_ = v_a_3218_;
goto v___jp_3229_;
}
else
{
lean_object* v___x_3234_; lean_object* v_producers_3235_; lean_object* v_waiters_3236_; lean_object* v_capacity_3237_; lean_object* v_size_3238_; lean_object* v_buffer_3239_; lean_object* v_write_3240_; lean_object* v_read_3241_; lean_object* v_receivers_3242_; lean_object* v_nextId_3243_; uint8_t v_closed_3244_; lean_object* v_pos_3245_; lean_object* v___x_3246_; 
v___x_3234_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v___x_3220_);
v_producers_3235_ = lean_ctor_get(v___x_3234_, 0);
v_waiters_3236_ = lean_ctor_get(v___x_3234_, 1);
v_capacity_3237_ = lean_ctor_get(v___x_3234_, 2);
v_size_3238_ = lean_ctor_get(v___x_3234_, 3);
v_buffer_3239_ = lean_ctor_get(v___x_3234_, 4);
v_write_3240_ = lean_ctor_get(v___x_3234_, 5);
v_read_3241_ = lean_ctor_get(v___x_3234_, 6);
v_receivers_3242_ = lean_ctor_get(v___x_3234_, 7);
v_nextId_3243_ = lean_ctor_get(v___x_3234_, 8);
v_closed_3244_ = lean_ctor_get_uint8(v___x_3234_, sizeof(void*)*10);
v_pos_3245_ = lean_ctor_get(v___x_3234_, 9);
lean_inc_ref(v_producers_3235_);
v___x_3246_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_3235_);
if (lean_obj_tag(v___x_3246_) == 1)
{
lean_object* v___x_3248_; uint8_t v_isShared_3249_; uint8_t v_isSharedCheck_3258_; 
lean_inc(v_pos_3245_);
lean_inc(v_nextId_3243_);
lean_inc(v_receivers_3242_);
lean_inc(v_read_3241_);
lean_inc(v_write_3240_);
lean_inc_ref(v_buffer_3239_);
lean_inc(v_size_3238_);
lean_inc(v_capacity_3237_);
lean_inc_ref(v_waiters_3236_);
v_isSharedCheck_3258_ = !lean_is_exclusive(v___x_3234_);
if (v_isSharedCheck_3258_ == 0)
{
lean_object* v_unused_3259_; lean_object* v_unused_3260_; lean_object* v_unused_3261_; lean_object* v_unused_3262_; lean_object* v_unused_3263_; lean_object* v_unused_3264_; lean_object* v_unused_3265_; lean_object* v_unused_3266_; lean_object* v_unused_3267_; lean_object* v_unused_3268_; 
v_unused_3259_ = lean_ctor_get(v___x_3234_, 9);
lean_dec(v_unused_3259_);
v_unused_3260_ = lean_ctor_get(v___x_3234_, 8);
lean_dec(v_unused_3260_);
v_unused_3261_ = lean_ctor_get(v___x_3234_, 7);
lean_dec(v_unused_3261_);
v_unused_3262_ = lean_ctor_get(v___x_3234_, 6);
lean_dec(v_unused_3262_);
v_unused_3263_ = lean_ctor_get(v___x_3234_, 5);
lean_dec(v_unused_3263_);
v_unused_3264_ = lean_ctor_get(v___x_3234_, 4);
lean_dec(v_unused_3264_);
v_unused_3265_ = lean_ctor_get(v___x_3234_, 3);
lean_dec(v_unused_3265_);
v_unused_3266_ = lean_ctor_get(v___x_3234_, 2);
lean_dec(v_unused_3266_);
v_unused_3267_ = lean_ctor_get(v___x_3234_, 1);
lean_dec(v_unused_3267_);
v_unused_3268_ = lean_ctor_get(v___x_3234_, 0);
lean_dec(v_unused_3268_);
v___x_3248_ = v___x_3234_;
v_isShared_3249_ = v_isSharedCheck_3258_;
goto v_resetjp_3247_;
}
else
{
lean_dec(v___x_3234_);
v___x_3248_ = lean_box(0);
v_isShared_3249_ = v_isSharedCheck_3258_;
goto v_resetjp_3247_;
}
v_resetjp_3247_:
{
lean_object* v_val_3250_; lean_object* v_fst_3251_; lean_object* v_snd_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3256_; 
v_val_3250_ = lean_ctor_get(v___x_3246_, 0);
lean_inc(v_val_3250_);
lean_dec_ref_known(v___x_3246_, 1);
v_fst_3251_ = lean_ctor_get(v_val_3250_, 0);
lean_inc(v_fst_3251_);
v_snd_3252_ = lean_ctor_get(v_val_3250_, 1);
lean_inc(v_snd_3252_);
lean_dec(v_val_3250_);
v___x_3253_ = lean_box(v___x_3223_);
v___x_3254_ = lean_io_promise_resolve(v___x_3253_, v_fst_3251_);
lean_dec(v_fst_3251_);
if (v_isShared_3249_ == 0)
{
lean_ctor_set(v___x_3248_, 0, v_snd_3252_);
v___x_3256_ = v___x_3248_;
goto v_reusejp_3255_;
}
else
{
lean_object* v_reuseFailAlloc_3257_; 
v_reuseFailAlloc_3257_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3257_, 0, v_snd_3252_);
lean_ctor_set(v_reuseFailAlloc_3257_, 1, v_waiters_3236_);
lean_ctor_set(v_reuseFailAlloc_3257_, 2, v_capacity_3237_);
lean_ctor_set(v_reuseFailAlloc_3257_, 3, v_size_3238_);
lean_ctor_set(v_reuseFailAlloc_3257_, 4, v_buffer_3239_);
lean_ctor_set(v_reuseFailAlloc_3257_, 5, v_write_3240_);
lean_ctor_set(v_reuseFailAlloc_3257_, 6, v_read_3241_);
lean_ctor_set(v_reuseFailAlloc_3257_, 7, v_receivers_3242_);
lean_ctor_set(v_reuseFailAlloc_3257_, 8, v_nextId_3243_);
lean_ctor_set(v_reuseFailAlloc_3257_, 9, v_pos_3245_);
lean_ctor_set_uint8(v_reuseFailAlloc_3257_, sizeof(void*)*10, v_closed_3244_);
v___x_3256_ = v_reuseFailAlloc_3257_;
goto v_reusejp_3255_;
}
v_reusejp_3255_:
{
v_st_3230_ = v___x_3256_;
v___y_3231_ = v_a_3218_;
goto v___jp_3229_;
}
}
}
else
{
lean_dec(v___x_3246_);
v_st_3230_ = v___x_3234_;
v___y_3231_ = v_a_3218_;
goto v___jp_3229_;
}
}
}
else
{
lean_object* v___x_3269_; 
lean_dec(v_snd_3228_);
lean_dec(v_fst_3227_);
lean_dec(v___x_3220_);
v___x_3269_ = lean_box(0);
return v___x_3269_;
}
v___jp_3229_:
{
lean_object* v___x_3232_; 
v___x_3232_ = lean_st_ref_swap(v___y_3231_, v_st_3230_);
lean_dec(v___x_3232_);
return v_fst_3227_;
}
}
else
{
lean_object* v___x_3270_; 
lean_dec(v___x_3220_);
v___x_3270_ = lean_box(0);
return v___x_3270_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg___boxed(lean_object* v_next_3271_, lean_object* v_a_3272_, lean_object* v___y_3273_){
_start:
{
lean_object* v_res_3274_; 
v_res_3274_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(v_next_3271_, v_a_3272_);
lean_dec(v_a_3272_);
lean_dec(v_next_3271_);
return v_res_3274_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(lean_object* v_receiverId_3275_, lean_object* v_a_3276_){
_start:
{
lean_object* v___x_3278_; lean_object* v_receivers_3279_; lean_object* v___x_3280_; 
v___x_3278_ = lean_st_ref_get(v_a_3276_);
v_receivers_3279_ = lean_ctor_get(v___x_3278_, 7);
lean_inc(v_receivers_3279_);
lean_dec(v___x_3278_);
v___x_3280_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_3279_, v_receiverId_3275_);
if (lean_obj_tag(v___x_3280_) == 1)
{
lean_object* v_val_3281_; lean_object* v___x_3282_; 
v_val_3281_ = lean_ctor_get(v___x_3280_, 0);
lean_inc(v_val_3281_);
lean_dec_ref_known(v___x_3280_, 1);
v___x_3282_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(v_val_3281_, v_a_3276_);
lean_dec(v_val_3281_);
if (lean_obj_tag(v___x_3282_) == 1)
{
lean_object* v___x_3283_; lean_object* v_producers_3284_; lean_object* v_waiters_3285_; lean_object* v_capacity_3286_; lean_object* v_size_3287_; lean_object* v_buffer_3288_; lean_object* v_write_3289_; lean_object* v_read_3290_; lean_object* v_nextId_3291_; uint8_t v_closed_3292_; lean_object* v_pos_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3302_; 
v___x_3283_ = lean_st_ref_take(v_a_3276_);
v_producers_3284_ = lean_ctor_get(v___x_3283_, 0);
v_waiters_3285_ = lean_ctor_get(v___x_3283_, 1);
v_capacity_3286_ = lean_ctor_get(v___x_3283_, 2);
v_size_3287_ = lean_ctor_get(v___x_3283_, 3);
v_buffer_3288_ = lean_ctor_get(v___x_3283_, 4);
v_write_3289_ = lean_ctor_get(v___x_3283_, 5);
v_read_3290_ = lean_ctor_get(v___x_3283_, 6);
v_nextId_3291_ = lean_ctor_get(v___x_3283_, 8);
v_closed_3292_ = lean_ctor_get_uint8(v___x_3283_, sizeof(void*)*10);
v_pos_3293_ = lean_ctor_get(v___x_3283_, 9);
v_isSharedCheck_3302_ = !lean_is_exclusive(v___x_3283_);
if (v_isSharedCheck_3302_ == 0)
{
lean_object* v_unused_3303_; 
v_unused_3303_ = lean_ctor_get(v___x_3283_, 7);
lean_dec(v_unused_3303_);
v___x_3295_ = v___x_3283_;
v_isShared_3296_ = v_isSharedCheck_3302_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_pos_3293_);
lean_inc(v_nextId_3291_);
lean_inc(v_read_3290_);
lean_inc(v_write_3289_);
lean_inc(v_buffer_3288_);
lean_inc(v_size_3287_);
lean_inc(v_capacity_3286_);
lean_inc(v_waiters_3285_);
lean_inc(v_producers_3284_);
lean_dec(v___x_3283_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3302_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v___x_3297_; lean_object* v___x_3299_; 
v___x_3297_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_receiverId_3275_, v_receivers_3279_);
if (v_isShared_3296_ == 0)
{
lean_ctor_set(v___x_3295_, 7, v___x_3297_);
v___x_3299_ = v___x_3295_;
goto v_reusejp_3298_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v_producers_3284_);
lean_ctor_set(v_reuseFailAlloc_3301_, 1, v_waiters_3285_);
lean_ctor_set(v_reuseFailAlloc_3301_, 2, v_capacity_3286_);
lean_ctor_set(v_reuseFailAlloc_3301_, 3, v_size_3287_);
lean_ctor_set(v_reuseFailAlloc_3301_, 4, v_buffer_3288_);
lean_ctor_set(v_reuseFailAlloc_3301_, 5, v_write_3289_);
lean_ctor_set(v_reuseFailAlloc_3301_, 6, v_read_3290_);
lean_ctor_set(v_reuseFailAlloc_3301_, 7, v___x_3297_);
lean_ctor_set(v_reuseFailAlloc_3301_, 8, v_nextId_3291_);
lean_ctor_set(v_reuseFailAlloc_3301_, 9, v_pos_3293_);
lean_ctor_set_uint8(v_reuseFailAlloc_3301_, sizeof(void*)*10, v_closed_3292_);
v___x_3299_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3298_;
}
v_reusejp_3298_:
{
lean_object* v___x_3300_; 
v___x_3300_ = lean_st_ref_put(v_a_3276_, v___x_3299_);
return v___x_3282_;
}
}
}
else
{
lean_object* v___x_3304_; 
lean_dec(v___x_3282_);
lean_dec(v_receivers_3279_);
lean_dec(v_receiverId_3275_);
v___x_3304_ = lean_box(0);
return v___x_3304_;
}
}
else
{
lean_object* v___x_3305_; 
lean_dec(v___x_3280_);
lean_dec(v_receivers_3279_);
lean_dec(v_receiverId_3275_);
v___x_3305_ = lean_box(0);
return v___x_3305_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg___boxed(lean_object* v_receiverId_3306_, lean_object* v_a_3307_, lean_object* v___y_3308_){
_start:
{
lean_object* v_res_3309_; 
v_res_3309_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_receiverId_3306_, v_a_3307_);
lean_dec(v_a_3307_);
return v_res_3309_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0(lean_object* v_id_3310_, lean_object* v___y_3311_){
_start:
{
lean_object* v___x_3313_; 
v___x_3313_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_id_3310_, v___y_3311_);
return v___x_3313_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0___boxed(lean_object* v_id_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_){
_start:
{
lean_object* v_res_3317_; 
v_res_3317_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0(v_id_3314_, v___y_3315_);
lean_dec(v___y_3315_);
return v_res_3317_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(lean_object* v_ch_3318_){
_start:
{
lean_object* v_state_3320_; lean_object* v_id_3321_; lean_object* v___f_3322_; lean_object* v___x_3323_; 
v_state_3320_ = lean_ctor_get(v_ch_3318_, 0);
lean_inc_ref(v_state_3320_);
v_id_3321_ = lean_ctor_get(v_ch_3318_, 1);
lean_inc(v_id_3321_);
lean_dec_ref(v_ch_3318_);
v___f_3322_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3322_, 0, v_id_3321_);
v___x_3323_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_state_3320_, v___f_3322_);
return v___x_3323_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg___boxed(lean_object* v_ch_3324_, lean_object* v_a_3325_){
_start:
{
lean_object* v_res_3326_; 
v_res_3326_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_3324_);
return v_res_3326_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv(lean_object* v_00_u03b1_3327_, lean_object* v_ch_3328_){
_start:
{
lean_object* v___x_3330_; 
v___x_3330_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_3328_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___boxed(lean_object* v_00_u03b1_3331_, lean_object* v_ch_3332_, lean_object* v_a_3333_){
_start:
{
lean_object* v_res_3334_; 
v_res_3334_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv(v_00_u03b1_3331_, v_ch_3332_);
return v_res_3334_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0(lean_object* v_00_u03b1_3335_, lean_object* v_receiverId_3336_, lean_object* v_a_3337_){
_start:
{
lean_object* v___x_3339_; 
v___x_3339_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_receiverId_3336_, v_a_3337_);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___boxed(lean_object* v_00_u03b1_3340_, lean_object* v_receiverId_3341_, lean_object* v_a_3342_, lean_object* v___y_3343_){
_start:
{
lean_object* v_res_3344_; 
v_res_3344_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0(v_00_u03b1_3340_, v_receiverId_3341_, v_a_3342_);
lean_dec(v_a_3342_);
return v_res_3344_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3345_, lean_object* v_a_3346_){
_start:
{
uint8_t v___x_3348_; 
v___x_3348_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___redArg(v_a_3346_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3349_, lean_object* v_a_3350_, lean_object* v___y_3351_){
_start:
{
uint8_t v_res_3352_; lean_object* v_r_3353_; 
v_res_3352_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__1(v_00_u03b1_3349_, v_a_3350_);
lean_dec(v_a_3350_);
v_r_3353_ = lean_box(v_res_3352_);
return v_r_3353_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3354_, lean_object* v_place_3355_, lean_object* v_a_3356_){
_start:
{
lean_object* v___x_3358_; 
v___x_3358_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___redArg(v_place_3355_, v_a_3356_);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3359_, lean_object* v_place_3360_, lean_object* v_a_3361_, lean_object* v___y_3362_){
_start:
{
lean_object* v_res_3363_; 
v_res_3363_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__2(v_00_u03b1_3359_, v_place_3360_, v_a_3361_);
lean_dec(v_a_3361_);
lean_dec(v_place_3360_);
return v_res_3363_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_3364_, lean_object* v_slot_3365_, lean_object* v_next_3366_, lean_object* v_a_3367_){
_start:
{
lean_object* v___x_3369_; 
v___x_3369_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___redArg(v_slot_3365_, v_next_3366_);
return v___x_3369_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_3370_, lean_object* v_slot_3371_, lean_object* v_next_3372_, lean_object* v_a_3373_, lean_object* v___y_3374_){
_start:
{
lean_object* v_res_3375_; 
v_res_3375_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0_spec__3(v_00_u03b1_3370_, v_slot_3371_, v_next_3372_, v_a_3373_);
lean_dec(v_a_3373_);
lean_dec(v_next_3372_);
lean_dec(v_slot_3371_);
return v_res_3375_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0(lean_object* v_00_u03b1_3376_, lean_object* v_next_3377_, lean_object* v_a_3378_){
_start:
{
lean_object* v___x_3380_; 
v___x_3380_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___redArg(v_next_3377_, v_a_3378_);
return v___x_3380_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3381_, lean_object* v_next_3382_, lean_object* v_a_3383_, lean_object* v___y_3384_){
_start:
{
lean_object* v_res_3385_; 
v_res_3385_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__0(v_00_u03b1_3381_, v_next_3382_, v_a_3383_);
lean_dec(v_a_3383_);
lean_dec(v_next_3382_);
return v_res_3385_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(lean_object* v_k_3386_, lean_object* v_t_3387_){
_start:
{
if (!lean_is_scalar(v_t_3387_))
{
lean_object* v_k_3388_; lean_object* v_l_3389_; lean_object* v_r_3390_; uint8_t v___x_3391_; 
v_k_3388_ = lean_ctor_get(v_t_3387_, 1);
v_l_3389_ = lean_ctor_get(v_t_3387_, 3);
v_r_3390_ = lean_ctor_get(v_t_3387_, 4);
v___x_3391_ = lean_nat_dec_lt(v_k_3386_, v_k_3388_);
if (v___x_3391_ == 0)
{
uint8_t v___x_3392_; 
v___x_3392_ = lean_nat_dec_eq(v_k_3386_, v_k_3388_);
if (v___x_3392_ == 0)
{
v_t_3387_ = v_r_3390_;
goto _start;
}
else
{
return v___x_3392_;
}
}
else
{
v_t_3387_ = v_l_3389_;
goto _start;
}
}
else
{
uint8_t v___x_3395_; 
v___x_3395_ = 0;
return v___x_3395_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg___boxed(lean_object* v_k_3396_, lean_object* v_t_3397_){
_start:
{
uint8_t v_res_3398_; lean_object* v_r_3399_; 
v_res_3398_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(v_k_3396_, v_t_3397_);
lean_dec(v_t_3397_);
lean_dec(v_k_3396_);
v_r_3399_ = lean_box(v_res_3398_);
return v_r_3399_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0(void){
_start:
{
lean_object* v___x_3400_; lean_object* v___x_3401_; 
v___x_3400_ = lean_box(0);
v___x_3401_ = lean_task_pure(v___x_3400_);
return v___x_3401_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1(lean_object* v_id_3402_, lean_object* v___f_3403_, lean_object* v___y_3404_){
_start:
{
lean_object* v___x_3406_; lean_object* v_receivers_3407_; uint8_t v___x_3408_; 
v___x_3406_ = lean_st_ref_get(v___y_3404_);
v_receivers_3407_ = lean_ctor_get(v___x_3406_, 7);
lean_inc(v_receivers_3407_);
lean_dec(v___x_3406_);
v___x_3408_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(v_id_3402_, v_receivers_3407_);
lean_dec(v_receivers_3407_);
if (v___x_3408_ == 0)
{
lean_object* v___x_3409_; 
lean_dec_ref(v___f_3403_);
lean_dec(v_id_3402_);
v___x_3409_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0);
return v___x_3409_;
}
else
{
lean_object* v___x_3410_; 
lean_inc(v_id_3402_);
v___x_3410_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0___redArg(v_id_3402_, v___y_3404_);
if (lean_obj_tag(v___x_3410_) == 1)
{
lean_object* v___x_3411_; 
lean_dec_ref(v___f_3403_);
lean_dec(v_id_3402_);
v___x_3411_ = lean_task_pure(v___x_3410_);
return v___x_3411_;
}
else
{
lean_object* v___x_3412_; uint8_t v_closed_3413_; 
lean_dec(v___x_3410_);
v___x_3412_ = lean_st_ref_get(v___y_3404_);
v_closed_3413_ = lean_ctor_get_uint8(v___x_3412_, sizeof(void*)*10);
lean_dec(v___x_3412_);
if (v_closed_3413_ == 0)
{
lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v_producers_3416_; lean_object* v_waiters_3417_; lean_object* v_capacity_3418_; lean_object* v_size_3419_; lean_object* v_buffer_3420_; lean_object* v_write_3421_; lean_object* v_read_3422_; lean_object* v_receivers_3423_; lean_object* v_nextId_3424_; uint8_t v_closed_3425_; lean_object* v_pos_3426_; lean_object* v___x_3428_; uint8_t v_isShared_3429_; uint8_t v_isSharedCheck_3440_; 
v___x_3414_ = lean_io_promise_new();
v___x_3415_ = lean_st_ref_take(v___y_3404_);
v_producers_3416_ = lean_ctor_get(v___x_3415_, 0);
v_waiters_3417_ = lean_ctor_get(v___x_3415_, 1);
v_capacity_3418_ = lean_ctor_get(v___x_3415_, 2);
v_size_3419_ = lean_ctor_get(v___x_3415_, 3);
v_buffer_3420_ = lean_ctor_get(v___x_3415_, 4);
v_write_3421_ = lean_ctor_get(v___x_3415_, 5);
v_read_3422_ = lean_ctor_get(v___x_3415_, 6);
v_receivers_3423_ = lean_ctor_get(v___x_3415_, 7);
v_nextId_3424_ = lean_ctor_get(v___x_3415_, 8);
v_closed_3425_ = lean_ctor_get_uint8(v___x_3415_, sizeof(void*)*10);
v_pos_3426_ = lean_ctor_get(v___x_3415_, 9);
v_isSharedCheck_3440_ = !lean_is_exclusive(v___x_3415_);
if (v_isSharedCheck_3440_ == 0)
{
v___x_3428_ = v___x_3415_;
v_isShared_3429_ = v_isSharedCheck_3440_;
goto v_resetjp_3427_;
}
else
{
lean_inc(v_pos_3426_);
lean_inc(v_nextId_3424_);
lean_inc(v_receivers_3423_);
lean_inc(v_read_3422_);
lean_inc(v_write_3421_);
lean_inc(v_buffer_3420_);
lean_inc(v_size_3419_);
lean_inc(v_capacity_3418_);
lean_inc(v_waiters_3417_);
lean_inc(v_producers_3416_);
lean_dec(v___x_3415_);
v___x_3428_ = lean_box(0);
v_isShared_3429_ = v_isSharedCheck_3440_;
goto v_resetjp_3427_;
}
v_resetjp_3427_:
{
lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3434_; 
v___x_3430_ = lean_box(0);
lean_inc(v___x_3414_);
v___x_3431_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3431_, 0, v___x_3414_);
lean_ctor_set(v___x_3431_, 1, v___x_3430_);
lean_ctor_set(v___x_3431_, 2, v_id_3402_);
v___x_3432_ = l_Std_Queue_enqueue___redArg(v___x_3431_, v_waiters_3417_);
if (v_isShared_3429_ == 0)
{
lean_ctor_set(v___x_3428_, 1, v___x_3432_);
v___x_3434_ = v___x_3428_;
goto v_reusejp_3433_;
}
else
{
lean_object* v_reuseFailAlloc_3439_; 
v_reuseFailAlloc_3439_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3439_, 0, v_producers_3416_);
lean_ctor_set(v_reuseFailAlloc_3439_, 1, v___x_3432_);
lean_ctor_set(v_reuseFailAlloc_3439_, 2, v_capacity_3418_);
lean_ctor_set(v_reuseFailAlloc_3439_, 3, v_size_3419_);
lean_ctor_set(v_reuseFailAlloc_3439_, 4, v_buffer_3420_);
lean_ctor_set(v_reuseFailAlloc_3439_, 5, v_write_3421_);
lean_ctor_set(v_reuseFailAlloc_3439_, 6, v_read_3422_);
lean_ctor_set(v_reuseFailAlloc_3439_, 7, v_receivers_3423_);
lean_ctor_set(v_reuseFailAlloc_3439_, 8, v_nextId_3424_);
lean_ctor_set(v_reuseFailAlloc_3439_, 9, v_pos_3426_);
lean_ctor_set_uint8(v_reuseFailAlloc_3439_, sizeof(void*)*10, v_closed_3425_);
v___x_3434_ = v_reuseFailAlloc_3439_;
goto v_reusejp_3433_;
}
v_reusejp_3433_:
{
lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; 
v___x_3435_ = lean_st_ref_put(v___y_3404_, v___x_3434_);
v___x_3436_ = lean_io_promise_result_opt(v___x_3414_);
lean_dec(v___x_3414_);
v___x_3437_ = lean_unsigned_to_nat(0u);
v___x_3438_ = lean_io_bind_task(v___x_3436_, v___f_3403_, v___x_3437_, v_closed_3413_);
return v___x_3438_;
}
}
}
else
{
lean_object* v___x_3441_; 
lean_dec_ref(v___f_3403_);
lean_dec(v_id_3402_);
v___x_3441_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0);
return v___x_3441_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___boxed(lean_object* v_id_3442_, lean_object* v___f_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_){
_start:
{
lean_object* v_res_3446_; 
v_res_3446_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1(v_id_3442_, v___f_3443_, v___y_3444_);
lean_dec(v___y_3444_);
return v_res_3446_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0(lean_object* v_ch_3447_, lean_object* v_res_3448_){
_start:
{
if (!lean_is_scalar(v_res_3448_))
{
lean_object* v_val_3452_; uint8_t v___x_3453_; 
v_val_3452_ = lean_ctor_get(v_res_3448_, 0);
v___x_3453_ = lean_unbox(v_val_3452_);
if (v___x_3453_ == 0)
{
lean_dec_ref(v_ch_3447_);
goto v___jp_3450_;
}
else
{
lean_object* v___x_3454_; 
v___x_3454_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3447_);
return v___x_3454_;
}
}
else
{
lean_dec_ref(v_ch_3447_);
goto v___jp_3450_;
}
v___jp_3450_:
{
lean_object* v___x_3451_; 
v___x_3451_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___closed__0);
return v___x_3451_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0___boxed(lean_object* v_ch_3455_, lean_object* v_res_3456_, lean_object* v___y_3457_){
_start:
{
lean_object* v_res_3458_; 
v_res_3458_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0(v_ch_3455_, v_res_3456_);
lean_dec(v_res_3456_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(lean_object* v_ch_3459_){
_start:
{
lean_object* v_state_3461_; lean_object* v_id_3462_; lean_object* v___f_3463_; lean_object* v___f_3464_; lean_object* v___x_3465_; 
v_state_3461_ = lean_ctor_get(v_ch_3459_, 0);
lean_inc_ref(v_state_3461_);
v_id_3462_ = lean_ctor_get(v_ch_3459_, 1);
lean_inc(v_id_3462_);
v___f_3463_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3463_, 0, v_ch_3459_);
v___f_3464_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_3464_, 0, v_id_3462_);
lean_closure_set(v___f_3464_, 1, v___f_3463_);
v___x_3465_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_trySend_spec__0___redArg(v_state_3461_, v___f_3464_);
return v___x_3465_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg___boxed(lean_object* v_ch_3466_, lean_object* v_a_3467_){
_start:
{
lean_object* v_res_3468_; 
v_res_3468_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3466_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv(lean_object* v_00_u03b1_3469_, lean_object* v_ch_3470_){
_start:
{
lean_object* v___x_3472_; 
v___x_3472_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3470_);
return v___x_3472_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___boxed(lean_object* v_00_u03b1_3473_, lean_object* v_ch_3474_, lean_object* v_a_3475_){
_start:
{
lean_object* v_res_3476_; 
v_res_3476_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv(v_00_u03b1_3473_, v_ch_3474_);
return v_res_3476_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0(lean_object* v_00_u03b2_3477_, lean_object* v_k_3478_, lean_object* v_t_3479_){
_start:
{
uint8_t v___x_3480_; 
v___x_3480_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___redArg(v_k_3478_, v_t_3479_);
return v___x_3480_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0___boxed(lean_object* v_00_u03b2_3481_, lean_object* v_k_3482_, lean_object* v_t_3483_){
_start:
{
uint8_t v_res_3484_; lean_object* v_r_3485_; 
v_res_3484_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv_spec__0(v_00_u03b2_3481_, v_k_3482_, v_t_3483_);
lean_dec(v_t_3483_);
lean_dec(v_k_3482_);
v_r_3485_ = lean_box(v_res_3484_);
return v_r_3485_;
}
}
static lean_object* _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3486_; lean_object* v___x_3487_; 
v___x_3486_ = lean_box(0);
v___x_3487_ = lean_task_pure(v___x_3486_);
return v___x_3487_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0(lean_object* v_f_3488_, lean_object* v_ch_3489_, lean_object* v_prio_3490_, lean_object* v_x_3491_){
_start:
{
if (!lean_is_scalar(v_x_3491_))
{
lean_object* v_val_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; 
v_val_3494_ = lean_ctor_get(v_x_3491_, 0);
lean_inc(v_val_3494_);
lean_dec_ref_known(v_x_3491_, 1);
lean_inc_ref(v_f_3488_);
v___x_3495_ = lean_apply_2(v_f_3488_, v_val_3494_, lean_box(0));
v___x_3496_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_3488_, v_ch_3489_, v_prio_3490_);
return v___x_3496_;
}
else
{
lean_object* v___x_3493_; 
lean_dec(v_prio_3490_);
lean_dec_ref(v_ch_3489_);
lean_dec_ref(v_f_3488_);
v___x_3493_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0, &l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___closed__0);
return v___x_3493_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___boxed(lean_object* v_f_3497_, lean_object* v_ch_3498_, lean_object* v_prio_3499_, lean_object* v_x_3500_, lean_object* v___y_3501_){
_start:
{
lean_object* v_res_3502_; 
v_res_3502_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0(v_f_3497_, v_ch_3498_, v_prio_3499_, v_x_3500_);
return v_res_3502_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(lean_object* v_f_3503_, lean_object* v_ch_3504_, lean_object* v_prio_3505_){
_start:
{
lean_object* v___f_3507_; lean_object* v___x_3508_; uint8_t v___x_3509_; lean_object* v___x_3510_; 
lean_inc(v_prio_3505_);
lean_inc_ref(v_ch_3504_);
v___f_3507_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_3507_, 0, v_f_3503_);
lean_closure_set(v___f_3507_, 1, v_ch_3504_);
lean_closure_set(v___f_3507_, 2, v_prio_3505_);
v___x_3508_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_3504_);
v___x_3509_ = 0;
v___x_3510_ = lean_io_bind_task(v___x_3508_, v___f_3507_, v_prio_3505_, v___x_3509_);
return v___x_3510_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg___boxed(lean_object* v_f_3511_, lean_object* v_ch_3512_, lean_object* v_prio_3513_, lean_object* v_a_3514_){
_start:
{
lean_object* v_res_3515_; 
v_res_3515_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_3511_, v_ch_3512_, v_prio_3513_);
return v_res_3515_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync(lean_object* v_00_u03b1_3516_, lean_object* v_f_3517_, lean_object* v_ch_3518_, lean_object* v_prio_3519_){
_start:
{
lean_object* v___x_3521_; 
v___x_3521_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_3517_, v_ch_3518_, v_prio_3519_);
return v___x_3521_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___boxed(lean_object* v_00_u03b1_3522_, lean_object* v_f_3523_, lean_object* v_ch_3524_, lean_object* v_prio_3525_, lean_object* v_a_3526_){
_start:
{
lean_object* v_res_3527_; 
v_res_3527_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync(v_00_u03b1_3522_, v_f_3523_, v_ch_3524_, v_prio_3525_);
return v_res_3527_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1(lean_object* v_toApplicative_3528_, lean_object* v_val_3529_, lean_object* v_a_3530_){
_start:
{
lean_object* v_pos_3531_; lean_object* v_toPure_3532_; uint8_t v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; 
v_pos_3531_ = lean_ctor_get(v_a_3530_, 1);
v_toPure_3532_ = lean_ctor_get(v_toApplicative_3528_, 1);
lean_inc(v_toPure_3532_);
lean_dec_ref(v_toApplicative_3528_);
v___x_3533_ = lean_nat_dec_eq(v_pos_3531_, v_val_3529_);
v___x_3534_ = lean_box(v___x_3533_);
v___x_3535_ = lean_apply_2(v_toPure_3532_, lean_box(0), v___x_3534_);
return v___x_3535_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1___boxed(lean_object* v_toApplicative_3536_, lean_object* v_val_3537_, lean_object* v_a_3538_){
_start:
{
lean_object* v_res_3539_; 
v_res_3539_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1(v_toApplicative_3536_, v_val_3537_, v_a_3538_);
lean_dec_ref(v_a_3538_);
lean_dec(v_val_3537_);
return v_res_3539_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__0(lean_object* v_inst_3540_, lean_object* v_toBind_3541_, lean_object* v___f_3542_, lean_object* v_a_3543_){
_start:
{
lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; 
v___x_3544_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3544_, 0, lean_box(0));
lean_closure_set(v___x_3544_, 1, lean_box(0));
lean_closure_set(v___x_3544_, 2, v_a_3543_);
v___x_3545_ = lean_apply_2(v_inst_3540_, lean_box(0), v___x_3544_);
v___x_3546_ = lean_apply_4(v_toBind_3541_, lean_box(0), lean_box(0), v___x_3545_, v___f_3542_);
return v___x_3546_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2(lean_object* v___f_3547_, lean_object* v_receiverId_3548_, lean_object* v_toApplicative_3549_, lean_object* v_inst_3550_, lean_object* v_toBind_3551_, lean_object* v_inst_3552_, lean_object* v_a_3553_, lean_object* v_a_3554_){
_start:
{
lean_object* v_capacity_3555_; lean_object* v_size_3556_; lean_object* v_receivers_3557_; uint8_t v_closed_3558_; uint8_t v___x_3559_; 
v_capacity_3555_ = lean_ctor_get(v_a_3554_, 2);
lean_inc(v_capacity_3555_);
v_size_3556_ = lean_ctor_get(v_a_3554_, 3);
lean_inc(v_size_3556_);
v_receivers_3557_ = lean_ctor_get(v_a_3554_, 7);
lean_inc(v_receivers_3557_);
v_closed_3558_ = lean_ctor_get_uint8(v_a_3554_, sizeof(void*)*10);
lean_dec_ref(v_a_3554_);
v___x_3559_ = 1;
if (v_closed_3558_ == 0)
{
lean_object* v___x_3560_; 
v___x_3560_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_3547_, v_receivers_3557_, v_receiverId_3548_);
if (lean_obj_tag(v___x_3560_) == 1)
{
lean_object* v_val_3561_; lean_object* v___x_3562_; uint8_t v___x_3563_; 
v_val_3561_ = lean_ctor_get(v___x_3560_, 0);
lean_inc(v_val_3561_);
lean_dec_ref_known(v___x_3560_, 1);
v___x_3562_ = lean_unsigned_to_nat(0u);
v___x_3563_ = lean_nat_dec_eq(v_size_3556_, v___x_3562_);
lean_dec(v_size_3556_);
if (v___x_3563_ == 0)
{
lean_object* v___f_3564_; lean_object* v___f_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
lean_inc(v_val_3561_);
v___f_3564_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_3564_, 0, v_toApplicative_3549_);
lean_closure_set(v___f_3564_, 1, v_val_3561_);
lean_inc(v_toBind_3551_);
lean_inc(v_inst_3550_);
v___f_3565_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__0), 4, 3);
lean_closure_set(v___f_3565_, 0, v_inst_3550_);
lean_closure_set(v___f_3565_, 1, v_toBind_3551_);
lean_closure_set(v___f_3565_, 2, v___f_3564_);
v___x_3566_ = lean_nat_mod(v_val_3561_, v_capacity_3555_);
lean_dec(v_capacity_3555_);
lean_dec(v_val_3561_);
v___x_3567_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___redArg(v_inst_3552_, v_inst_3550_, v___x_3566_, v_a_3553_);
v___x_3568_ = lean_apply_4(v_toBind_3551_, lean_box(0), lean_box(0), v___x_3567_, v___f_3565_);
return v___x_3568_;
}
else
{
lean_object* v_toPure_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; 
lean_dec(v_val_3561_);
lean_dec(v_capacity_3555_);
lean_dec_ref(v_inst_3552_);
lean_dec(v_toBind_3551_);
lean_dec(v_inst_3550_);
v_toPure_3569_ = lean_ctor_get(v_toApplicative_3549_, 1);
lean_inc(v_toPure_3569_);
lean_dec_ref(v_toApplicative_3549_);
v___x_3570_ = lean_box(v_closed_3558_);
v___x_3571_ = lean_apply_2(v_toPure_3569_, lean_box(0), v___x_3570_);
return v___x_3571_;
}
}
else
{
lean_object* v_toPure_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; 
lean_dec(v___x_3560_);
lean_dec(v_size_3556_);
lean_dec(v_capacity_3555_);
lean_dec_ref(v_inst_3552_);
lean_dec(v_toBind_3551_);
lean_dec(v_inst_3550_);
v_toPure_3572_ = lean_ctor_get(v_toApplicative_3549_, 1);
lean_inc(v_toPure_3572_);
lean_dec_ref(v_toApplicative_3549_);
v___x_3573_ = lean_box(v___x_3559_);
v___x_3574_ = lean_apply_2(v_toPure_3572_, lean_box(0), v___x_3573_);
return v___x_3574_;
}
}
else
{
lean_object* v_toPure_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; 
lean_dec(v_receivers_3557_);
lean_dec(v_size_3556_);
lean_dec(v_capacity_3555_);
lean_dec_ref(v_inst_3552_);
lean_dec(v_toBind_3551_);
lean_dec(v_inst_3550_);
lean_dec(v_receiverId_3548_);
lean_dec_ref(v___f_3547_);
v_toPure_3575_ = lean_ctor_get(v_toApplicative_3549_, 1);
lean_inc(v_toPure_3575_);
lean_dec_ref(v_toApplicative_3549_);
v___x_3576_ = lean_box(v___x_3559_);
v___x_3577_ = lean_apply_2(v_toPure_3575_, lean_box(0), v___x_3576_);
return v___x_3577_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed(lean_object* v___f_3578_, lean_object* v_receiverId_3579_, lean_object* v_toApplicative_3580_, lean_object* v_inst_3581_, lean_object* v_toBind_3582_, lean_object* v_inst_3583_, lean_object* v_a_3584_, lean_object* v_a_3585_){
_start:
{
lean_object* v_res_3586_; 
v_res_3586_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2(v___f_3578_, v_receiverId_3579_, v_toApplicative_3580_, v_inst_3581_, v_toBind_3582_, v_inst_3583_, v_a_3584_, v_a_3585_);
lean_dec(v_a_3584_);
return v_res_3586_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg(lean_object* v_inst_3587_, lean_object* v_inst_3588_, lean_object* v_receiverId_3589_, lean_object* v_a_3590_){
_start:
{
lean_object* v_toApplicative_3591_; lean_object* v_toBind_3592_; lean_object* v___f_3593_; lean_object* v___f_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; 
v_toApplicative_3591_ = lean_ctor_get(v_inst_3587_, 0);
lean_inc_ref(v_toApplicative_3591_);
v_toBind_3592_ = lean_ctor_get(v_inst_3587_, 1);
lean_inc_n(v_toBind_3592_, 2);
v___f_3593_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0));
lean_inc_n(v_a_3590_, 2);
lean_inc(v_inst_3588_);
v___f_3594_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_3594_, 0, v___f_3593_);
lean_closure_set(v___f_3594_, 1, v_receiverId_3589_);
lean_closure_set(v___f_3594_, 2, v_toApplicative_3591_);
lean_closure_set(v___f_3594_, 3, v_inst_3588_);
lean_closure_set(v___f_3594_, 4, v_toBind_3592_);
lean_closure_set(v___f_3594_, 5, v_inst_3587_);
lean_closure_set(v___f_3594_, 6, v_a_3590_);
v___x_3595_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3595_, 0, lean_box(0));
lean_closure_set(v___x_3595_, 1, lean_box(0));
lean_closure_set(v___x_3595_, 2, v_a_3590_);
v___x_3596_ = lean_apply_2(v_inst_3588_, lean_box(0), v___x_3595_);
v___x_3597_ = lean_apply_4(v_toBind_3592_, lean_box(0), lean_box(0), v___x_3596_, v___f_3594_);
return v___x_3597_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___boxed(lean_object* v_inst_3598_, lean_object* v_inst_3599_, lean_object* v_receiverId_3600_, lean_object* v_a_3601_){
_start:
{
lean_object* v_res_3602_; 
v_res_3602_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg(v_inst_3598_, v_inst_3599_, v_receiverId_3600_, v_a_3601_);
lean_dec(v_a_3601_);
return v_res_3602_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27(lean_object* v_m_3603_, lean_object* v_00_u03b1_3604_, lean_object* v_inst_3605_, lean_object* v_inst_3606_, lean_object* v_inst_3607_, lean_object* v_inst_3608_, lean_object* v_receiverId_3609_, lean_object* v_a_3610_){
_start:
{
lean_object* v_toApplicative_3611_; lean_object* v_toBind_3612_; lean_object* v___f_3613_; lean_object* v___f_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; 
v_toApplicative_3611_ = lean_ctor_get(v_inst_3605_, 0);
lean_inc_ref(v_toApplicative_3611_);
v_toBind_3612_ = lean_ctor_get(v_inst_3605_, 1);
lean_inc_n(v_toBind_3612_, 2);
v___f_3613_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___redArg___closed__0));
lean_inc_n(v_a_3610_, 2);
lean_inc(v_inst_3606_);
v___f_3614_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___redArg___lam__2___boxed), 8, 7);
lean_closure_set(v___f_3614_, 0, v___f_3613_);
lean_closure_set(v___f_3614_, 1, v_receiverId_3609_);
lean_closure_set(v___f_3614_, 2, v_toApplicative_3611_);
lean_closure_set(v___f_3614_, 3, v_inst_3606_);
lean_closure_set(v___f_3614_, 4, v_toBind_3612_);
lean_closure_set(v___f_3614_, 5, v_inst_3605_);
lean_closure_set(v___f_3614_, 6, v_a_3610_);
v___x_3615_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3615_, 0, lean_box(0));
lean_closure_set(v___x_3615_, 1, lean_box(0));
lean_closure_set(v___x_3615_, 2, v_a_3610_);
v___x_3616_ = lean_apply_2(v_inst_3606_, lean_box(0), v___x_3615_);
v___x_3617_ = lean_apply_4(v_toBind_3612_, lean_box(0), lean_box(0), v___x_3616_, v___f_3614_);
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27___boxed(lean_object* v_m_3618_, lean_object* v_00_u03b1_3619_, lean_object* v_inst_3620_, lean_object* v_inst_3621_, lean_object* v_inst_3622_, lean_object* v_inst_3623_, lean_object* v_receiverId_3624_, lean_object* v_a_3625_){
_start:
{
lean_object* v_res_3626_; 
v_res_3626_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvReady_x27(v_m_3618_, v_00_u03b1_3619_, v_inst_3620_, v_inst_3621_, v_inst_3622_, v_inst_3623_, v_receiverId_3624_, v_a_3625_);
lean_dec(v_a_3625_);
lean_dec(v_inst_3623_);
lean_dec(v_inst_3622_);
return v_res_3626_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(lean_object* v_w_3629_, lean_object* v_lose_3630_){
_start:
{
lean_object* v_finished_3632_; lean_object* v_promise_3633_; lean_object* v___x_3634_; uint8_t v___y_3636_; uint8_t v___x_3644_; 
v_finished_3632_ = lean_ctor_get(v_w_3629_, 0);
v_promise_3633_ = lean_ctor_get(v_w_3629_, 1);
v___x_3634_ = lean_st_ref_take(v_finished_3632_);
v___x_3644_ = lean_unbox(v___x_3634_);
lean_dec(v___x_3634_);
if (v___x_3644_ == 0)
{
uint8_t v___x_3645_; 
v___x_3645_ = 1;
v___y_3636_ = v___x_3645_;
goto v___jp_3635_;
}
else
{
uint8_t v___x_3646_; 
v___x_3646_ = 0;
v___y_3636_ = v___x_3646_;
goto v___jp_3635_;
}
v___jp_3635_:
{
uint8_t v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; 
v___x_3637_ = 1;
v___x_3638_ = lean_box(v___x_3637_);
v___x_3639_ = lean_st_ref_put(v_finished_3632_, v___x_3638_);
if (v___y_3636_ == 0)
{
lean_object* v___x_3640_; 
v___x_3640_ = lean_apply_1(v_lose_3630_, lean_box(0));
return v___x_3640_;
}
else
{
lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; 
lean_dec_ref(v_lose_3630_);
v___x_3641_ = ((lean_object*)(l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___closed__0));
v___x_3642_ = lean_io_promise_resolve(v___x_3641_, v_promise_3633_);
v___x_3643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3643_, 0, v___x_3642_);
return v___x_3643_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg___boxed(lean_object* v_w_3647_, lean_object* v_lose_3648_, lean_object* v___y_3649_){
_start:
{
lean_object* v_res_3650_; 
v_res_3650_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(v_w_3647_, v_lose_3648_);
lean_dec_ref(v_w_3647_);
return v_res_3650_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0(lean_object* v_00_u03b1_3651_, lean_object* v_w_3652_, lean_object* v_lose_3653_){
_start:
{
lean_object* v___x_3655_; 
v___x_3655_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(v_w_3652_, v_lose_3653_);
return v___x_3655_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___boxed(lean_object* v_00_u03b1_3656_, lean_object* v_w_3657_, lean_object* v_lose_3658_, lean_object* v___y_3659_){
_start:
{
lean_object* v_res_3660_; 
v_res_3660_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0(v_00_u03b1_3656_, v_w_3657_, v_lose_3658_);
lean_dec_ref(v_w_3657_);
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(lean_object* v_receiverId_3661_, lean_object* v_a_3662_){
_start:
{
lean_object* v___x_3664_; lean_object* v_receivers_3665_; lean_object* v___x_3666_; 
v___x_3664_ = lean_st_ref_get(v_a_3662_);
v_receivers_3665_ = lean_ctor_get(v___x_3664_, 7);
lean_inc(v_receivers_3665_);
lean_dec(v___x_3664_);
v___x_3666_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_3665_, v_receiverId_3661_);
if (lean_obj_tag(v___x_3666_) == 1)
{
lean_object* v_val_3667_; lean_object* v___x_3668_; 
v_val_3667_ = lean_ctor_get(v___x_3666_, 0);
lean_inc(v_val_3667_);
lean_dec_ref_known(v___x_3666_, 1);
v___x_3668_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0___redArg(v_val_3667_, v_a_3662_);
lean_dec(v_val_3667_);
if (lean_ptr_tag(v___x_3668_) == 0)
{
lean_object* v_a_3669_; lean_object* v___x_3671_; uint8_t v_isShared_3672_; uint8_t v_isSharedCheck_3701_; 
v_a_3669_ = lean_ctor_get(v___x_3668_, 0);
v_isSharedCheck_3701_ = !lean_is_exclusive(v___x_3668_);
if (v_isSharedCheck_3701_ == 0)
{
v___x_3671_ = v___x_3668_;
v_isShared_3672_ = v_isSharedCheck_3701_;
goto v_resetjp_3670_;
}
else
{
lean_inc(v_a_3669_);
lean_dec(v___x_3668_);
v___x_3671_ = lean_box(0);
v_isShared_3672_ = v_isSharedCheck_3701_;
goto v_resetjp_3670_;
}
v_resetjp_3670_:
{
if (lean_obj_tag(v_a_3669_) == 1)
{
lean_object* v___x_3673_; lean_object* v_producers_3674_; lean_object* v_waiters_3675_; lean_object* v_capacity_3676_; lean_object* v_size_3677_; lean_object* v_buffer_3678_; lean_object* v_write_3679_; lean_object* v_read_3680_; lean_object* v_nextId_3681_; uint8_t v_closed_3682_; lean_object* v_pos_3683_; lean_object* v___x_3685_; uint8_t v_isShared_3686_; uint8_t v_isSharedCheck_3695_; 
v___x_3673_ = lean_st_ref_take(v_a_3662_);
v_producers_3674_ = lean_ctor_get(v___x_3673_, 0);
v_waiters_3675_ = lean_ctor_get(v___x_3673_, 1);
v_capacity_3676_ = lean_ctor_get(v___x_3673_, 2);
v_size_3677_ = lean_ctor_get(v___x_3673_, 3);
v_buffer_3678_ = lean_ctor_get(v___x_3673_, 4);
v_write_3679_ = lean_ctor_get(v___x_3673_, 5);
v_read_3680_ = lean_ctor_get(v___x_3673_, 6);
v_nextId_3681_ = lean_ctor_get(v___x_3673_, 8);
v_closed_3682_ = lean_ctor_get_uint8(v___x_3673_, sizeof(void*)*10);
v_pos_3683_ = lean_ctor_get(v___x_3673_, 9);
v_isSharedCheck_3695_ = !lean_is_exclusive(v___x_3673_);
if (v_isSharedCheck_3695_ == 0)
{
lean_object* v_unused_3696_; 
v_unused_3696_ = lean_ctor_get(v___x_3673_, 7);
lean_dec(v_unused_3696_);
v___x_3685_ = v___x_3673_;
v_isShared_3686_ = v_isSharedCheck_3695_;
goto v_resetjp_3684_;
}
else
{
lean_inc(v_pos_3683_);
lean_inc(v_nextId_3681_);
lean_inc(v_read_3680_);
lean_inc(v_write_3679_);
lean_inc(v_buffer_3678_);
lean_inc(v_size_3677_);
lean_inc(v_capacity_3676_);
lean_inc(v_waiters_3675_);
lean_inc(v_producers_3674_);
lean_dec(v___x_3673_);
v___x_3685_ = lean_box(0);
v_isShared_3686_ = v_isSharedCheck_3695_;
goto v_resetjp_3684_;
}
v_resetjp_3684_:
{
lean_object* v___x_3687_; lean_object* v___x_3689_; 
v___x_3687_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_receiverId_3661_, v_receivers_3665_);
if (v_isShared_3686_ == 0)
{
lean_ctor_set(v___x_3685_, 7, v___x_3687_);
v___x_3689_ = v___x_3685_;
goto v_reusejp_3688_;
}
else
{
lean_object* v_reuseFailAlloc_3694_; 
v_reuseFailAlloc_3694_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3694_, 0, v_producers_3674_);
lean_ctor_set(v_reuseFailAlloc_3694_, 1, v_waiters_3675_);
lean_ctor_set(v_reuseFailAlloc_3694_, 2, v_capacity_3676_);
lean_ctor_set(v_reuseFailAlloc_3694_, 3, v_size_3677_);
lean_ctor_set(v_reuseFailAlloc_3694_, 4, v_buffer_3678_);
lean_ctor_set(v_reuseFailAlloc_3694_, 5, v_write_3679_);
lean_ctor_set(v_reuseFailAlloc_3694_, 6, v_read_3680_);
lean_ctor_set(v_reuseFailAlloc_3694_, 7, v___x_3687_);
lean_ctor_set(v_reuseFailAlloc_3694_, 8, v_nextId_3681_);
lean_ctor_set(v_reuseFailAlloc_3694_, 9, v_pos_3683_);
lean_ctor_set_uint8(v_reuseFailAlloc_3694_, sizeof(void*)*10, v_closed_3682_);
v___x_3689_ = v_reuseFailAlloc_3694_;
goto v_reusejp_3688_;
}
v_reusejp_3688_:
{
lean_object* v___x_3690_; lean_object* v___x_3692_; 
v___x_3690_ = lean_st_ref_put(v_a_3662_, v___x_3689_);
if (v_isShared_3672_ == 0)
{
v___x_3692_ = v___x_3671_;
goto v_reusejp_3691_;
}
else
{
lean_object* v_reuseFailAlloc_3693_; 
v_reuseFailAlloc_3693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3693_, 0, v_a_3669_);
v___x_3692_ = v_reuseFailAlloc_3693_;
goto v_reusejp_3691_;
}
v_reusejp_3691_:
{
return v___x_3692_;
}
}
}
}
else
{
lean_object* v___x_3697_; lean_object* v___x_3699_; 
lean_dec(v_a_3669_);
lean_dec(v_receivers_3665_);
lean_dec(v_receiverId_3661_);
v___x_3697_ = lean_box(0);
if (v_isShared_3672_ == 0)
{
lean_ctor_set(v___x_3671_, 0, v___x_3697_);
v___x_3699_ = v___x_3671_;
goto v_reusejp_3698_;
}
else
{
lean_object* v_reuseFailAlloc_3700_; 
v_reuseFailAlloc_3700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3700_, 0, v___x_3697_);
v___x_3699_ = v_reuseFailAlloc_3700_;
goto v_reusejp_3698_;
}
v_reusejp_3698_:
{
return v___x_3699_;
}
}
}
}
else
{
lean_dec(v_receivers_3665_);
lean_dec(v_receiverId_3661_);
return v___x_3668_;
}
}
else
{
lean_object* v___x_3702_; lean_object* v___x_3703_; 
lean_dec(v___x_3666_);
lean_dec(v_receivers_3665_);
lean_dec(v_receiverId_3661_);
v___x_3702_ = lean_box(0);
v___x_3703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3703_, 0, v___x_3702_);
return v___x_3703_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg___boxed(lean_object* v_receiverId_3704_, lean_object* v_a_3705_, lean_object* v___y_3706_){
_start:
{
lean_object* v_res_3707_; 
v_res_3707_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(v_receiverId_3704_, v_a_3705_);
lean_dec(v_a_3705_);
return v_res_3707_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(lean_object* v___x_3708_, lean_object* v_w_3709_, lean_object* v_lose_3710_, lean_object* v___y_3711_){
_start:
{
lean_object* v_finished_3713_; lean_object* v_promise_3714_; lean_object* v___x_3715_; uint8_t v___y_3717_; uint8_t v___x_3741_; 
v_finished_3713_ = lean_ctor_get(v_w_3709_, 0);
v_promise_3714_ = lean_ctor_get(v_w_3709_, 1);
v___x_3715_ = lean_st_ref_take(v_finished_3713_);
v___x_3741_ = lean_unbox(v___x_3715_);
lean_dec(v___x_3715_);
if (v___x_3741_ == 0)
{
uint8_t v___x_3742_; 
v___x_3742_ = 1;
v___y_3717_ = v___x_3742_;
goto v___jp_3716_;
}
else
{
uint8_t v___x_3743_; 
v___x_3743_ = 0;
v___y_3717_ = v___x_3743_;
goto v___jp_3716_;
}
v___jp_3716_:
{
uint8_t v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; 
v___x_3718_ = 1;
v___x_3719_ = lean_box(v___x_3718_);
v___x_3720_ = lean_st_ref_put(v_finished_3713_, v___x_3719_);
if (v___y_3717_ == 0)
{
lean_object* v___x_3721_; 
lean_dec(v___x_3708_);
lean_inc(v___y_3711_);
v___x_3721_ = lean_apply_2(v_lose_3710_, v___y_3711_, lean_box(0));
return v___x_3721_;
}
else
{
lean_object* v___x_3722_; 
lean_dec_ref(v_lose_3710_);
v___x_3722_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(v___x_3708_, v___y_3711_);
if (lean_ptr_tag(v___x_3722_) == 0)
{
lean_object* v_a_3723_; lean_object* v___x_3725_; uint8_t v_isShared_3726_; uint8_t v_isSharedCheck_3732_; 
v_a_3723_ = lean_ctor_get(v___x_3722_, 0);
v_isSharedCheck_3732_ = !lean_is_exclusive(v___x_3722_);
if (v_isSharedCheck_3732_ == 0)
{
v___x_3725_ = v___x_3722_;
v_isShared_3726_ = v_isSharedCheck_3732_;
goto v_resetjp_3724_;
}
else
{
lean_inc(v_a_3723_);
lean_dec(v___x_3722_);
v___x_3725_ = lean_box(0);
v_isShared_3726_ = v_isSharedCheck_3732_;
goto v_resetjp_3724_;
}
v_resetjp_3724_:
{
lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3730_; 
v___x_3727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3727_, 0, v_a_3723_);
v___x_3728_ = lean_io_promise_resolve(v___x_3727_, v_promise_3714_);
if (v_isShared_3726_ == 0)
{
lean_ctor_set(v___x_3725_, 0, v___x_3728_);
v___x_3730_ = v___x_3725_;
goto v_reusejp_3729_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v___x_3728_);
v___x_3730_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3729_;
}
v_reusejp_3729_:
{
return v___x_3730_;
}
}
}
else
{
lean_object* v_a_3733_; lean_object* v___x_3735_; uint8_t v_isShared_3736_; uint8_t v_isSharedCheck_3740_; 
v_a_3733_ = lean_ctor_get(v___x_3722_, 0);
v_isSharedCheck_3740_ = !lean_is_exclusive(v___x_3722_);
if (v_isSharedCheck_3740_ == 0)
{
v___x_3735_ = v___x_3722_;
v_isShared_3736_ = v_isSharedCheck_3740_;
goto v_resetjp_3734_;
}
else
{
lean_inc(v_a_3733_);
lean_dec(v___x_3722_);
v___x_3735_ = lean_box(0);
v_isShared_3736_ = v_isSharedCheck_3740_;
goto v_resetjp_3734_;
}
v_resetjp_3734_:
{
lean_object* v___x_3738_; 
if (v_isShared_3736_ == 0)
{
v___x_3738_ = v___x_3735_;
goto v_reusejp_3737_;
}
else
{
lean_object* v_reuseFailAlloc_3739_; 
v_reuseFailAlloc_3739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3739_, 0, v_a_3733_);
v___x_3738_ = v_reuseFailAlloc_3739_;
goto v_reusejp_3737_;
}
v_reusejp_3737_:
{
return v___x_3738_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg___boxed(lean_object* v___x_3744_, lean_object* v_w_3745_, lean_object* v_lose_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_){
_start:
{
lean_object* v_res_3749_; 
v_res_3749_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(v___x_3744_, v_w_3745_, v_lose_3746_, v___y_3747_);
lean_dec(v___y_3747_);
lean_dec_ref(v_w_3745_);
return v_res_3749_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2(lean_object* v_00_u03b1_3750_, lean_object* v___x_3751_, lean_object* v_w_3752_, lean_object* v_lose_3753_, lean_object* v___y_3754_){
_start:
{
lean_object* v___x_3756_; 
v___x_3756_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(v___x_3751_, v_w_3752_, v_lose_3753_, v___y_3754_);
return v___x_3756_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___boxed(lean_object* v_00_u03b1_3757_, lean_object* v___x_3758_, lean_object* v_w_3759_, lean_object* v_lose_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_){
_start:
{
lean_object* v_res_3763_; 
v_res_3763_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2(v_00_u03b1_3757_, v___x_3758_, v_w_3759_, v_lose_3760_, v___y_3761_);
lean_dec(v___y_3761_);
lean_dec_ref(v_w_3759_);
return v_res_3763_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0(lean_object* v___x_3764_){
_start:
{
lean_object* v___x_3766_; 
v___x_3766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3766_, 0, v___x_3764_);
return v___x_3766_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0___boxed(lean_object* v___x_3767_, lean_object* v___y_3768_){
_start:
{
lean_object* v_res_3769_; 
v_res_3769_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__0(v___x_3767_);
return v_res_3769_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4(lean_object* v_id_3770_, lean_object* v___f_3771_, lean_object* v___y_3772_){
_start:
{
lean_object* v___x_3774_; lean_object* v_capacity_3775_; lean_object* v_size_3776_; lean_object* v_receivers_3777_; uint8_t v_closed_3778_; uint8_t v___x_3779_; 
v___x_3774_ = lean_st_ref_get(v___y_3772_);
v_capacity_3775_ = lean_ctor_get(v___x_3774_, 2);
lean_inc(v_capacity_3775_);
v_size_3776_ = lean_ctor_get(v___x_3774_, 3);
lean_inc(v_size_3776_);
v_receivers_3777_ = lean_ctor_get(v___x_3774_, 7);
lean_inc(v_receivers_3777_);
v_closed_3778_ = lean_ctor_get_uint8(v___x_3774_, sizeof(void*)*10);
lean_dec(v___x_3774_);
v___x_3779_ = 1;
if (v_closed_3778_ == 0)
{
lean_object* v___x_3780_; 
v___x_3780_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_3777_, v_id_3770_);
lean_dec(v_receivers_3777_);
if (lean_obj_tag(v___x_3780_) == 1)
{
lean_object* v_val_3781_; lean_object* v___x_3782_; uint8_t v___x_3783_; 
v_val_3781_ = lean_ctor_get(v___x_3780_, 0);
lean_inc(v_val_3781_);
lean_dec_ref_known(v___x_3780_, 1);
v___x_3782_ = lean_unsigned_to_nat(0u);
v___x_3783_ = lean_nat_dec_eq(v_size_3776_, v___x_3782_);
lean_dec(v_size_3776_);
if (v___x_3783_ == 0)
{
lean_object* v___x_3784_; lean_object* v___x_3785_; 
v___x_3784_ = lean_nat_mod(v_val_3781_, v_capacity_3775_);
lean_dec(v_capacity_3775_);
v___x_3785_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__0_spec__1___redArg(v___x_3784_, v___y_3772_);
lean_dec(v___x_3784_);
if (lean_ptr_tag(v___x_3785_) == 0)
{
lean_object* v_a_3786_; lean_object* v___x_3787_; lean_object* v_pos_3788_; uint8_t v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; 
v_a_3786_ = lean_ctor_get(v___x_3785_, 0);
lean_inc(v_a_3786_);
lean_dec_ref_known(v___x_3785_, 1);
v___x_3787_ = lean_st_ref_get(v_a_3786_);
lean_dec(v_a_3786_);
v_pos_3788_ = lean_ctor_get(v___x_3787_, 1);
lean_inc(v_pos_3788_);
lean_dec(v___x_3787_);
v___x_3789_ = lean_nat_dec_eq(v_pos_3788_, v_val_3781_);
lean_dec(v_val_3781_);
lean_dec(v_pos_3788_);
v___x_3790_ = lean_box(v___x_3789_);
lean_inc(v___y_3772_);
v___x_3791_ = lean_apply_3(v___f_3771_, v___x_3790_, v___y_3772_, lean_box(0));
return v___x_3791_;
}
else
{
lean_object* v_a_3792_; lean_object* v___x_3794_; uint8_t v_isShared_3795_; uint8_t v_isSharedCheck_3799_; 
lean_dec(v_val_3781_);
lean_dec_ref(v___f_3771_);
v_a_3792_ = lean_ctor_get(v___x_3785_, 0);
v_isSharedCheck_3799_ = !lean_is_exclusive(v___x_3785_);
if (v_isSharedCheck_3799_ == 0)
{
v___x_3794_ = v___x_3785_;
v_isShared_3795_ = v_isSharedCheck_3799_;
goto v_resetjp_3793_;
}
else
{
lean_inc(v_a_3792_);
lean_dec(v___x_3785_);
v___x_3794_ = lean_box(0);
v_isShared_3795_ = v_isSharedCheck_3799_;
goto v_resetjp_3793_;
}
v_resetjp_3793_:
{
lean_object* v___x_3797_; 
if (v_isShared_3795_ == 0)
{
v___x_3797_ = v___x_3794_;
goto v_reusejp_3796_;
}
else
{
lean_object* v_reuseFailAlloc_3798_; 
v_reuseFailAlloc_3798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3798_, 0, v_a_3792_);
v___x_3797_ = v_reuseFailAlloc_3798_;
goto v_reusejp_3796_;
}
v_reusejp_3796_:
{
return v___x_3797_;
}
}
}
}
else
{
lean_object* v___x_3800_; lean_object* v___x_3801_; 
lean_dec(v_val_3781_);
lean_dec(v_capacity_3775_);
v___x_3800_ = lean_box(v_closed_3778_);
lean_inc(v___y_3772_);
v___x_3801_ = lean_apply_3(v___f_3771_, v___x_3800_, v___y_3772_, lean_box(0));
return v___x_3801_;
}
}
else
{
lean_object* v___x_3802_; lean_object* v___x_3803_; 
lean_dec(v___x_3780_);
lean_dec(v_size_3776_);
lean_dec(v_capacity_3775_);
v___x_3802_ = lean_box(v___x_3779_);
lean_inc(v___y_3772_);
v___x_3803_ = lean_apply_3(v___f_3771_, v___x_3802_, v___y_3772_, lean_box(0));
return v___x_3803_;
}
}
else
{
lean_object* v___x_3804_; lean_object* v___x_3805_; 
lean_dec(v_receivers_3777_);
lean_dec(v_size_3776_);
lean_dec(v_capacity_3775_);
v___x_3804_ = lean_box(v___x_3779_);
lean_inc(v___y_3772_);
v___x_3805_ = lean_apply_3(v___f_3771_, v___x_3804_, v___y_3772_, lean_box(0));
return v___x_3805_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4___boxed(lean_object* v_id_3806_, lean_object* v___f_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_){
_start:
{
lean_object* v_res_3810_; 
v_res_3810_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4(v_id_3806_, v___f_3807_, v___y_3808_);
lean_dec(v___y_3808_);
lean_dec(v_id_3806_);
return v_res_3810_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2(uint8_t v_____do__lift_3811_, lean_object* v___y_3812_){
_start:
{
lean_object* v___x_3814_; lean_object* v_producers_3815_; lean_object* v_waiters_3816_; lean_object* v_capacity_3817_; lean_object* v_size_3818_; lean_object* v_buffer_3819_; lean_object* v_write_3820_; lean_object* v_read_3821_; lean_object* v_receivers_3822_; lean_object* v_nextId_3823_; uint8_t v_closed_3824_; lean_object* v_pos_3825_; lean_object* v___x_3827_; uint8_t v_isShared_3828_; uint8_t v_isSharedCheck_3848_; 
v___x_3814_ = lean_st_ref_get(v___y_3812_);
v_producers_3815_ = lean_ctor_get(v___x_3814_, 0);
v_waiters_3816_ = lean_ctor_get(v___x_3814_, 1);
v_capacity_3817_ = lean_ctor_get(v___x_3814_, 2);
v_size_3818_ = lean_ctor_get(v___x_3814_, 3);
v_buffer_3819_ = lean_ctor_get(v___x_3814_, 4);
v_write_3820_ = lean_ctor_get(v___x_3814_, 5);
v_read_3821_ = lean_ctor_get(v___x_3814_, 6);
v_receivers_3822_ = lean_ctor_get(v___x_3814_, 7);
v_nextId_3823_ = lean_ctor_get(v___x_3814_, 8);
v_closed_3824_ = lean_ctor_get_uint8(v___x_3814_, sizeof(void*)*10);
v_pos_3825_ = lean_ctor_get(v___x_3814_, 9);
v_isSharedCheck_3848_ = !lean_is_exclusive(v___x_3814_);
if (v_isSharedCheck_3848_ == 0)
{
v___x_3827_ = v___x_3814_;
v_isShared_3828_ = v_isSharedCheck_3848_;
goto v_resetjp_3826_;
}
else
{
lean_inc(v_pos_3825_);
lean_inc(v_nextId_3823_);
lean_inc(v_receivers_3822_);
lean_inc(v_read_3821_);
lean_inc(v_write_3820_);
lean_inc(v_buffer_3819_);
lean_inc(v_size_3818_);
lean_inc(v_capacity_3817_);
lean_inc(v_waiters_3816_);
lean_inc(v_producers_3815_);
lean_dec(v___x_3814_);
v___x_3827_ = lean_box(0);
v_isShared_3828_ = v_isSharedCheck_3848_;
goto v_resetjp_3826_;
}
v_resetjp_3826_:
{
lean_object* v___x_3829_; 
v___x_3829_ = l_Std_Queue_dequeue_x3f___redArg(v_waiters_3816_);
if (lean_obj_tag(v___x_3829_) == 1)
{
lean_object* v_val_3830_; lean_object* v___x_3832_; uint8_t v_isShared_3833_; uint8_t v_isSharedCheck_3845_; 
v_val_3830_ = lean_ctor_get(v___x_3829_, 0);
v_isSharedCheck_3845_ = !lean_is_exclusive(v___x_3829_);
if (v_isSharedCheck_3845_ == 0)
{
v___x_3832_ = v___x_3829_;
v_isShared_3833_ = v_isSharedCheck_3845_;
goto v_resetjp_3831_;
}
else
{
lean_inc(v_val_3830_);
lean_dec(v___x_3829_);
v___x_3832_ = lean_box(0);
v_isShared_3833_ = v_isSharedCheck_3845_;
goto v_resetjp_3831_;
}
v_resetjp_3831_:
{
lean_object* v_fst_3834_; lean_object* v_snd_3835_; lean_object* v___x_3836_; lean_object* v___x_3838_; 
v_fst_3834_ = lean_ctor_get(v_val_3830_, 0);
lean_inc(v_fst_3834_);
v_snd_3835_ = lean_ctor_get(v_val_3830_, 1);
lean_inc(v_snd_3835_);
lean_dec(v_val_3830_);
v___x_3836_ = l___private_Std_Sync_Broadcast_0__Std_Broadcast_Consumer_resolve___redArg(v_fst_3834_, v_____do__lift_3811_);
lean_dec(v_fst_3834_);
if (v_isShared_3828_ == 0)
{
lean_ctor_set(v___x_3827_, 1, v_snd_3835_);
v___x_3838_ = v___x_3827_;
goto v_reusejp_3837_;
}
else
{
lean_object* v_reuseFailAlloc_3844_; 
v_reuseFailAlloc_3844_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3844_, 0, v_producers_3815_);
lean_ctor_set(v_reuseFailAlloc_3844_, 1, v_snd_3835_);
lean_ctor_set(v_reuseFailAlloc_3844_, 2, v_capacity_3817_);
lean_ctor_set(v_reuseFailAlloc_3844_, 3, v_size_3818_);
lean_ctor_set(v_reuseFailAlloc_3844_, 4, v_buffer_3819_);
lean_ctor_set(v_reuseFailAlloc_3844_, 5, v_write_3820_);
lean_ctor_set(v_reuseFailAlloc_3844_, 6, v_read_3821_);
lean_ctor_set(v_reuseFailAlloc_3844_, 7, v_receivers_3822_);
lean_ctor_set(v_reuseFailAlloc_3844_, 8, v_nextId_3823_);
lean_ctor_set(v_reuseFailAlloc_3844_, 9, v_pos_3825_);
lean_ctor_set_uint8(v_reuseFailAlloc_3844_, sizeof(void*)*10, v_closed_3824_);
v___x_3838_ = v_reuseFailAlloc_3844_;
goto v_reusejp_3837_;
}
v_reusejp_3837_:
{
lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3842_; 
v___x_3839_ = lean_box(0);
v___x_3840_ = lean_st_ref_swap(v___y_3812_, v___x_3838_);
lean_dec(v___x_3840_);
if (v_isShared_3833_ == 0)
{
lean_ctor_set_tag(v___x_3832_, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3839_);
v___x_3842_ = v___x_3832_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v___x_3839_);
v___x_3842_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
return v___x_3842_;
}
}
}
}
else
{
lean_object* v___x_3846_; lean_object* v___x_3847_; 
lean_dec(v___x_3829_);
lean_del_object(v___x_3827_);
lean_dec(v_pos_3825_);
lean_dec(v_nextId_3823_);
lean_dec(v_receivers_3822_);
lean_dec(v_read_3821_);
lean_dec(v_write_3820_);
lean_dec_ref(v_buffer_3819_);
lean_dec(v_size_3818_);
lean_dec(v_capacity_3817_);
lean_dec_ref(v_producers_3815_);
v___x_3846_ = lean_box(0);
v___x_3847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3847_, 0, v___x_3846_);
return v___x_3847_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2___boxed(lean_object* v_____do__lift_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_){
_start:
{
uint8_t v_____do__lift_3434__boxed_3852_; lean_object* v_res_3853_; 
v_____do__lift_3434__boxed_3852_ = lean_unbox(v_____do__lift_3849_);
v_res_3853_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2(v_____do__lift_3434__boxed_3852_, v___y_3850_);
lean_dec(v___y_3850_);
return v_res_3853_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3(lean_object* v_waiter_3854_, lean_object* v_id_3855_, lean_object* v___f_3856_, uint8_t v_____do__lift_3857_, lean_object* v___y_3858_){
_start:
{
if (v_____do__lift_3857_ == 0)
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v_producers_3862_; lean_object* v_waiters_3863_; lean_object* v_capacity_3864_; lean_object* v_size_3865_; lean_object* v_buffer_3866_; lean_object* v_write_3867_; lean_object* v_read_3868_; lean_object* v_receivers_3869_; lean_object* v_nextId_3870_; uint8_t v_closed_3871_; lean_object* v_pos_3872_; lean_object* v___x_3874_; uint8_t v_isShared_3875_; uint8_t v_isSharedCheck_3886_; 
v___x_3860_ = lean_io_promise_new();
v___x_3861_ = lean_st_ref_take(v___y_3858_);
v_producers_3862_ = lean_ctor_get(v___x_3861_, 0);
v_waiters_3863_ = lean_ctor_get(v___x_3861_, 1);
v_capacity_3864_ = lean_ctor_get(v___x_3861_, 2);
v_size_3865_ = lean_ctor_get(v___x_3861_, 3);
v_buffer_3866_ = lean_ctor_get(v___x_3861_, 4);
v_write_3867_ = lean_ctor_get(v___x_3861_, 5);
v_read_3868_ = lean_ctor_get(v___x_3861_, 6);
v_receivers_3869_ = lean_ctor_get(v___x_3861_, 7);
v_nextId_3870_ = lean_ctor_get(v___x_3861_, 8);
v_closed_3871_ = lean_ctor_get_uint8(v___x_3861_, sizeof(void*)*10);
v_pos_3872_ = lean_ctor_get(v___x_3861_, 9);
v_isSharedCheck_3886_ = !lean_is_exclusive(v___x_3861_);
if (v_isSharedCheck_3886_ == 0)
{
v___x_3874_ = v___x_3861_;
v_isShared_3875_ = v_isSharedCheck_3886_;
goto v_resetjp_3873_;
}
else
{
lean_inc(v_pos_3872_);
lean_inc(v_nextId_3870_);
lean_inc(v_receivers_3869_);
lean_inc(v_read_3868_);
lean_inc(v_write_3867_);
lean_inc(v_buffer_3866_);
lean_inc(v_size_3865_);
lean_inc(v_capacity_3864_);
lean_inc(v_waiters_3863_);
lean_inc(v_producers_3862_);
lean_dec(v___x_3861_);
v___x_3874_ = lean_box(0);
v_isShared_3875_ = v_isSharedCheck_3886_;
goto v_resetjp_3873_;
}
v_resetjp_3873_:
{
lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3880_; 
v___x_3876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3876_, 0, v_waiter_3854_);
lean_inc(v___x_3860_);
v___x_3877_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3877_, 0, v___x_3860_);
lean_ctor_set(v___x_3877_, 1, v___x_3876_);
lean_ctor_set(v___x_3877_, 2, v_id_3855_);
v___x_3878_ = l_Std_Queue_enqueue___redArg(v___x_3877_, v_waiters_3863_);
if (v_isShared_3875_ == 0)
{
lean_ctor_set(v___x_3874_, 1, v___x_3878_);
v___x_3880_ = v___x_3874_;
goto v_reusejp_3879_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v_producers_3862_);
lean_ctor_set(v_reuseFailAlloc_3885_, 1, v___x_3878_);
lean_ctor_set(v_reuseFailAlloc_3885_, 2, v_capacity_3864_);
lean_ctor_set(v_reuseFailAlloc_3885_, 3, v_size_3865_);
lean_ctor_set(v_reuseFailAlloc_3885_, 4, v_buffer_3866_);
lean_ctor_set(v_reuseFailAlloc_3885_, 5, v_write_3867_);
lean_ctor_set(v_reuseFailAlloc_3885_, 6, v_read_3868_);
lean_ctor_set(v_reuseFailAlloc_3885_, 7, v_receivers_3869_);
lean_ctor_set(v_reuseFailAlloc_3885_, 8, v_nextId_3870_);
lean_ctor_set(v_reuseFailAlloc_3885_, 9, v_pos_3872_);
lean_ctor_set_uint8(v_reuseFailAlloc_3885_, sizeof(void*)*10, v_closed_3871_);
v___x_3880_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3879_;
}
v_reusejp_3879_:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; 
v___x_3881_ = lean_st_ref_put(v___y_3858_, v___x_3880_);
v___x_3882_ = lean_io_promise_result_opt(v___x_3860_);
lean_dec(v___x_3860_);
v___x_3883_ = lean_unsigned_to_nat(0u);
v___x_3884_ = l_EIO_chainTask___redArg(v___x_3882_, v___f_3856_, v___x_3883_, v_____do__lift_3857_);
return v___x_3884_;
}
}
}
else
{
lean_object* v___x_3887_; lean_object* v_lose_3888_; lean_object* v___x_3889_; 
lean_dec_ref(v___f_3856_);
v___x_3887_ = lean_box(v_____do__lift_3857_);
v_lose_3888_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v_lose_3888_, 0, v___x_3887_);
v___x_3889_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__2___redArg(v_id_3855_, v_waiter_3854_, v_lose_3888_, v___y_3858_);
lean_dec_ref(v_waiter_3854_);
return v___x_3889_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3___boxed(lean_object* v_waiter_3890_, lean_object* v_id_3891_, lean_object* v___f_3892_, lean_object* v_____do__lift_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_){
_start:
{
uint8_t v_____do__lift_3492__boxed_3896_; lean_object* v_res_3897_; 
v_____do__lift_3492__boxed_3896_ = lean_unbox(v_____do__lift_3893_);
v_res_3897_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3(v_waiter_3890_, v_id_3891_, v___f_3892_, v_____do__lift_3492__boxed_3896_, v___y_3894_);
lean_dec(v___y_3894_);
return v_res_3897_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1(lean_object* v_waiter_3900_, lean_object* v_ch_3901_, lean_object* v_res_x3f_3902_){
_start:
{
if (!lean_is_scalar(v_res_x3f_3902_))
{
lean_object* v_val_3906_; uint8_t v___x_3907_; 
v_val_3906_ = lean_ctor_get(v_res_x3f_3902_, 0);
v___x_3907_ = lean_unbox(v_val_3906_);
if (v___x_3907_ == 0)
{
lean_object* v___f_3908_; lean_object* v___x_3909_; 
lean_dec_ref(v_ch_3901_);
v___f_3908_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___closed__0));
v___x_3909_ = l_Std_Async_Waiter_race___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__0___redArg(v_waiter_3900_, v___f_3908_);
lean_dec_ref(v_waiter_3900_);
return v___x_3909_;
}
else
{
lean_object* v___x_3910_; 
v___x_3910_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_3901_, v_waiter_3900_);
return v___x_3910_;
}
}
else
{
lean_object* v___x_3904_; lean_object* v___x_3905_; 
lean_dec_ref(v_ch_3901_);
lean_dec_ref(v_waiter_3900_);
v___x_3904_ = lean_box(0);
v___x_3905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3905_, 0, v___x_3904_);
return v___x_3905_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___boxed(lean_object* v_waiter_3911_, lean_object* v_ch_3912_, lean_object* v_res_x3f_3913_, lean_object* v___y_3914_){
_start:
{
lean_object* v_res_3915_; 
v_res_3915_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1(v_waiter_3911_, v_ch_3912_, v_res_x3f_3913_);
lean_dec(v_res_x3f_3913_);
return v_res_3915_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(lean_object* v_ch_3916_, lean_object* v_waiter_3917_){
_start:
{
lean_object* v_state_3919_; lean_object* v_id_3920_; lean_object* v___f_3921_; lean_object* v___f_3922_; lean_object* v___f_3923_; lean_object* v___x_3924_; 
v_state_3919_ = lean_ctor_get(v_ch_3916_, 0);
lean_inc_ref(v_state_3919_);
v_id_3920_ = lean_ctor_get(v_ch_3916_, 1);
lean_inc_n(v_id_3920_, 2);
lean_inc_ref(v_waiter_3917_);
v___f_3921_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_3921_, 0, v_waiter_3917_);
lean_closure_set(v___f_3921_, 1, v_ch_3916_);
v___f_3922_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__3___boxed), 6, 3);
lean_closure_set(v___f_3922_, 0, v_waiter_3917_);
lean_closure_set(v___f_3922_, 1, v_id_3920_);
lean_closure_set(v___f_3922_, 2, v___f_3921_);
v___f_3923_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3923_, 0, v_id_3920_);
lean_closure_set(v___f_3923_, 1, v___f_3922_);
v___x_3924_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_subscribe_spec__1___redArg(v_state_3919_, v___f_3923_);
return v___x_3924_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg___boxed(lean_object* v_ch_3925_, lean_object* v_waiter_3926_, lean_object* v_a_3927_){
_start:
{
lean_object* v_res_3928_; 
v_res_3928_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_3925_, v_waiter_3926_);
return v_res_3928_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux(lean_object* v_00_u03b1_3929_, lean_object* v_ch_3930_, lean_object* v_waiter_3931_){
_start:
{
lean_object* v___x_3933_; 
v___x_3933_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_3930_, v_waiter_3931_);
return v___x_3933_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___boxed(lean_object* v_00_u03b1_3934_, lean_object* v_ch_3935_, lean_object* v_waiter_3936_, lean_object* v_a_3937_){
_start:
{
lean_object* v_res_3938_; 
v_res_3938_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux(v_00_u03b1_3934_, v_ch_3935_, v_waiter_3936_);
return v_res_3938_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1(lean_object* v_00_u03b1_3939_, lean_object* v_receiverId_3940_, lean_object* v_a_3941_){
_start:
{
lean_object* v___x_3943_; 
v___x_3943_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___redArg(v_receiverId_3940_, v_a_3941_);
return v___x_3943_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1___boxed(lean_object* v_00_u03b1_3944_, lean_object* v_receiverId_3945_, lean_object* v_a_3946_, lean_object* v___y_3947_){
_start:
{
lean_object* v_res_3948_; 
v_res_3948_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux_spec__1(v_00_u03b1_3944_, v_receiverId_3945_, v_a_3946_);
lean_dec(v_a_3946_);
return v_res_3948_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0(lean_object* v_place_3949_, lean_object* v_x_3950_){
_start:
{
if (lean_ptr_tag(v_x_3950_) == 0)
{
lean_object* v_a_3952_; lean_object* v___x_3954_; uint8_t v_isShared_3955_; uint8_t v_isSharedCheck_3960_; 
v_a_3952_ = lean_ctor_get(v_x_3950_, 0);
v_isSharedCheck_3960_ = !lean_is_exclusive(v_x_3950_);
if (v_isSharedCheck_3960_ == 0)
{
v___x_3954_ = v_x_3950_;
v_isShared_3955_ = v_isSharedCheck_3960_;
goto v_resetjp_3953_;
}
else
{
lean_inc(v_a_3952_);
lean_dec(v_x_3950_);
v___x_3954_ = lean_box(0);
v_isShared_3955_ = v_isSharedCheck_3960_;
goto v_resetjp_3953_;
}
v_resetjp_3953_:
{
lean_object* v___x_3957_; 
if (v_isShared_3955_ == 0)
{
v___x_3957_ = v___x_3954_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3959_; 
v_reuseFailAlloc_3959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3959_, 0, v_a_3952_);
v___x_3957_ = v_reuseFailAlloc_3959_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
lean_object* v___x_3958_; 
v___x_3958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3958_, 0, v___x_3957_);
return v___x_3958_;
}
}
}
else
{
lean_object* v_a_3961_; lean_object* v___x_3963_; uint8_t v_isShared_3964_; uint8_t v_isSharedCheck_3973_; 
v_a_3961_ = lean_ctor_get(v_x_3950_, 0);
v_isSharedCheck_3973_ = !lean_is_exclusive(v_x_3950_);
if (v_isSharedCheck_3973_ == 0)
{
v___x_3963_ = v_x_3950_;
v_isShared_3964_ = v_isSharedCheck_3973_;
goto v_resetjp_3962_;
}
else
{
lean_inc(v_a_3961_);
lean_dec(v_x_3950_);
v___x_3963_ = lean_box(0);
v_isShared_3964_ = v_isSharedCheck_3973_;
goto v_resetjp_3962_;
}
v_resetjp_3962_:
{
lean_object* v_capacity_3965_; lean_object* v_buffer_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3970_; 
v_capacity_3965_ = lean_ctor_get(v_a_3961_, 2);
lean_inc(v_capacity_3965_);
v_buffer_3966_ = lean_ctor_get(v_a_3961_, 4);
lean_inc_ref(v_buffer_3966_);
lean_dec(v_a_3961_);
v___x_3967_ = lean_nat_mod(v_place_3949_, v_capacity_3965_);
lean_dec(v_capacity_3965_);
v___x_3968_ = lean_array_fget(v_buffer_3966_, v___x_3967_);
lean_dec(v___x_3967_);
lean_dec_ref(v_buffer_3966_);
if (v_isShared_3964_ == 0)
{
lean_ctor_set(v___x_3963_, 0, v___x_3968_);
v___x_3970_ = v___x_3963_;
goto v_reusejp_3969_;
}
else
{
lean_object* v_reuseFailAlloc_3972_; 
v_reuseFailAlloc_3972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3972_, 0, v___x_3968_);
v___x_3970_ = v_reuseFailAlloc_3972_;
goto v_reusejp_3969_;
}
v_reusejp_3969_:
{
lean_object* v___x_3971_; 
v___x_3971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3971_, 0, v___x_3970_);
return v___x_3971_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0___boxed(lean_object* v_place_3974_, lean_object* v_x_3975_, lean_object* v___y_3976_){
_start:
{
lean_object* v_res_3977_; 
v_res_3977_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0(v_place_3974_, v_x_3975_);
lean_dec(v_place_3974_);
return v_res_3977_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(lean_object* v_place_3978_, lean_object* v_a_3979_){
_start:
{
lean_object* v___f_3981_; lean_object* v___x_3982_; uint8_t v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; 
v___f_3981_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3981_, 0, v_place_3978_);
v___x_3982_ = lean_unsigned_to_nat(0u);
v___x_3983_ = 0;
v___x_3984_ = lean_st_ref_get(v_a_3979_);
v___x_3985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3985_, 0, v___x_3984_);
v___x_3986_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3986_, 0, v___x_3985_);
v___x_3987_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_3982_, v___x_3983_, v___x_3986_, v___f_3981_);
return v___x_3987_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg___boxed(lean_object* v_place_3988_, lean_object* v_a_3989_, lean_object* v___y_3990_){
_start:
{
lean_object* v_res_3991_; 
v_res_3991_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v_place_3988_, v_a_3989_);
lean_dec(v_a_3989_);
return v_res_3991_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1(lean_object* v_00_u03b1_3992_, lean_object* v_place_3993_, lean_object* v_a_3994_){
_start:
{
lean_object* v___x_3996_; 
v___x_3996_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v_place_3993_, v_a_3994_);
return v___x_3996_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___boxed(lean_object* v_00_u03b1_3997_, lean_object* v_place_3998_, lean_object* v_a_3999_, lean_object* v___y_4000_){
_start:
{
lean_object* v_res_4001_; 
v_res_4001_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1(v_00_u03b1_3997_, v_place_3998_, v_a_3999_);
lean_dec(v_a_3999_);
return v_res_4001_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__0(lean_object* v___y_4002_){
_start:
{
if (lean_ptr_tag(v___y_4002_) == 0)
{
lean_object* v_a_4003_; lean_object* v___x_4005_; uint8_t v_isShared_4006_; uint8_t v_isSharedCheck_4010_; 
v_a_4003_ = lean_ctor_get(v___y_4002_, 0);
v_isSharedCheck_4010_ = !lean_is_exclusive(v___y_4002_);
if (v_isSharedCheck_4010_ == 0)
{
v___x_4005_ = v___y_4002_;
v_isShared_4006_ = v_isSharedCheck_4010_;
goto v_resetjp_4004_;
}
else
{
lean_inc(v_a_4003_);
lean_dec(v___y_4002_);
v___x_4005_ = lean_box(0);
v_isShared_4006_ = v_isSharedCheck_4010_;
goto v_resetjp_4004_;
}
v_resetjp_4004_:
{
lean_object* v___x_4008_; 
if (v_isShared_4006_ == 0)
{
v___x_4008_ = v___x_4005_;
goto v_reusejp_4007_;
}
else
{
lean_object* v_reuseFailAlloc_4009_; 
v_reuseFailAlloc_4009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4009_, 0, v_a_4003_);
v___x_4008_ = v_reuseFailAlloc_4009_;
goto v_reusejp_4007_;
}
v_reusejp_4007_:
{
return v___x_4008_;
}
}
}
else
{
lean_object* v_a_4011_; lean_object* v___x_4013_; uint8_t v_isShared_4014_; uint8_t v_isSharedCheck_4019_; 
v_a_4011_ = lean_ctor_get(v___y_4002_, 0);
v_isSharedCheck_4019_ = !lean_is_exclusive(v___y_4002_);
if (v_isSharedCheck_4019_ == 0)
{
v___x_4013_ = v___y_4002_;
v_isShared_4014_ = v_isSharedCheck_4019_;
goto v_resetjp_4012_;
}
else
{
lean_inc(v_a_4011_);
lean_dec(v___y_4002_);
v___x_4013_ = lean_box(0);
v_isShared_4014_ = v_isSharedCheck_4019_;
goto v_resetjp_4012_;
}
v_resetjp_4012_:
{
lean_object* v_fst_4015_; lean_object* v___x_4017_; 
v_fst_4015_ = lean_ctor_get(v_a_4011_, 0);
lean_inc(v_fst_4015_);
lean_dec(v_a_4011_);
if (v_isShared_4014_ == 0)
{
lean_ctor_set(v___x_4013_, 0, v_fst_4015_);
v___x_4017_ = v___x_4013_;
goto v_reusejp_4016_;
}
else
{
lean_object* v_reuseFailAlloc_4018_; 
v_reuseFailAlloc_4018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4018_, 0, v_fst_4015_);
v___x_4017_ = v_reuseFailAlloc_4018_;
goto v_reusejp_4016_;
}
v_reusejp_4016_:
{
return v___x_4017_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1(lean_object* v_mutex_4020_, lean_object* v_x_4021_){
_start:
{
lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; 
v___x_4023_ = lean_io_basemutex_unlock(v_mutex_4020_);
v___x_4024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4024_, 0, v___x_4023_);
v___x_4025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4025_, 0, v___x_4024_);
return v___x_4025_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1___boxed(lean_object* v_mutex_4026_, lean_object* v_x_4027_, lean_object* v___y_4028_){
_start:
{
lean_object* v_res_4029_; 
v_res_4029_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1(v_mutex_4026_, v_x_4027_);
lean_dec(v_x_4027_);
lean_dec(v_mutex_4026_);
return v_res_4029_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2(lean_object* v_k_4030_, lean_object* v_ref_4031_, lean_object* v_x_4032_){
_start:
{
if (lean_ptr_tag(v_x_4032_) == 0)
{
lean_object* v_a_4034_; lean_object* v___x_4036_; uint8_t v_isShared_4037_; uint8_t v_isSharedCheck_4042_; 
lean_dec(v_ref_4031_);
lean_dec_ref(v_k_4030_);
v_a_4034_ = lean_ctor_get(v_x_4032_, 0);
v_isSharedCheck_4042_ = !lean_is_exclusive(v_x_4032_);
if (v_isSharedCheck_4042_ == 0)
{
v___x_4036_ = v_x_4032_;
v_isShared_4037_ = v_isSharedCheck_4042_;
goto v_resetjp_4035_;
}
else
{
lean_inc(v_a_4034_);
lean_dec(v_x_4032_);
v___x_4036_ = lean_box(0);
v_isShared_4037_ = v_isSharedCheck_4042_;
goto v_resetjp_4035_;
}
v_resetjp_4035_:
{
lean_object* v___x_4039_; 
if (v_isShared_4037_ == 0)
{
v___x_4039_ = v___x_4036_;
goto v_reusejp_4038_;
}
else
{
lean_object* v_reuseFailAlloc_4041_; 
v_reuseFailAlloc_4041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4041_, 0, v_a_4034_);
v___x_4039_ = v_reuseFailAlloc_4041_;
goto v_reusejp_4038_;
}
v_reusejp_4038_:
{
lean_object* v___x_4040_; 
v___x_4040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4039_);
return v___x_4040_;
}
}
}
else
{
lean_object* v___x_4043_; 
lean_dec_ref_known(v_x_4032_, 1);
v___x_4043_ = lean_apply_2(v_k_4030_, v_ref_4031_, lean_box(0));
return v___x_4043_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2___boxed(lean_object* v_k_4044_, lean_object* v_ref_4045_, lean_object* v_x_4046_, lean_object* v___y_4047_){
_start:
{
lean_object* v_res_4048_; 
v_res_4048_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2(v_k_4044_, v_ref_4045_, v_x_4046_);
return v_res_4048_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3(lean_object* v_mutex_4049_, lean_object* v___f_4050_){
_start:
{
lean_object* v___x_4052_; uint8_t v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; 
v___x_4052_ = lean_unsigned_to_nat(0u);
v___x_4053_ = 0;
v___x_4054_ = lean_io_basemutex_lock(v_mutex_4049_);
v___x_4055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4055_, 0, v___x_4054_);
v___x_4056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4056_, 0, v___x_4055_);
v___x_4057_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4052_, v___x_4053_, v___x_4056_, v___f_4050_);
return v___x_4057_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3___boxed(lean_object* v_mutex_4058_, lean_object* v___f_4059_, lean_object* v___y_4060_){
_start:
{
lean_object* v_res_4061_; 
v_res_4061_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3(v_mutex_4058_, v___f_4059_);
lean_dec(v_mutex_4058_);
return v_res_4061_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(lean_object* v_mutex_4063_, lean_object* v_k_4064_){
_start:
{
lean_object* v_ref_4066_; lean_object* v_mutex_4067_; lean_object* v___f_4068_; lean_object* v___f_4069_; lean_object* v___f_4070_; lean_object* v___f_4071_; lean_object* v___x_4072_; uint8_t v___x_4073_; lean_object* v___x_4074_; lean_object* v___y_4076_; 
v_ref_4066_ = lean_ctor_get(v_mutex_4063_, 0);
lean_inc(v_ref_4066_);
v_mutex_4067_ = lean_ctor_get(v_mutex_4063_, 1);
lean_inc_n(v_mutex_4067_, 2);
lean_dec_ref(v_mutex_4063_);
v___f_4068_ = ((lean_object*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___closed__0));
v___f_4069_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4069_, 0, v_mutex_4067_);
v___f_4070_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4070_, 0, v_k_4064_);
lean_closure_set(v___f_4070_, 1, v_ref_4066_);
v___f_4071_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___lam__3___boxed), 3, 2);
lean_closure_set(v___f_4071_, 0, v_mutex_4067_);
lean_closure_set(v___f_4071_, 1, v___f_4070_);
v___x_4072_ = lean_unsigned_to_nat(0u);
v___x_4073_ = 0;
v___x_4074_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v___f_4071_, v___f_4069_, v___x_4072_, v___x_4073_);
if (lean_ptr_tag(v___x_4074_) == 0)
{
lean_object* v_a_4078_; 
v_a_4078_ = lean_ctor_get(v___x_4074_, 0);
lean_inc(v_a_4078_);
lean_dec_ref_known(v___x_4074_, 1);
if (lean_obj_tag(v_a_4078_) == 0)
{
lean_object* v_a_4079_; lean_object* v___x_4081_; uint8_t v_isShared_4082_; uint8_t v_isSharedCheck_4086_; 
v_a_4079_ = lean_ctor_get(v_a_4078_, 0);
v_isSharedCheck_4086_ = !lean_is_exclusive(v_a_4078_);
if (v_isSharedCheck_4086_ == 0)
{
v___x_4081_ = v_a_4078_;
v_isShared_4082_ = v_isSharedCheck_4086_;
goto v_resetjp_4080_;
}
else
{
lean_inc(v_a_4079_);
lean_dec(v_a_4078_);
v___x_4081_ = lean_box(0);
v_isShared_4082_ = v_isSharedCheck_4086_;
goto v_resetjp_4080_;
}
v_resetjp_4080_:
{
lean_object* v___x_4084_; 
if (v_isShared_4082_ == 0)
{
v___x_4084_ = v___x_4081_;
goto v_reusejp_4083_;
}
else
{
lean_object* v_reuseFailAlloc_4085_; 
v_reuseFailAlloc_4085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4085_, 0, v_a_4079_);
v___x_4084_ = v_reuseFailAlloc_4085_;
goto v_reusejp_4083_;
}
v_reusejp_4083_:
{
v___y_4076_ = v___x_4084_;
goto v___jp_4075_;
}
}
}
else
{
lean_object* v_a_4087_; lean_object* v___x_4089_; uint8_t v_isShared_4090_; uint8_t v_isSharedCheck_4095_; 
v_a_4087_ = lean_ctor_get(v_a_4078_, 0);
v_isSharedCheck_4095_ = !lean_is_exclusive(v_a_4078_);
if (v_isSharedCheck_4095_ == 0)
{
v___x_4089_ = v_a_4078_;
v_isShared_4090_ = v_isSharedCheck_4095_;
goto v_resetjp_4088_;
}
else
{
lean_inc(v_a_4087_);
lean_dec(v_a_4078_);
v___x_4089_ = lean_box(0);
v_isShared_4090_ = v_isSharedCheck_4095_;
goto v_resetjp_4088_;
}
v_resetjp_4088_:
{
lean_object* v_fst_4091_; lean_object* v___x_4093_; 
v_fst_4091_ = lean_ctor_get(v_a_4087_, 0);
lean_inc(v_fst_4091_);
lean_dec(v_a_4087_);
if (v_isShared_4090_ == 0)
{
lean_ctor_set(v___x_4089_, 0, v_fst_4091_);
v___x_4093_ = v___x_4089_;
goto v_reusejp_4092_;
}
else
{
lean_object* v_reuseFailAlloc_4094_; 
v_reuseFailAlloc_4094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4094_, 0, v_fst_4091_);
v___x_4093_ = v_reuseFailAlloc_4094_;
goto v_reusejp_4092_;
}
v_reusejp_4092_:
{
v___y_4076_ = v___x_4093_;
goto v___jp_4075_;
}
}
}
}
else
{
lean_object* v_a_4096_; lean_object* v___x_4098_; uint8_t v_isShared_4099_; uint8_t v_isSharedCheck_4104_; 
v_a_4096_ = lean_ctor_get(v___x_4074_, 0);
v_isSharedCheck_4104_ = !lean_is_exclusive(v___x_4074_);
if (v_isSharedCheck_4104_ == 0)
{
v___x_4098_ = v___x_4074_;
v_isShared_4099_ = v_isSharedCheck_4104_;
goto v_resetjp_4097_;
}
else
{
lean_inc(v_a_4096_);
lean_dec(v___x_4074_);
v___x_4098_ = lean_box(0);
v_isShared_4099_ = v_isSharedCheck_4104_;
goto v_resetjp_4097_;
}
v_resetjp_4097_:
{
lean_object* v___x_4100_; lean_object* v___x_4102_; 
v___x_4100_ = lean_task_map(v___f_4068_, v_a_4096_, v___x_4072_, v___x_4073_);
if (v_isShared_4099_ == 0)
{
lean_ctor_set(v___x_4098_, 0, v___x_4100_);
v___x_4102_ = v___x_4098_;
goto v_reusejp_4101_;
}
else
{
lean_object* v_reuseFailAlloc_4103_; 
v_reuseFailAlloc_4103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4103_, 0, v___x_4100_);
v___x_4102_ = v_reuseFailAlloc_4103_;
goto v_reusejp_4101_;
}
v_reusejp_4101_:
{
return v___x_4102_;
}
}
}
v___jp_4075_:
{
lean_object* v___x_4077_; 
v___x_4077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4077_, 0, v___y_4076_);
return v___x_4077_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg___boxed(lean_object* v_mutex_4105_, lean_object* v_k_4106_, lean_object* v___y_4107_){
_start:
{
lean_object* v_res_4108_; 
v_res_4108_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(v_mutex_4105_, v_k_4106_);
return v_res_4108_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2(lean_object* v_00_u03b1_4109_, lean_object* v_00_u03b2_4110_, lean_object* v_mutex_4111_, lean_object* v_k_4112_){
_start:
{
lean_object* v___x_4114_; 
v___x_4114_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___redArg(v_mutex_4111_, v_k_4112_);
return v___x_4114_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed(lean_object* v_00_u03b1_4115_, lean_object* v_00_u03b2_4116_, lean_object* v_mutex_4117_, lean_object* v_k_4118_, lean_object* v___y_4119_){
_start:
{
lean_object* v_res_4120_; 
v_res_4120_ = l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2(v_00_u03b1_4115_, v_00_u03b2_4116_, v_mutex_4117_, v_k_4118_);
return v_res_4120_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0(lean_object* v_producers_4125_, lean_object* v_capacity_4126_, lean_object* v_size_4127_, lean_object* v_buffer_4128_, lean_object* v_write_4129_, lean_object* v_read_4130_, lean_object* v_receivers_4131_, lean_object* v_nextId_4132_, uint8_t v_closed_4133_, lean_object* v_pos_4134_, lean_object* v___y_4135_, lean_object* v_x_4136_){
_start:
{
if (lean_ptr_tag(v_x_4136_) == 0)
{
lean_object* v_a_4138_; lean_object* v___x_4140_; uint8_t v_isShared_4141_; uint8_t v_isSharedCheck_4146_; 
lean_dec(v_pos_4134_);
lean_dec(v_nextId_4132_);
lean_dec(v_receivers_4131_);
lean_dec(v_read_4130_);
lean_dec(v_write_4129_);
lean_dec_ref(v_buffer_4128_);
lean_dec(v_size_4127_);
lean_dec(v_capacity_4126_);
lean_dec_ref(v_producers_4125_);
v_a_4138_ = lean_ctor_get(v_x_4136_, 0);
v_isSharedCheck_4146_ = !lean_is_exclusive(v_x_4136_);
if (v_isSharedCheck_4146_ == 0)
{
v___x_4140_ = v_x_4136_;
v_isShared_4141_ = v_isSharedCheck_4146_;
goto v_resetjp_4139_;
}
else
{
lean_inc(v_a_4138_);
lean_dec(v_x_4136_);
v___x_4140_ = lean_box(0);
v_isShared_4141_ = v_isSharedCheck_4146_;
goto v_resetjp_4139_;
}
v_resetjp_4139_:
{
lean_object* v___x_4143_; 
if (v_isShared_4141_ == 0)
{
v___x_4143_ = v___x_4140_;
goto v_reusejp_4142_;
}
else
{
lean_object* v_reuseFailAlloc_4145_; 
v_reuseFailAlloc_4145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4145_, 0, v_a_4138_);
v___x_4143_ = v_reuseFailAlloc_4145_;
goto v_reusejp_4142_;
}
v_reusejp_4142_:
{
lean_object* v___x_4144_; 
v___x_4144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4144_, 0, v___x_4143_);
return v___x_4144_;
}
}
}
else
{
lean_object* v_a_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; 
v_a_4147_ = lean_ctor_get(v_x_4136_, 0);
lean_inc(v_a_4147_);
lean_dec_ref_known(v_x_4136_, 1);
v___x_4148_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_4148_, 0, v_producers_4125_);
lean_ctor_set(v___x_4148_, 1, v_a_4147_);
lean_ctor_set(v___x_4148_, 2, v_capacity_4126_);
lean_ctor_set(v___x_4148_, 3, v_size_4127_);
lean_ctor_set(v___x_4148_, 4, v_buffer_4128_);
lean_ctor_set(v___x_4148_, 5, v_write_4129_);
lean_ctor_set(v___x_4148_, 6, v_read_4130_);
lean_ctor_set(v___x_4148_, 7, v_receivers_4131_);
lean_ctor_set(v___x_4148_, 8, v_nextId_4132_);
lean_ctor_set(v___x_4148_, 9, v_pos_4134_);
lean_ctor_set_uint8(v___x_4148_, sizeof(void*)*10, v_closed_4133_);
v___x_4149_ = lean_st_ref_swap(v___y_4135_, v___x_4148_);
lean_dec(v___x_4149_);
v___x_4150_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
return v___x_4150_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___boxed(lean_object* v_producers_4151_, lean_object* v_capacity_4152_, lean_object* v_size_4153_, lean_object* v_buffer_4154_, lean_object* v_write_4155_, lean_object* v_read_4156_, lean_object* v_receivers_4157_, lean_object* v_nextId_4158_, lean_object* v_closed_4159_, lean_object* v_pos_4160_, lean_object* v___y_4161_, lean_object* v_x_4162_, lean_object* v___y_4163_){
_start:
{
uint8_t v_closed_boxed_4164_; lean_object* v_res_4165_; 
v_closed_boxed_4164_ = lean_unbox(v_closed_4159_);
v_res_4165_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0(v_producers_4151_, v_capacity_4152_, v_size_4153_, v_buffer_4154_, v_write_4155_, v_read_4156_, v_receivers_4157_, v_nextId_4158_, v_closed_boxed_4164_, v_pos_4160_, v___y_4161_, v_x_4162_);
lean_dec(v___y_4161_);
return v_res_4165_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0(lean_object* v_x_4166_){
_start:
{
if (lean_ptr_tag(v_x_4166_) == 0)
{
lean_object* v___x_4168_; 
v___x_4168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4168_, 0, v_x_4166_);
return v___x_4168_;
}
else
{
lean_object* v_a_4169_; lean_object* v___x_4171_; uint8_t v_isShared_4172_; uint8_t v_isSharedCheck_4178_; 
v_a_4169_ = lean_ctor_get(v_x_4166_, 0);
v_isSharedCheck_4178_ = !lean_is_exclusive(v_x_4166_);
if (v_isSharedCheck_4178_ == 0)
{
v___x_4171_ = v_x_4166_;
v_isShared_4172_ = v_isSharedCheck_4178_;
goto v_resetjp_4170_;
}
else
{
lean_inc(v_a_4169_);
lean_dec(v_x_4166_);
v___x_4171_ = lean_box(0);
v_isShared_4172_ = v_isSharedCheck_4178_;
goto v_resetjp_4170_;
}
v_resetjp_4170_:
{
lean_object* v___x_4173_; lean_object* v___x_4175_; 
v___x_4173_ = l_List_reverse___redArg(v_a_4169_);
if (v_isShared_4172_ == 0)
{
lean_ctor_set(v___x_4171_, 0, v___x_4173_);
v___x_4175_ = v___x_4171_;
goto v_reusejp_4174_;
}
else
{
lean_object* v_reuseFailAlloc_4177_; 
v_reuseFailAlloc_4177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4177_, 0, v___x_4173_);
v___x_4175_ = v_reuseFailAlloc_4177_;
goto v_reusejp_4174_;
}
v_reusejp_4174_:
{
lean_object* v___x_4176_; 
v___x_4176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4176_, 0, v___x_4175_);
return v___x_4176_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0___boxed(lean_object* v_x_4179_, lean_object* v___y_4180_){
_start:
{
lean_object* v_res_4181_; 
v_res_4181_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__0(v_x_4179_);
return v_res_4181_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2(lean_object* v_a_4182_, lean_object* v___x_4183_, lean_object* v_x_4184_){
_start:
{
if (lean_ptr_tag(v_x_4184_) == 0)
{
lean_object* v_a_4186_; lean_object* v___x_4188_; uint8_t v_isShared_4189_; uint8_t v_isSharedCheck_4194_; 
lean_dec(v___x_4183_);
lean_dec(v_a_4182_);
v_a_4186_ = lean_ctor_get(v_x_4184_, 0);
v_isSharedCheck_4194_ = !lean_is_exclusive(v_x_4184_);
if (v_isSharedCheck_4194_ == 0)
{
v___x_4188_ = v_x_4184_;
v_isShared_4189_ = v_isSharedCheck_4194_;
goto v_resetjp_4187_;
}
else
{
lean_inc(v_a_4186_);
lean_dec(v_x_4184_);
v___x_4188_ = lean_box(0);
v_isShared_4189_ = v_isSharedCheck_4194_;
goto v_resetjp_4187_;
}
v_resetjp_4187_:
{
lean_object* v___x_4191_; 
if (v_isShared_4189_ == 0)
{
v___x_4191_ = v___x_4188_;
goto v_reusejp_4190_;
}
else
{
lean_object* v_reuseFailAlloc_4193_; 
v_reuseFailAlloc_4193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4193_, 0, v_a_4186_);
v___x_4191_ = v_reuseFailAlloc_4193_;
goto v_reusejp_4190_;
}
v_reusejp_4190_:
{
lean_object* v___x_4192_; 
v___x_4192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4192_, 0, v___x_4191_);
return v___x_4192_;
}
}
}
else
{
lean_object* v_a_4195_; lean_object* v___x_4197_; uint8_t v_isShared_4198_; uint8_t v_isSharedCheck_4211_; 
v_a_4195_ = lean_ctor_get(v_x_4184_, 0);
v_isSharedCheck_4211_ = !lean_is_exclusive(v_x_4184_);
if (v_isSharedCheck_4211_ == 0)
{
v___x_4197_ = v_x_4184_;
v_isShared_4198_ = v_isSharedCheck_4211_;
goto v_resetjp_4196_;
}
else
{
lean_inc(v_a_4195_);
lean_dec(v_x_4184_);
v___x_4197_ = lean_box(0);
v_isShared_4198_ = v_isSharedCheck_4211_;
goto v_resetjp_4196_;
}
v_resetjp_4196_:
{
uint8_t v___x_4199_; 
v___x_4199_ = l_List_isEmpty___redArg(v_a_4182_);
if (v___x_4199_ == 0)
{
lean_object* v___x_4200_; lean_object* v___x_4202_; 
lean_dec(v___x_4183_);
v___x_4200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4200_, 0, v_a_4195_);
lean_ctor_set(v___x_4200_, 1, v_a_4182_);
if (v_isShared_4198_ == 0)
{
lean_ctor_set(v___x_4197_, 0, v___x_4200_);
v___x_4202_ = v___x_4197_;
goto v_reusejp_4201_;
}
else
{
lean_object* v_reuseFailAlloc_4204_; 
v_reuseFailAlloc_4204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4204_, 0, v___x_4200_);
v___x_4202_ = v_reuseFailAlloc_4204_;
goto v_reusejp_4201_;
}
v_reusejp_4201_:
{
lean_object* v___x_4203_; 
v___x_4203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4203_, 0, v___x_4202_);
return v___x_4203_;
}
}
else
{
lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4208_; 
lean_dec(v_a_4182_);
v___x_4205_ = l_List_reverse___redArg(v_a_4195_);
v___x_4206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4206_, 0, v___x_4183_);
lean_ctor_set(v___x_4206_, 1, v___x_4205_);
if (v_isShared_4198_ == 0)
{
lean_ctor_set(v___x_4197_, 0, v___x_4206_);
v___x_4208_ = v___x_4197_;
goto v_reusejp_4207_;
}
else
{
lean_object* v_reuseFailAlloc_4210_; 
v_reuseFailAlloc_4210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4210_, 0, v___x_4206_);
v___x_4208_ = v_reuseFailAlloc_4210_;
goto v_reusejp_4207_;
}
v_reusejp_4207_:
{
lean_object* v___x_4209_; 
v___x_4209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4209_, 0, v___x_4208_);
return v___x_4209_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2___boxed(lean_object* v_a_4212_, lean_object* v___x_4213_, lean_object* v_x_4214_, lean_object* v___y_4215_){
_start:
{
lean_object* v_res_4216_; 
v_res_4216_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2(v_a_4212_, v___x_4213_, v_x_4214_);
return v_res_4216_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1(lean_object* v_x_4217_){
_start:
{
uint8_t v___y_4220_; 
if (lean_ptr_tag(v_x_4217_) == 0)
{
lean_object* v___x_4224_; 
v___x_4224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4224_, 0, v_x_4217_);
return v___x_4224_;
}
else
{
lean_object* v_a_4225_; uint8_t v___x_4226_; 
v_a_4225_ = lean_ctor_get(v_x_4217_, 0);
lean_inc(v_a_4225_);
lean_dec_ref_known(v_x_4217_, 1);
v___x_4226_ = lean_unbox(v_a_4225_);
lean_dec(v_a_4225_);
if (v___x_4226_ == 0)
{
uint8_t v___x_4227_; 
v___x_4227_ = 1;
v___y_4220_ = v___x_4227_;
goto v___jp_4219_;
}
else
{
uint8_t v___x_4228_; 
v___x_4228_ = 0;
v___y_4220_ = v___x_4228_;
goto v___jp_4219_;
}
}
v___jp_4219_:
{
lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; 
v___x_4221_ = lean_box(v___y_4220_);
v___x_4222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4222_, 0, v___x_4221_);
v___x_4223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4223_, 0, v___x_4222_);
return v___x_4223_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1___boxed(lean_object* v_x_4229_, lean_object* v___y_4230_){
_start:
{
lean_object* v_res_4231_; 
v_res_4231_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__1(v_x_4229_);
return v_res_4231_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0___boxed(lean_object* v_tail_4232_, lean_object* v_x_4233_, lean_object* v_head_4234_, lean_object* v_x_4235_, lean_object* v___y_4236_){
_start:
{
lean_object* v_res_4237_; 
v_res_4237_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0(v_tail_4232_, v_x_4233_, v_head_4234_, v_x_4235_);
return v_res_4237_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(lean_object* v_x_4244_, lean_object* v_x_4245_){
_start:
{
if (!lean_is_scalar(v_x_4244_))
{
lean_object* v_head_4249_; lean_object* v_tail_4250_; lean_object* v_waiter_4251_; lean_object* v___f_4252_; lean_object* v___x_4253_; uint8_t v___x_4254_; 
v_head_4249_ = lean_ctor_get(v_x_4244_, 0);
lean_inc(v_head_4249_);
v_tail_4250_ = lean_ctor_get(v_x_4244_, 1);
lean_inc(v_tail_4250_);
lean_dec_ref_known(v_x_4244_, 2);
v_waiter_4251_ = lean_ctor_get(v_head_4249_, 1);
lean_inc(v_waiter_4251_);
v___f_4252_ = lean_alloc_closure((void*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4252_, 0, v_tail_4250_);
lean_closure_set(v___f_4252_, 1, v_x_4245_);
lean_closure_set(v___f_4252_, 2, v_head_4249_);
v___x_4253_ = lean_unsigned_to_nat(0u);
v___x_4254_ = 0;
if (!lean_is_scalar(v_waiter_4251_))
{
lean_object* v_val_4257_; lean_object* v___x_4259_; uint8_t v_isShared_4260_; uint8_t v_isSharedCheck_4270_; 
v_val_4257_ = lean_ctor_get(v_waiter_4251_, 0);
v_isSharedCheck_4270_ = !lean_is_exclusive(v_waiter_4251_);
if (v_isSharedCheck_4270_ == 0)
{
v___x_4259_ = v_waiter_4251_;
v_isShared_4260_ = v_isSharedCheck_4270_;
goto v_resetjp_4258_;
}
else
{
lean_inc(v_val_4257_);
lean_dec(v_waiter_4251_);
v___x_4259_ = lean_box(0);
v_isShared_4260_ = v_isSharedCheck_4270_;
goto v_resetjp_4258_;
}
v_resetjp_4258_:
{
lean_object* v_finished_4261_; lean_object* v___f_4262_; lean_object* v___x_4263_; lean_object* v___x_4265_; 
v_finished_4261_ = lean_ctor_get(v_val_4257_, 0);
lean_inc(v_finished_4261_);
lean_dec(v_val_4257_);
v___f_4262_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__2));
v___x_4263_ = lean_st_ref_get(v_finished_4261_);
lean_dec(v_finished_4261_);
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 0, v___x_4263_);
v___x_4265_ = v___x_4259_;
goto v_reusejp_4264_;
}
else
{
lean_object* v_reuseFailAlloc_4269_; 
v_reuseFailAlloc_4269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4269_, 0, v___x_4263_);
v___x_4265_ = v_reuseFailAlloc_4269_;
goto v_reusejp_4264_;
}
v_reusejp_4264_:
{
lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; 
v___x_4266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4266_, 0, v___x_4265_);
v___x_4267_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4253_, v___x_4254_, v___x_4266_, v___f_4262_);
v___x_4268_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4253_, v___x_4254_, v___x_4267_, v___f_4252_);
return v___x_4268_;
}
}
}
else
{
lean_object* v___x_4255_; lean_object* v___x_4256_; 
v___x_4255_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1));
v___x_4256_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4253_, v___x_4254_, v___x_4255_, v___f_4252_);
return v___x_4256_;
}
}
else
{
lean_object* v___x_4247_; lean_object* v___x_4248_; 
v___x_4247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4247_, 0, v_x_4245_);
v___x_4248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4248_, 0, v___x_4247_);
return v___x_4248_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___lam__0(lean_object* v_tail_4271_, lean_object* v_x_4272_, lean_object* v_head_4273_, lean_object* v_x_4274_){
_start:
{
if (lean_ptr_tag(v_x_4274_) == 0)
{
lean_object* v_a_4276_; lean_object* v___x_4278_; uint8_t v_isShared_4279_; uint8_t v_isSharedCheck_4284_; 
lean_dec_ref(v_head_4273_);
lean_dec(v_x_4272_);
lean_dec(v_tail_4271_);
v_a_4276_ = lean_ctor_get(v_x_4274_, 0);
v_isSharedCheck_4284_ = !lean_is_exclusive(v_x_4274_);
if (v_isSharedCheck_4284_ == 0)
{
v___x_4278_ = v_x_4274_;
v_isShared_4279_ = v_isSharedCheck_4284_;
goto v_resetjp_4277_;
}
else
{
lean_inc(v_a_4276_);
lean_dec(v_x_4274_);
v___x_4278_ = lean_box(0);
v_isShared_4279_ = v_isSharedCheck_4284_;
goto v_resetjp_4277_;
}
v_resetjp_4277_:
{
lean_object* v___x_4281_; 
if (v_isShared_4279_ == 0)
{
v___x_4281_ = v___x_4278_;
goto v_reusejp_4280_;
}
else
{
lean_object* v_reuseFailAlloc_4283_; 
v_reuseFailAlloc_4283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4283_, 0, v_a_4276_);
v___x_4281_ = v_reuseFailAlloc_4283_;
goto v_reusejp_4280_;
}
v_reusejp_4280_:
{
lean_object* v___x_4282_; 
v___x_4282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4282_, 0, v___x_4281_);
return v___x_4282_;
}
}
}
else
{
lean_object* v_a_4285_; uint8_t v___x_4286_; 
v_a_4285_ = lean_ctor_get(v_x_4274_, 0);
lean_inc(v_a_4285_);
lean_dec_ref_known(v_x_4274_, 1);
v___x_4286_ = lean_unbox(v_a_4285_);
lean_dec(v_a_4285_);
if (v___x_4286_ == 0)
{
lean_object* v___x_4287_; 
lean_dec_ref(v_head_4273_);
v___x_4287_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_tail_4271_, v_x_4272_);
return v___x_4287_;
}
else
{
lean_object* v___x_4288_; lean_object* v___x_4289_; 
v___x_4288_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4288_, 0, v_head_4273_);
lean_ctor_set(v___x_4288_, 1, v_x_4272_);
v___x_4289_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_tail_4271_, v___x_4288_);
return v___x_4289_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___boxed(lean_object* v_x_4290_, lean_object* v_x_4291_, lean_object* v___y_4292_){
_start:
{
lean_object* v_res_4293_; 
v_res_4293_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_x_4290_, v_x_4291_);
return v_res_4293_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1(lean_object* v___x_4294_, lean_object* v_eList_4295_, lean_object* v___f_4296_, lean_object* v_x_4297_){
_start:
{
if (lean_ptr_tag(v_x_4297_) == 0)
{
lean_object* v_a_4299_; lean_object* v___x_4301_; uint8_t v_isShared_4302_; uint8_t v_isSharedCheck_4307_; 
lean_dec_ref(v___f_4296_);
lean_dec(v_eList_4295_);
lean_dec(v___x_4294_);
v_a_4299_ = lean_ctor_get(v_x_4297_, 0);
v_isSharedCheck_4307_ = !lean_is_exclusive(v_x_4297_);
if (v_isSharedCheck_4307_ == 0)
{
v___x_4301_ = v_x_4297_;
v_isShared_4302_ = v_isSharedCheck_4307_;
goto v_resetjp_4300_;
}
else
{
lean_inc(v_a_4299_);
lean_dec(v_x_4297_);
v___x_4301_ = lean_box(0);
v_isShared_4302_ = v_isSharedCheck_4307_;
goto v_resetjp_4300_;
}
v_resetjp_4300_:
{
lean_object* v___x_4304_; 
if (v_isShared_4302_ == 0)
{
v___x_4304_ = v___x_4301_;
goto v_reusejp_4303_;
}
else
{
lean_object* v_reuseFailAlloc_4306_; 
v_reuseFailAlloc_4306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4306_, 0, v_a_4299_);
v___x_4304_ = v_reuseFailAlloc_4306_;
goto v_reusejp_4303_;
}
v_reusejp_4303_:
{
lean_object* v___x_4305_; 
v___x_4305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4305_, 0, v___x_4304_);
return v___x_4305_;
}
}
}
else
{
lean_object* v_a_4308_; lean_object* v___f_4309_; lean_object* v___x_4310_; uint8_t v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; 
v_a_4308_ = lean_ctor_get(v_x_4297_, 0);
lean_inc(v_a_4308_);
lean_dec_ref_known(v_x_4297_, 1);
lean_inc(v___x_4294_);
v___f_4309_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4309_, 0, v_a_4308_);
lean_closure_set(v___f_4309_, 1, v___x_4294_);
v___x_4310_ = lean_unsigned_to_nat(0u);
v___x_4311_ = 0;
v___x_4312_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_eList_4295_, v___x_4294_);
v___x_4313_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4310_, v___x_4311_, v___x_4312_, v___f_4296_);
v___x_4314_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4310_, v___x_4311_, v___x_4313_, v___f_4309_);
return v___x_4314_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1___boxed(lean_object* v___x_4315_, lean_object* v_eList_4316_, lean_object* v___f_4317_, lean_object* v_x_4318_, lean_object* v___y_4319_){
_start:
{
lean_object* v_res_4320_; 
v_res_4320_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1(v___x_4315_, v_eList_4316_, v___f_4317_, v_x_4318_);
return v_res_4320_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(lean_object* v_q_4322_, lean_object* v___y_4323_){
_start:
{
lean_object* v_eList_4325_; lean_object* v_dList_4326_; lean_object* v___f_4327_; lean_object* v___x_4328_; lean_object* v___f_4329_; lean_object* v___x_4330_; uint8_t v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; 
v_eList_4325_ = lean_ctor_get(v_q_4322_, 0);
lean_inc(v_eList_4325_);
v_dList_4326_ = lean_ctor_get(v_q_4322_, 1);
lean_inc(v_dList_4326_);
lean_dec_ref(v_q_4322_);
v___f_4327_ = ((lean_object*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___closed__0));
v___x_4328_ = lean_box(0);
v___f_4329_ = lean_alloc_closure((void*)(l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4329_, 0, v___x_4328_);
lean_closure_set(v___f_4329_, 1, v_eList_4325_);
lean_closure_set(v___f_4329_, 2, v___f_4327_);
v___x_4330_ = lean_unsigned_to_nat(0u);
v___x_4331_ = 0;
v___x_4332_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_dList_4326_, v___x_4328_);
v___x_4333_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4330_, v___x_4331_, v___x_4332_, v___f_4327_);
v___x_4334_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4330_, v___x_4331_, v___x_4333_, v___f_4329_);
return v___x_4334_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg___boxed(lean_object* v_q_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_){
_start:
{
lean_object* v_res_4338_; 
v_res_4338_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(v_q_4335_, v___y_4336_);
lean_dec(v___y_4336_);
return v_res_4338_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1(lean_object* v___y_4339_, lean_object* v_x_4340_){
_start:
{
if (lean_ptr_tag(v_x_4340_) == 0)
{
lean_object* v_a_4342_; lean_object* v___x_4344_; uint8_t v_isShared_4345_; uint8_t v_isSharedCheck_4350_; 
v_a_4342_ = lean_ctor_get(v_x_4340_, 0);
v_isSharedCheck_4350_ = !lean_is_exclusive(v_x_4340_);
if (v_isSharedCheck_4350_ == 0)
{
v___x_4344_ = v_x_4340_;
v_isShared_4345_ = v_isSharedCheck_4350_;
goto v_resetjp_4343_;
}
else
{
lean_inc(v_a_4342_);
lean_dec(v_x_4340_);
v___x_4344_ = lean_box(0);
v_isShared_4345_ = v_isSharedCheck_4350_;
goto v_resetjp_4343_;
}
v_resetjp_4343_:
{
lean_object* v___x_4347_; 
if (v_isShared_4345_ == 0)
{
v___x_4347_ = v___x_4344_;
goto v_reusejp_4346_;
}
else
{
lean_object* v_reuseFailAlloc_4349_; 
v_reuseFailAlloc_4349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4349_, 0, v_a_4342_);
v___x_4347_ = v_reuseFailAlloc_4349_;
goto v_reusejp_4346_;
}
v_reusejp_4346_:
{
lean_object* v___x_4348_; 
v___x_4348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4348_, 0, v___x_4347_);
return v___x_4348_;
}
}
}
else
{
lean_object* v_a_4351_; lean_object* v_producers_4352_; lean_object* v_waiters_4353_; lean_object* v_capacity_4354_; lean_object* v_size_4355_; lean_object* v_buffer_4356_; lean_object* v_write_4357_; lean_object* v_read_4358_; lean_object* v_receivers_4359_; lean_object* v_nextId_4360_; uint8_t v_closed_4361_; lean_object* v_pos_4362_; lean_object* v___x_4363_; lean_object* v___f_4364_; lean_object* v___x_4365_; uint8_t v___x_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; 
v_a_4351_ = lean_ctor_get(v_x_4340_, 0);
lean_inc(v_a_4351_);
lean_dec_ref_known(v_x_4340_, 1);
v_producers_4352_ = lean_ctor_get(v_a_4351_, 0);
lean_inc_ref(v_producers_4352_);
v_waiters_4353_ = lean_ctor_get(v_a_4351_, 1);
lean_inc_ref(v_waiters_4353_);
v_capacity_4354_ = lean_ctor_get(v_a_4351_, 2);
lean_inc(v_capacity_4354_);
v_size_4355_ = lean_ctor_get(v_a_4351_, 3);
lean_inc(v_size_4355_);
v_buffer_4356_ = lean_ctor_get(v_a_4351_, 4);
lean_inc_ref(v_buffer_4356_);
v_write_4357_ = lean_ctor_get(v_a_4351_, 5);
lean_inc(v_write_4357_);
v_read_4358_ = lean_ctor_get(v_a_4351_, 6);
lean_inc(v_read_4358_);
v_receivers_4359_ = lean_ctor_get(v_a_4351_, 7);
lean_inc(v_receivers_4359_);
v_nextId_4360_ = lean_ctor_get(v_a_4351_, 8);
lean_inc(v_nextId_4360_);
v_closed_4361_ = lean_ctor_get_uint8(v_a_4351_, sizeof(void*)*10);
v_pos_4362_ = lean_ctor_get(v_a_4351_, 9);
lean_inc(v_pos_4362_);
lean_dec(v_a_4351_);
v___x_4363_ = lean_box(v_closed_4361_);
lean_inc(v___y_4339_);
v___f_4364_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___boxed), 13, 11);
lean_closure_set(v___f_4364_, 0, v_producers_4352_);
lean_closure_set(v___f_4364_, 1, v_capacity_4354_);
lean_closure_set(v___f_4364_, 2, v_size_4355_);
lean_closure_set(v___f_4364_, 3, v_buffer_4356_);
lean_closure_set(v___f_4364_, 4, v_write_4357_);
lean_closure_set(v___f_4364_, 5, v_read_4358_);
lean_closure_set(v___f_4364_, 6, v_receivers_4359_);
lean_closure_set(v___f_4364_, 7, v_nextId_4360_);
lean_closure_set(v___f_4364_, 8, v___x_4363_);
lean_closure_set(v___f_4364_, 9, v_pos_4362_);
lean_closure_set(v___f_4364_, 10, v___y_4339_);
v___x_4365_ = lean_unsigned_to_nat(0u);
v___x_4366_ = 0;
v___x_4367_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(v_waiters_4353_, v___y_4339_);
v___x_4368_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4365_, v___x_4366_, v___x_4367_, v___f_4364_);
return v___x_4368_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1___boxed(lean_object* v___y_4369_, lean_object* v_x_4370_, lean_object* v___y_4371_){
_start:
{
lean_object* v_res_4372_; 
v_res_4372_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1(v___y_4369_, v_x_4370_);
lean_dec(v___y_4369_);
return v_res_4372_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2(lean_object* v___y_4373_){
_start:
{
lean_object* v___f_4375_; lean_object* v___x_4376_; uint8_t v___x_4377_; lean_object* v___x_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; lean_object* v___x_4381_; 
lean_inc(v___y_4373_);
v___f_4375_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4375_, 0, v___y_4373_);
v___x_4376_ = lean_unsigned_to_nat(0u);
v___x_4377_ = 0;
v___x_4378_ = lean_st_ref_get(v___y_4373_);
v___x_4379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4379_, 0, v___x_4378_);
v___x_4380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4380_, 0, v___x_4379_);
v___x_4381_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4376_, v___x_4377_, v___x_4380_, v___f_4375_);
return v___x_4381_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2___boxed(lean_object* v___y_4382_, lean_object* v___y_4383_){
_start:
{
lean_object* v_res_4384_; 
v_res_4384_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__2(v___y_4382_);
lean_dec(v___y_4382_);
return v_res_4384_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3(lean_object* v_ch_4385_, lean_object* v_waiter_4386_){
_start:
{
lean_object* v_val_4389_; lean_object* v___x_4391_; 
v___x_4391_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_registerAux___redArg(v_ch_4385_, v_waiter_4386_);
if (lean_ptr_tag(v___x_4391_) == 0)
{
lean_object* v_a_4392_; lean_object* v___x_4394_; uint8_t v_isShared_4395_; uint8_t v_isSharedCheck_4399_; 
v_a_4392_ = lean_ctor_get(v___x_4391_, 0);
v_isSharedCheck_4399_ = !lean_is_exclusive(v___x_4391_);
if (v_isSharedCheck_4399_ == 0)
{
v___x_4394_ = v___x_4391_;
v_isShared_4395_ = v_isSharedCheck_4399_;
goto v_resetjp_4393_;
}
else
{
lean_inc(v_a_4392_);
lean_dec(v___x_4391_);
v___x_4394_ = lean_box(0);
v_isShared_4395_ = v_isSharedCheck_4399_;
goto v_resetjp_4393_;
}
v_resetjp_4393_:
{
lean_object* v___x_4397_; 
if (v_isShared_4395_ == 0)
{
lean_ctor_set_tag(v___x_4394_, 1);
v___x_4397_ = v___x_4394_;
goto v_reusejp_4396_;
}
else
{
lean_object* v_reuseFailAlloc_4398_; 
v_reuseFailAlloc_4398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4398_, 0, v_a_4392_);
v___x_4397_ = v_reuseFailAlloc_4398_;
goto v_reusejp_4396_;
}
v_reusejp_4396_:
{
v_val_4389_ = v___x_4397_;
goto v___jp_4388_;
}
}
}
else
{
lean_object* v_a_4400_; lean_object* v___x_4402_; uint8_t v_isShared_4403_; uint8_t v_isSharedCheck_4407_; 
v_a_4400_ = lean_ctor_get(v___x_4391_, 0);
v_isSharedCheck_4407_ = !lean_is_exclusive(v___x_4391_);
if (v_isSharedCheck_4407_ == 0)
{
v___x_4402_ = v___x_4391_;
v_isShared_4403_ = v_isSharedCheck_4407_;
goto v_resetjp_4401_;
}
else
{
lean_inc(v_a_4400_);
lean_dec(v___x_4391_);
v___x_4402_ = lean_box(0);
v_isShared_4403_ = v_isSharedCheck_4407_;
goto v_resetjp_4401_;
}
v_resetjp_4401_:
{
lean_object* v___x_4405_; 
if (v_isShared_4403_ == 0)
{
lean_ctor_set_tag(v___x_4402_, 0);
v___x_4405_ = v___x_4402_;
goto v_reusejp_4404_;
}
else
{
lean_object* v_reuseFailAlloc_4406_; 
v_reuseFailAlloc_4406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4406_, 0, v_a_4400_);
v___x_4405_ = v_reuseFailAlloc_4406_;
goto v_reusejp_4404_;
}
v_reusejp_4404_:
{
v_val_4389_ = v___x_4405_;
goto v___jp_4388_;
}
}
}
v___jp_4388_:
{
lean_object* v___x_4390_; 
v___x_4390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4390_, 0, v_val_4389_);
return v___x_4390_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3___boxed(lean_object* v_ch_4408_, lean_object* v_waiter_4409_, lean_object* v___y_4410_){
_start:
{
lean_object* v_res_4411_; 
v_res_4411_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3(v_ch_4408_, v_waiter_4409_);
return v_res_4411_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4(lean_object* v_x_4412_){
_start:
{
if (lean_ptr_tag(v_x_4412_) == 0)
{
lean_object* v_a_4414_; lean_object* v___x_4416_; uint8_t v_isShared_4417_; uint8_t v_isSharedCheck_4422_; 
v_a_4414_ = lean_ctor_get(v_x_4412_, 0);
v_isSharedCheck_4422_ = !lean_is_exclusive(v_x_4412_);
if (v_isSharedCheck_4422_ == 0)
{
v___x_4416_ = v_x_4412_;
v_isShared_4417_ = v_isSharedCheck_4422_;
goto v_resetjp_4415_;
}
else
{
lean_inc(v_a_4414_);
lean_dec(v_x_4412_);
v___x_4416_ = lean_box(0);
v_isShared_4417_ = v_isSharedCheck_4422_;
goto v_resetjp_4415_;
}
v_resetjp_4415_:
{
lean_object* v___x_4419_; 
if (v_isShared_4417_ == 0)
{
v___x_4419_ = v___x_4416_;
goto v_reusejp_4418_;
}
else
{
lean_object* v_reuseFailAlloc_4421_; 
v_reuseFailAlloc_4421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4421_, 0, v_a_4414_);
v___x_4419_ = v_reuseFailAlloc_4421_;
goto v_reusejp_4418_;
}
v_reusejp_4418_:
{
lean_object* v___x_4420_; 
v___x_4420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4420_, 0, v___x_4419_);
return v___x_4420_;
}
}
}
else
{
lean_object* v_a_4423_; lean_object* v___x_4425_; uint8_t v_isShared_4426_; uint8_t v_isSharedCheck_4432_; 
v_a_4423_ = lean_ctor_get(v_x_4412_, 0);
v_isSharedCheck_4432_ = !lean_is_exclusive(v_x_4412_);
if (v_isSharedCheck_4432_ == 0)
{
v___x_4425_ = v_x_4412_;
v_isShared_4426_ = v_isSharedCheck_4432_;
goto v_resetjp_4424_;
}
else
{
lean_inc(v_a_4423_);
lean_dec(v_x_4412_);
v___x_4425_ = lean_box(0);
v_isShared_4426_ = v_isSharedCheck_4432_;
goto v_resetjp_4424_;
}
v_resetjp_4424_:
{
lean_object* v___x_4427_; lean_object* v___x_4429_; 
v___x_4427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4427_, 0, v_a_4423_);
if (v_isShared_4426_ == 0)
{
lean_ctor_set(v___x_4425_, 0, v___x_4427_);
v___x_4429_ = v___x_4425_;
goto v_reusejp_4428_;
}
else
{
lean_object* v_reuseFailAlloc_4431_; 
v_reuseFailAlloc_4431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4431_, 0, v___x_4427_);
v___x_4429_ = v_reuseFailAlloc_4431_;
goto v_reusejp_4428_;
}
v_reusejp_4428_:
{
lean_object* v___x_4430_; 
v___x_4430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4430_, 0, v___x_4429_);
return v___x_4430_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4___boxed(lean_object* v_x_4433_, lean_object* v___y_4434_){
_start:
{
lean_object* v_res_4435_; 
v_res_4435_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__4(v_x_4433_);
return v_res_4435_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0(lean_object* v_x_4436_, lean_object* v_x_4437_){
_start:
{
if (lean_ptr_tag(v_x_4437_) == 0)
{
lean_object* v_a_4439_; lean_object* v___x_4441_; uint8_t v_isShared_4442_; uint8_t v_isSharedCheck_4447_; 
lean_dec_ref(v_x_4436_);
v_a_4439_ = lean_ctor_get(v_x_4437_, 0);
v_isSharedCheck_4447_ = !lean_is_exclusive(v_x_4437_);
if (v_isSharedCheck_4447_ == 0)
{
v___x_4441_ = v_x_4437_;
v_isShared_4442_ = v_isSharedCheck_4447_;
goto v_resetjp_4440_;
}
else
{
lean_inc(v_a_4439_);
lean_dec(v_x_4437_);
v___x_4441_ = lean_box(0);
v_isShared_4442_ = v_isSharedCheck_4447_;
goto v_resetjp_4440_;
}
v_resetjp_4440_:
{
lean_object* v___x_4444_; 
if (v_isShared_4442_ == 0)
{
v___x_4444_ = v___x_4441_;
goto v_reusejp_4443_;
}
else
{
lean_object* v_reuseFailAlloc_4446_; 
v_reuseFailAlloc_4446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4446_, 0, v_a_4439_);
v___x_4444_ = v_reuseFailAlloc_4446_;
goto v_reusejp_4443_;
}
v_reusejp_4443_:
{
lean_object* v___x_4445_; 
v___x_4445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4445_, 0, v___x_4444_);
return v___x_4445_;
}
}
}
else
{
lean_object* v___x_4448_; 
lean_dec_ref_known(v_x_4437_, 1);
v___x_4448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4448_, 0, v_x_4436_);
return v___x_4448_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0___boxed(lean_object* v_x_4449_, lean_object* v_x_4450_, lean_object* v___y_4451_){
_start:
{
lean_object* v_res_4452_; 
v_res_4452_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0(v_x_4449_, v_x_4450_);
return v_res_4452_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1(lean_object* v_a_4455_, lean_object* v_receiverId_4456_, lean_object* v_receivers_4457_, lean_object* v_x_4458_){
_start:
{
if (lean_ptr_tag(v_x_4458_) == 0)
{
lean_object* v___x_4460_; 
lean_dec(v_receivers_4457_);
lean_dec(v_receiverId_4456_);
v___x_4460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4460_, 0, v_x_4458_);
return v___x_4460_;
}
else
{
lean_object* v_a_4461_; 
v_a_4461_ = lean_ctor_get(v_x_4458_, 0);
if (lean_obj_tag(v_a_4461_) == 1)
{
lean_object* v___f_4462_; lean_object* v___x_4463_; uint8_t v___x_4464_; lean_object* v___x_4465_; lean_object* v_producers_4466_; lean_object* v_waiters_4467_; lean_object* v_capacity_4468_; lean_object* v_size_4469_; lean_object* v_buffer_4470_; lean_object* v_write_4471_; lean_object* v_read_4472_; lean_object* v_nextId_4473_; uint8_t v_closed_4474_; lean_object* v_pos_4475_; lean_object* v___x_4477_; uint8_t v_isShared_4478_; uint8_t v_isSharedCheck_4486_; 
v___f_4462_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4462_, 0, v_x_4458_);
v___x_4463_ = lean_unsigned_to_nat(0u);
v___x_4464_ = 0;
v___x_4465_ = lean_st_ref_take(v_a_4455_);
v_producers_4466_ = lean_ctor_get(v___x_4465_, 0);
v_waiters_4467_ = lean_ctor_get(v___x_4465_, 1);
v_capacity_4468_ = lean_ctor_get(v___x_4465_, 2);
v_size_4469_ = lean_ctor_get(v___x_4465_, 3);
v_buffer_4470_ = lean_ctor_get(v___x_4465_, 4);
v_write_4471_ = lean_ctor_get(v___x_4465_, 5);
v_read_4472_ = lean_ctor_get(v___x_4465_, 6);
v_nextId_4473_ = lean_ctor_get(v___x_4465_, 8);
v_closed_4474_ = lean_ctor_get_uint8(v___x_4465_, sizeof(void*)*10);
v_pos_4475_ = lean_ctor_get(v___x_4465_, 9);
v_isSharedCheck_4486_ = !lean_is_exclusive(v___x_4465_);
if (v_isSharedCheck_4486_ == 0)
{
lean_object* v_unused_4487_; 
v_unused_4487_ = lean_ctor_get(v___x_4465_, 7);
lean_dec(v_unused_4487_);
v___x_4477_ = v___x_4465_;
v_isShared_4478_ = v_isSharedCheck_4486_;
goto v_resetjp_4476_;
}
else
{
lean_inc(v_pos_4475_);
lean_inc(v_nextId_4473_);
lean_inc(v_read_4472_);
lean_inc(v_write_4471_);
lean_inc(v_buffer_4470_);
lean_inc(v_size_4469_);
lean_inc(v_capacity_4468_);
lean_inc(v_waiters_4467_);
lean_inc(v_producers_4466_);
lean_dec(v___x_4465_);
v___x_4477_ = lean_box(0);
v_isShared_4478_ = v_isSharedCheck_4486_;
goto v_resetjp_4476_;
}
v_resetjp_4476_:
{
lean_object* v___x_4479_; lean_object* v___x_4481_; 
v___x_4479_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_spec__0_spec__1(v_receiverId_4456_, v_receivers_4457_);
if (v_isShared_4478_ == 0)
{
lean_ctor_set(v___x_4477_, 7, v___x_4479_);
v___x_4481_ = v___x_4477_;
goto v_reusejp_4480_;
}
else
{
lean_object* v_reuseFailAlloc_4485_; 
v_reuseFailAlloc_4485_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_4485_, 0, v_producers_4466_);
lean_ctor_set(v_reuseFailAlloc_4485_, 1, v_waiters_4467_);
lean_ctor_set(v_reuseFailAlloc_4485_, 2, v_capacity_4468_);
lean_ctor_set(v_reuseFailAlloc_4485_, 3, v_size_4469_);
lean_ctor_set(v_reuseFailAlloc_4485_, 4, v_buffer_4470_);
lean_ctor_set(v_reuseFailAlloc_4485_, 5, v_write_4471_);
lean_ctor_set(v_reuseFailAlloc_4485_, 6, v_read_4472_);
lean_ctor_set(v_reuseFailAlloc_4485_, 7, v___x_4479_);
lean_ctor_set(v_reuseFailAlloc_4485_, 8, v_nextId_4473_);
lean_ctor_set(v_reuseFailAlloc_4485_, 9, v_pos_4475_);
lean_ctor_set_uint8(v_reuseFailAlloc_4485_, sizeof(void*)*10, v_closed_4474_);
v___x_4481_ = v_reuseFailAlloc_4485_;
goto v_reusejp_4480_;
}
v_reusejp_4480_:
{
lean_object* v___x_4482_; lean_object* v___x_4483_; lean_object* v___x_4484_; 
v___x_4482_ = lean_st_ref_put(v_a_4455_, v___x_4481_);
v___x_4483_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
v___x_4484_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4463_, v___x_4464_, v___x_4483_, v___f_4462_);
return v___x_4484_;
}
}
}
else
{
lean_object* v___x_4488_; 
lean_dec_ref_known(v_x_4458_, 1);
lean_dec(v_receivers_4457_);
lean_dec(v_receiverId_4456_);
v___x_4488_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0));
return v___x_4488_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___boxed(lean_object* v_a_4489_, lean_object* v_receiverId_4490_, lean_object* v_receivers_4491_, lean_object* v_x_4492_, lean_object* v___y_4493_){
_start:
{
lean_object* v_res_4494_; 
v_res_4494_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1(v_a_4489_, v_receiverId_4490_, v_receivers_4491_, v_x_4492_);
lean_dec(v_a_4489_);
return v_res_4494_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0(lean_object* v_x_4495_){
_start:
{
if (lean_ptr_tag(v_x_4495_) == 0)
{
lean_object* v_a_4497_; lean_object* v___x_4499_; uint8_t v_isShared_4500_; uint8_t v_isSharedCheck_4505_; 
v_a_4497_ = lean_ctor_get(v_x_4495_, 0);
v_isSharedCheck_4505_ = !lean_is_exclusive(v_x_4495_);
if (v_isSharedCheck_4505_ == 0)
{
v___x_4499_ = v_x_4495_;
v_isShared_4500_ = v_isSharedCheck_4505_;
goto v_resetjp_4498_;
}
else
{
lean_inc(v_a_4497_);
lean_dec(v_x_4495_);
v___x_4499_ = lean_box(0);
v_isShared_4500_ = v_isSharedCheck_4505_;
goto v_resetjp_4498_;
}
v_resetjp_4498_:
{
lean_object* v___x_4502_; 
if (v_isShared_4500_ == 0)
{
v___x_4502_ = v___x_4499_;
goto v_reusejp_4501_;
}
else
{
lean_object* v_reuseFailAlloc_4504_; 
v_reuseFailAlloc_4504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4504_, 0, v_a_4497_);
v___x_4502_ = v_reuseFailAlloc_4504_;
goto v_reusejp_4501_;
}
v_reusejp_4501_:
{
lean_object* v___x_4503_; 
v___x_4503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4503_, 0, v___x_4502_);
return v___x_4503_;
}
}
}
else
{
lean_object* v_a_4506_; lean_object* v___x_4508_; uint8_t v_isShared_4509_; uint8_t v_isSharedCheck_4518_; 
v_a_4506_ = lean_ctor_get(v_x_4495_, 0);
v_isSharedCheck_4518_ = !lean_is_exclusive(v_x_4495_);
if (v_isSharedCheck_4518_ == 0)
{
v___x_4508_ = v_x_4495_;
v_isShared_4509_ = v_isSharedCheck_4518_;
goto v_resetjp_4507_;
}
else
{
lean_inc(v_a_4506_);
lean_dec(v_x_4495_);
v___x_4508_ = lean_box(0);
v_isShared_4509_ = v_isSharedCheck_4518_;
goto v_resetjp_4507_;
}
v_resetjp_4507_:
{
lean_object* v_size_4510_; lean_object* v___x_4511_; uint8_t v___x_4512_; lean_object* v___x_4513_; lean_object* v___x_4515_; 
v_size_4510_ = lean_ctor_get(v_a_4506_, 3);
lean_inc(v_size_4510_);
lean_dec(v_a_4506_);
v___x_4511_ = lean_unsigned_to_nat(0u);
v___x_4512_ = lean_nat_dec_eq(v_size_4510_, v___x_4511_);
lean_dec(v_size_4510_);
v___x_4513_ = lean_box(v___x_4512_);
if (v_isShared_4509_ == 0)
{
lean_ctor_set(v___x_4508_, 0, v___x_4513_);
v___x_4515_ = v___x_4508_;
goto v_reusejp_4514_;
}
else
{
lean_object* v_reuseFailAlloc_4517_; 
v_reuseFailAlloc_4517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4517_, 0, v___x_4513_);
v___x_4515_ = v_reuseFailAlloc_4517_;
goto v_reusejp_4514_;
}
v_reusejp_4514_:
{
lean_object* v___x_4516_; 
v___x_4516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4516_, 0, v___x_4515_);
return v___x_4516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0___boxed(lean_object* v_x_4519_, lean_object* v___y_4520_){
_start:
{
lean_object* v_res_4521_; 
v_res_4521_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___lam__0(v_x_4519_);
return v_res_4521_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(lean_object* v_a_4523_){
_start:
{
lean_object* v___f_4525_; lean_object* v___x_4526_; uint8_t v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; 
v___f_4525_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___closed__0));
v___x_4526_ = lean_unsigned_to_nat(0u);
v___x_4527_ = 0;
v___x_4528_ = lean_st_ref_get(v_a_4523_);
v___x_4529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4529_, 0, v___x_4528_);
v___x_4530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4530_, 0, v___x_4529_);
v___x_4531_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4526_, v___x_4527_, v___x_4530_, v___f_4525_);
return v___x_4531_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_a_4532_, lean_object* v___y_4533_){
_start:
{
lean_object* v_res_4534_; 
v_res_4534_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(v_a_4532_);
lean_dec(v_a_4532_);
return v_res_4534_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(lean_object* v_slot_4535_, lean_object* v_next_4536_){
_start:
{
lean_object* v___x_4538_; lean_object* v_fst_4540_; lean_object* v_snd_4541_; lean_object* v_value_4545_; lean_object* v_pos_4546_; lean_object* v_remaining_4547_; uint8_t v___x_4548_; 
v___x_4538_ = lean_st_ref_take(v_slot_4535_);
v_value_4545_ = lean_ctor_get(v___x_4538_, 0);
v_pos_4546_ = lean_ctor_get(v___x_4538_, 1);
v_remaining_4547_ = lean_ctor_get(v___x_4538_, 2);
v___x_4548_ = lean_nat_dec_eq(v_next_4536_, v_pos_4546_);
if (v___x_4548_ == 0)
{
lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; 
v___x_4549_ = lean_box(0);
v___x_4550_ = lean_box(v___x_4548_);
v___x_4551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4551_, 0, v___x_4549_);
lean_ctor_set(v___x_4551_, 1, v___x_4550_);
v_fst_4540_ = v___x_4551_;
v_snd_4541_ = v___x_4538_;
goto v___jp_4539_;
}
else
{
lean_object* v___x_4553_; uint8_t v_isShared_4554_; uint8_t v_isSharedCheck_4570_; 
lean_inc(v_remaining_4547_);
lean_inc(v_pos_4546_);
lean_inc(v_value_4545_);
v_isSharedCheck_4570_ = !lean_is_exclusive(v___x_4538_);
if (v_isSharedCheck_4570_ == 0)
{
lean_object* v_unused_4571_; lean_object* v_unused_4572_; lean_object* v_unused_4573_; 
v_unused_4571_ = lean_ctor_get(v___x_4538_, 2);
lean_dec(v_unused_4571_);
v_unused_4572_ = lean_ctor_get(v___x_4538_, 1);
lean_dec(v_unused_4572_);
v_unused_4573_ = lean_ctor_get(v___x_4538_, 0);
lean_dec(v_unused_4573_);
v___x_4553_ = v___x_4538_;
v_isShared_4554_ = v_isSharedCheck_4570_;
goto v_resetjp_4552_;
}
else
{
lean_dec(v___x_4538_);
v___x_4553_ = lean_box(0);
v_isShared_4554_ = v_isSharedCheck_4570_;
goto v_resetjp_4552_;
}
v_resetjp_4552_:
{
lean_object* v___x_4555_; uint8_t v___x_4556_; 
v___x_4555_ = lean_unsigned_to_nat(1u);
v___x_4556_ = lean_nat_dec_eq(v_remaining_4547_, v___x_4555_);
if (v___x_4556_ == 0)
{
lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4561_; 
v___x_4557_ = lean_box(v___x_4556_);
lean_inc(v_value_4545_);
v___x_4558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4558_, 0, v_value_4545_);
lean_ctor_set(v___x_4558_, 1, v___x_4557_);
v___x_4559_ = lean_nat_sub(v_remaining_4547_, v___x_4555_);
lean_dec(v_remaining_4547_);
if (v_isShared_4554_ == 0)
{
lean_ctor_set(v___x_4553_, 2, v___x_4559_);
v___x_4561_ = v___x_4553_;
goto v_reusejp_4560_;
}
else
{
lean_object* v_reuseFailAlloc_4562_; 
v_reuseFailAlloc_4562_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4562_, 0, v_value_4545_);
lean_ctor_set(v_reuseFailAlloc_4562_, 1, v_pos_4546_);
lean_ctor_set(v_reuseFailAlloc_4562_, 2, v___x_4559_);
v___x_4561_ = v_reuseFailAlloc_4562_;
goto v_reusejp_4560_;
}
v_reusejp_4560_:
{
v_fst_4540_ = v___x_4558_;
v_snd_4541_ = v___x_4561_;
goto v___jp_4539_;
}
}
else
{
lean_object* v___x_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4568_; 
lean_dec(v_remaining_4547_);
v___x_4563_ = lean_box(v___x_4548_);
v___x_4564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4564_, 0, v_value_4545_);
lean_ctor_set(v___x_4564_, 1, v___x_4563_);
v___x_4565_ = lean_box(0);
v___x_4566_ = lean_unsigned_to_nat(0u);
if (v_isShared_4554_ == 0)
{
lean_ctor_set(v___x_4553_, 2, v___x_4566_);
lean_ctor_set(v___x_4553_, 0, v___x_4565_);
v___x_4568_ = v___x_4553_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4569_; 
v_reuseFailAlloc_4569_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4569_, 0, v___x_4565_);
lean_ctor_set(v_reuseFailAlloc_4569_, 1, v_pos_4546_);
lean_ctor_set(v_reuseFailAlloc_4569_, 2, v___x_4566_);
v___x_4568_ = v_reuseFailAlloc_4569_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
v_fst_4540_ = v___x_4564_;
v_snd_4541_ = v___x_4568_;
goto v___jp_4539_;
}
}
}
}
v___jp_4539_:
{
lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; 
v___x_4542_ = lean_st_ref_put(v_slot_4535_, v_snd_4541_);
v___x_4543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4543_, 0, v_fst_4540_);
v___x_4544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4544_, 0, v___x_4543_);
return v___x_4544_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_slot_4574_, lean_object* v_next_4575_, lean_object* v___y_4576_){
_start:
{
lean_object* v_res_4577_; 
v_res_4577_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(v_slot_4574_, v_next_4575_);
lean_dec(v_next_4575_);
lean_dec(v_slot_4574_);
return v_res_4577_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4(lean_object* v_next_4578_, uint8_t v_a_4579_, lean_object* v___f_4580_, lean_object* v_x_4581_){
_start:
{
if (lean_ptr_tag(v_x_4581_) == 0)
{
lean_object* v_a_4583_; lean_object* v___x_4585_; uint8_t v_isShared_4586_; uint8_t v_isSharedCheck_4591_; 
lean_dec_ref(v___f_4580_);
v_a_4583_ = lean_ctor_get(v_x_4581_, 0);
v_isSharedCheck_4591_ = !lean_is_exclusive(v_x_4581_);
if (v_isSharedCheck_4591_ == 0)
{
v___x_4585_ = v_x_4581_;
v_isShared_4586_ = v_isSharedCheck_4591_;
goto v_resetjp_4584_;
}
else
{
lean_inc(v_a_4583_);
lean_dec(v_x_4581_);
v___x_4585_ = lean_box(0);
v_isShared_4586_ = v_isSharedCheck_4591_;
goto v_resetjp_4584_;
}
v_resetjp_4584_:
{
lean_object* v___x_4588_; 
if (v_isShared_4586_ == 0)
{
v___x_4588_ = v___x_4585_;
goto v_reusejp_4587_;
}
else
{
lean_object* v_reuseFailAlloc_4590_; 
v_reuseFailAlloc_4590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4590_, 0, v_a_4583_);
v___x_4588_ = v_reuseFailAlloc_4590_;
goto v_reusejp_4587_;
}
v_reusejp_4587_:
{
lean_object* v___x_4589_; 
v___x_4589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4589_, 0, v___x_4588_);
return v___x_4589_;
}
}
}
else
{
lean_object* v_a_4592_; lean_object* v___x_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; 
v_a_4592_ = lean_ctor_get(v_x_4581_, 0);
lean_inc(v_a_4592_);
lean_dec_ref_known(v_x_4581_, 1);
v___x_4593_ = lean_unsigned_to_nat(0u);
v___x_4594_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(v_a_4592_, v_next_4578_);
lean_dec(v_a_4592_);
v___x_4595_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4593_, v_a_4579_, v___x_4594_, v___f_4580_);
return v___x_4595_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4___boxed(lean_object* v_next_4596_, lean_object* v_a_4597_, lean_object* v___f_4598_, lean_object* v_x_4599_, lean_object* v___y_4600_){
_start:
{
uint8_t v_a_7087__boxed_4601_; lean_object* v_res_4602_; 
v_a_7087__boxed_4601_ = lean_unbox(v_a_4597_);
v_res_4602_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4(v_next_4596_, v_a_7087__boxed_4601_, v___f_4598_, v_x_4599_);
lean_dec(v_next_4596_);
return v_res_4602_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(uint8_t v_a_4603_, lean_object* v___f_4604_, lean_object* v_____r_4605_, lean_object* v_st_4606_, lean_object* v___y_4607_){
_start:
{
lean_object* v___x_4609_; lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; 
v___x_4609_ = lean_unsigned_to_nat(0u);
v___x_4610_ = lean_st_ref_swap(v___y_4607_, v_st_4606_);
lean_dec(v___x_4610_);
v___x_4611_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
v___x_4612_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4609_, v_a_4603_, v___x_4611_, v___f_4604_);
return v___x_4612_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1___boxed(lean_object* v_a_4613_, lean_object* v___f_4614_, lean_object* v_____r_4615_, lean_object* v_st_4616_, lean_object* v___y_4617_, lean_object* v___y_4618_){
_start:
{
uint8_t v_a_7129__boxed_4619_; lean_object* v_res_4620_; 
v_a_7129__boxed_4619_ = lean_unbox(v_a_4613_);
v_res_4620_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(v_a_7129__boxed_4619_, v___f_4614_, v_____r_4615_, v_st_4616_, v___y_4617_);
lean_dec(v___y_4617_);
return v_res_4620_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2(lean_object* v_snd_4621_, lean_object* v_waiters_4622_, lean_object* v_capacity_4623_, lean_object* v_size_4624_, lean_object* v_buffer_4625_, lean_object* v_write_4626_, lean_object* v_read_4627_, lean_object* v_receivers_4628_, lean_object* v_nextId_4629_, uint8_t v_closed_4630_, lean_object* v_pos_4631_, lean_object* v___f_4632_, lean_object* v_a_4633_, lean_object* v_x_4634_){
_start:
{
if (lean_ptr_tag(v_x_4634_) == 0)
{
lean_object* v_a_4636_; lean_object* v___x_4638_; uint8_t v_isShared_4639_; uint8_t v_isSharedCheck_4644_; 
lean_dec_ref(v___f_4632_);
lean_dec(v_pos_4631_);
lean_dec(v_nextId_4629_);
lean_dec(v_receivers_4628_);
lean_dec(v_read_4627_);
lean_dec(v_write_4626_);
lean_dec_ref(v_buffer_4625_);
lean_dec(v_size_4624_);
lean_dec(v_capacity_4623_);
lean_dec_ref(v_waiters_4622_);
lean_dec_ref(v_snd_4621_);
v_a_4636_ = lean_ctor_get(v_x_4634_, 0);
v_isSharedCheck_4644_ = !lean_is_exclusive(v_x_4634_);
if (v_isSharedCheck_4644_ == 0)
{
v___x_4638_ = v_x_4634_;
v_isShared_4639_ = v_isSharedCheck_4644_;
goto v_resetjp_4637_;
}
else
{
lean_inc(v_a_4636_);
lean_dec(v_x_4634_);
v___x_4638_ = lean_box(0);
v_isShared_4639_ = v_isSharedCheck_4644_;
goto v_resetjp_4637_;
}
v_resetjp_4637_:
{
lean_object* v___x_4641_; 
if (v_isShared_4639_ == 0)
{
v___x_4641_ = v___x_4638_;
goto v_reusejp_4640_;
}
else
{
lean_object* v_reuseFailAlloc_4643_; 
v_reuseFailAlloc_4643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4643_, 0, v_a_4636_);
v___x_4641_ = v_reuseFailAlloc_4643_;
goto v_reusejp_4640_;
}
v_reusejp_4640_:
{
lean_object* v___x_4642_; 
v___x_4642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4642_, 0, v___x_4641_);
return v___x_4642_;
}
}
}
else
{
lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; 
lean_dec_ref_known(v_x_4634_, 1);
v___x_4645_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_4645_, 0, v_snd_4621_);
lean_ctor_set(v___x_4645_, 1, v_waiters_4622_);
lean_ctor_set(v___x_4645_, 2, v_capacity_4623_);
lean_ctor_set(v___x_4645_, 3, v_size_4624_);
lean_ctor_set(v___x_4645_, 4, v_buffer_4625_);
lean_ctor_set(v___x_4645_, 5, v_write_4626_);
lean_ctor_set(v___x_4645_, 6, v_read_4627_);
lean_ctor_set(v___x_4645_, 7, v_receivers_4628_);
lean_ctor_set(v___x_4645_, 8, v_nextId_4629_);
lean_ctor_set(v___x_4645_, 9, v_pos_4631_);
lean_ctor_set_uint8(v___x_4645_, sizeof(void*)*10, v_closed_4630_);
v___x_4646_ = lean_box(0);
lean_inc(v_a_4633_);
v___x_4647_ = lean_apply_4(v___f_4632_, v___x_4646_, v___x_4645_, v_a_4633_, lean_box(0));
return v___x_4647_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2___boxed(lean_object* v_snd_4648_, lean_object* v_waiters_4649_, lean_object* v_capacity_4650_, lean_object* v_size_4651_, lean_object* v_buffer_4652_, lean_object* v_write_4653_, lean_object* v_read_4654_, lean_object* v_receivers_4655_, lean_object* v_nextId_4656_, lean_object* v_closed_4657_, lean_object* v_pos_4658_, lean_object* v___f_4659_, lean_object* v_a_4660_, lean_object* v_x_4661_, lean_object* v___y_4662_){
_start:
{
uint8_t v_closed_boxed_4663_; lean_object* v_res_4664_; 
v_closed_boxed_4663_ = lean_unbox(v_closed_4657_);
v_res_4664_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2(v_snd_4648_, v_waiters_4649_, v_capacity_4650_, v_size_4651_, v_buffer_4652_, v_write_4653_, v_read_4654_, v_receivers_4655_, v_nextId_4656_, v_closed_boxed_4663_, v_pos_4658_, v___f_4659_, v_a_4660_, v_x_4661_);
lean_dec(v_a_4660_);
return v_res_4664_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0(lean_object* v_fst_4665_, lean_object* v_x_4666_){
_start:
{
if (lean_ptr_tag(v_x_4666_) == 0)
{
lean_object* v_a_4668_; lean_object* v___x_4670_; uint8_t v_isShared_4671_; uint8_t v_isSharedCheck_4676_; 
lean_dec(v_fst_4665_);
v_a_4668_ = lean_ctor_get(v_x_4666_, 0);
v_isSharedCheck_4676_ = !lean_is_exclusive(v_x_4666_);
if (v_isSharedCheck_4676_ == 0)
{
v___x_4670_ = v_x_4666_;
v_isShared_4671_ = v_isSharedCheck_4676_;
goto v_resetjp_4669_;
}
else
{
lean_inc(v_a_4668_);
lean_dec(v_x_4666_);
v___x_4670_ = lean_box(0);
v_isShared_4671_ = v_isSharedCheck_4676_;
goto v_resetjp_4669_;
}
v_resetjp_4669_:
{
lean_object* v___x_4673_; 
if (v_isShared_4671_ == 0)
{
v___x_4673_ = v___x_4670_;
goto v_reusejp_4672_;
}
else
{
lean_object* v_reuseFailAlloc_4675_; 
v_reuseFailAlloc_4675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4675_, 0, v_a_4668_);
v___x_4673_ = v_reuseFailAlloc_4675_;
goto v_reusejp_4672_;
}
v_reusejp_4672_:
{
lean_object* v___x_4674_; 
v___x_4674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4674_, 0, v___x_4673_);
return v___x_4674_;
}
}
}
else
{
lean_object* v___x_4678_; uint8_t v_isShared_4679_; uint8_t v_isSharedCheck_4684_; 
v_isSharedCheck_4684_ = !lean_is_exclusive(v_x_4666_);
if (v_isSharedCheck_4684_ == 0)
{
lean_object* v_unused_4685_; 
v_unused_4685_ = lean_ctor_get(v_x_4666_, 0);
lean_dec(v_unused_4685_);
v___x_4678_ = v_x_4666_;
v_isShared_4679_ = v_isSharedCheck_4684_;
goto v_resetjp_4677_;
}
else
{
lean_dec(v_x_4666_);
v___x_4678_ = lean_box(0);
v_isShared_4679_ = v_isSharedCheck_4684_;
goto v_resetjp_4677_;
}
v_resetjp_4677_:
{
lean_object* v___x_4681_; 
if (v_isShared_4679_ == 0)
{
lean_ctor_set(v___x_4678_, 0, v_fst_4665_);
v___x_4681_ = v___x_4678_;
goto v_reusejp_4680_;
}
else
{
lean_object* v_reuseFailAlloc_4683_; 
v_reuseFailAlloc_4683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4683_, 0, v_fst_4665_);
v___x_4681_ = v_reuseFailAlloc_4683_;
goto v_reusejp_4680_;
}
v_reusejp_4680_:
{
lean_object* v___x_4682_; 
v___x_4682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4682_, 0, v___x_4681_);
return v___x_4682_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_fst_4686_, lean_object* v_x_4687_, lean_object* v___y_4688_){
_start:
{
lean_object* v_res_4689_; 
v_res_4689_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0(v_fst_4686_, v_x_4687_);
return v_res_4689_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3(uint8_t v_a_4690_, lean_object* v_a_4691_, lean_object* v_a_4692_, uint8_t v___x_4693_, lean_object* v_x_4694_){
_start:
{
if (lean_ptr_tag(v_x_4694_) == 0)
{
lean_object* v_a_4696_; lean_object* v___x_4698_; uint8_t v_isShared_4699_; uint8_t v_isSharedCheck_4704_; 
lean_dec_ref(v_a_4691_);
v_a_4696_ = lean_ctor_get(v_x_4694_, 0);
v_isSharedCheck_4704_ = !lean_is_exclusive(v_x_4694_);
if (v_isSharedCheck_4704_ == 0)
{
v___x_4698_ = v_x_4694_;
v_isShared_4699_ = v_isSharedCheck_4704_;
goto v_resetjp_4697_;
}
else
{
lean_inc(v_a_4696_);
lean_dec(v_x_4694_);
v___x_4698_ = lean_box(0);
v_isShared_4699_ = v_isSharedCheck_4704_;
goto v_resetjp_4697_;
}
v_resetjp_4697_:
{
lean_object* v___x_4701_; 
if (v_isShared_4699_ == 0)
{
v___x_4701_ = v___x_4698_;
goto v_reusejp_4700_;
}
else
{
lean_object* v_reuseFailAlloc_4703_; 
v_reuseFailAlloc_4703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4703_, 0, v_a_4696_);
v___x_4701_ = v_reuseFailAlloc_4703_;
goto v_reusejp_4700_;
}
v_reusejp_4700_:
{
lean_object* v___x_4702_; 
v___x_4702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4702_, 0, v___x_4701_);
return v___x_4702_;
}
}
}
else
{
lean_object* v_a_4705_; lean_object* v___x_4707_; uint8_t v_isShared_4708_; uint8_t v_isSharedCheck_4752_; 
v_a_4705_ = lean_ctor_get(v_x_4694_, 0);
v_isSharedCheck_4752_ = !lean_is_exclusive(v_x_4694_);
if (v_isSharedCheck_4752_ == 0)
{
v___x_4707_ = v_x_4694_;
v_isShared_4708_ = v_isSharedCheck_4752_;
goto v_resetjp_4706_;
}
else
{
lean_inc(v_a_4705_);
lean_dec(v_x_4694_);
v___x_4707_ = lean_box(0);
v_isShared_4708_ = v_isSharedCheck_4752_;
goto v_resetjp_4706_;
}
v_resetjp_4706_:
{
lean_object* v_fst_4709_; 
v_fst_4709_ = lean_ctor_get(v_a_4705_, 0);
lean_inc(v_fst_4709_);
if (lean_obj_tag(v_fst_4709_) == 1)
{
lean_object* v_snd_4710_; lean_object* v___f_4711_; lean_object* v___x_4712_; lean_object* v___f_4713_; uint8_t v___x_4714_; 
v_snd_4710_ = lean_ctor_get(v_a_4705_, 1);
lean_inc(v_snd_4710_);
lean_dec(v_a_4705_);
v___f_4711_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4711_, 0, v_fst_4709_);
v___x_4712_ = lean_box(v_a_4690_);
lean_inc_ref(v___f_4711_);
v___f_4713_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1___boxed), 6, 2);
lean_closure_set(v___f_4713_, 0, v___x_4712_);
lean_closure_set(v___f_4713_, 1, v___f_4711_);
v___x_4714_ = lean_unbox(v_snd_4710_);
lean_dec(v_snd_4710_);
if (v___x_4714_ == 0)
{
lean_object* v___x_4715_; lean_object* v___x_4716_; 
lean_dec_ref(v___f_4713_);
lean_del_object(v___x_4707_);
v___x_4715_ = lean_box(0);
v___x_4716_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(v_a_4690_, v___f_4711_, v___x_4715_, v_a_4691_, v_a_4692_);
return v___x_4716_;
}
else
{
lean_object* v___x_4717_; lean_object* v_producers_4718_; lean_object* v_waiters_4719_; lean_object* v_capacity_4720_; lean_object* v_size_4721_; lean_object* v_buffer_4722_; lean_object* v_write_4723_; lean_object* v_read_4724_; lean_object* v_receivers_4725_; lean_object* v_nextId_4726_; uint8_t v_closed_4727_; lean_object* v_pos_4728_; lean_object* v___x_4729_; 
v___x_4717_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_dequeue___redArg(v_a_4691_);
v_producers_4718_ = lean_ctor_get(v___x_4717_, 0);
v_waiters_4719_ = lean_ctor_get(v___x_4717_, 1);
v_capacity_4720_ = lean_ctor_get(v___x_4717_, 2);
v_size_4721_ = lean_ctor_get(v___x_4717_, 3);
v_buffer_4722_ = lean_ctor_get(v___x_4717_, 4);
v_write_4723_ = lean_ctor_get(v___x_4717_, 5);
v_read_4724_ = lean_ctor_get(v___x_4717_, 6);
v_receivers_4725_ = lean_ctor_get(v___x_4717_, 7);
v_nextId_4726_ = lean_ctor_get(v___x_4717_, 8);
v_closed_4727_ = lean_ctor_get_uint8(v___x_4717_, sizeof(void*)*10);
v_pos_4728_ = lean_ctor_get(v___x_4717_, 9);
lean_inc_ref(v_producers_4718_);
v___x_4729_ = l_Std_Queue_dequeue_x3f___redArg(v_producers_4718_);
if (lean_obj_tag(v___x_4729_) == 1)
{
lean_object* v_val_4730_; lean_object* v___x_4732_; uint8_t v_isShared_4733_; uint8_t v_isSharedCheck_4748_; 
lean_inc(v_pos_4728_);
lean_inc(v_nextId_4726_);
lean_inc(v_receivers_4725_);
lean_inc(v_read_4724_);
lean_inc(v_write_4723_);
lean_inc_ref(v_buffer_4722_);
lean_inc(v_size_4721_);
lean_inc(v_capacity_4720_);
lean_inc_ref(v_waiters_4719_);
lean_dec_ref(v___x_4717_);
lean_dec_ref(v___f_4711_);
v_val_4730_ = lean_ctor_get(v___x_4729_, 0);
v_isSharedCheck_4748_ = !lean_is_exclusive(v___x_4729_);
if (v_isSharedCheck_4748_ == 0)
{
v___x_4732_ = v___x_4729_;
v_isShared_4733_ = v_isSharedCheck_4748_;
goto v_resetjp_4731_;
}
else
{
lean_inc(v_val_4730_);
lean_dec(v___x_4729_);
v___x_4732_ = lean_box(0);
v_isShared_4733_ = v_isSharedCheck_4748_;
goto v_resetjp_4731_;
}
v_resetjp_4731_:
{
lean_object* v_fst_4734_; lean_object* v_snd_4735_; lean_object* v___x_4736_; lean_object* v___f_4737_; lean_object* v___x_4738_; lean_object* v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4742_; 
v_fst_4734_ = lean_ctor_get(v_val_4730_, 0);
lean_inc(v_fst_4734_);
v_snd_4735_ = lean_ctor_get(v_val_4730_, 1);
lean_inc(v_snd_4735_);
lean_dec(v_val_4730_);
v___x_4736_ = lean_box(v_closed_4727_);
lean_inc(v_a_4692_);
v___f_4737_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__2___boxed), 15, 13);
lean_closure_set(v___f_4737_, 0, v_snd_4735_);
lean_closure_set(v___f_4737_, 1, v_waiters_4719_);
lean_closure_set(v___f_4737_, 2, v_capacity_4720_);
lean_closure_set(v___f_4737_, 3, v_size_4721_);
lean_closure_set(v___f_4737_, 4, v_buffer_4722_);
lean_closure_set(v___f_4737_, 5, v_write_4723_);
lean_closure_set(v___f_4737_, 6, v_read_4724_);
lean_closure_set(v___f_4737_, 7, v_receivers_4725_);
lean_closure_set(v___f_4737_, 8, v_nextId_4726_);
lean_closure_set(v___f_4737_, 9, v___x_4736_);
lean_closure_set(v___f_4737_, 10, v_pos_4728_);
lean_closure_set(v___f_4737_, 11, v___f_4713_);
lean_closure_set(v___f_4737_, 12, v_a_4692_);
v___x_4738_ = lean_unsigned_to_nat(0u);
v___x_4739_ = lean_box(v___x_4693_);
v___x_4740_ = lean_io_promise_resolve(v___x_4739_, v_fst_4734_);
lean_dec(v_fst_4734_);
if (v_isShared_4708_ == 0)
{
lean_ctor_set(v___x_4707_, 0, v___x_4740_);
v___x_4742_ = v___x_4707_;
goto v_reusejp_4741_;
}
else
{
lean_object* v_reuseFailAlloc_4747_; 
v_reuseFailAlloc_4747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4747_, 0, v___x_4740_);
v___x_4742_ = v_reuseFailAlloc_4747_;
goto v_reusejp_4741_;
}
v_reusejp_4741_:
{
lean_object* v___x_4744_; 
if (v_isShared_4733_ == 0)
{
lean_ctor_set_tag(v___x_4732_, 0);
lean_ctor_set(v___x_4732_, 0, v___x_4742_);
v___x_4744_ = v___x_4732_;
goto v_reusejp_4743_;
}
else
{
lean_object* v_reuseFailAlloc_4746_; 
v_reuseFailAlloc_4746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4746_, 0, v___x_4742_);
v___x_4744_ = v_reuseFailAlloc_4746_;
goto v_reusejp_4743_;
}
v_reusejp_4743_:
{
lean_object* v___x_4745_; 
v___x_4745_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4738_, v_a_4690_, v___x_4744_, v___f_4737_);
return v___x_4745_;
}
}
}
}
else
{
lean_object* v___x_4749_; lean_object* v___x_4750_; 
lean_dec(v___x_4729_);
lean_dec_ref(v___f_4713_);
lean_del_object(v___x_4707_);
v___x_4749_ = lean_box(0);
v___x_4750_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__1(v_a_4690_, v___f_4711_, v___x_4749_, v___x_4717_, v_a_4692_);
return v___x_4750_;
}
}
}
else
{
lean_object* v___x_4751_; 
lean_dec(v_fst_4709_);
lean_del_object(v___x_4707_);
lean_dec(v_a_4705_);
lean_dec_ref(v_a_4691_);
v___x_4751_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0));
return v___x_4751_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3___boxed(lean_object* v_a_4753_, lean_object* v_a_4754_, lean_object* v_a_4755_, lean_object* v___x_4756_, lean_object* v_x_4757_, lean_object* v___y_4758_){
_start:
{
uint8_t v_a_7241__boxed_4759_; uint8_t v___x_7243__boxed_4760_; lean_object* v_res_4761_; 
v_a_7241__boxed_4759_ = lean_unbox(v_a_4753_);
v___x_7243__boxed_4760_ = lean_unbox(v___x_4756_);
v_res_4761_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3(v_a_7241__boxed_4759_, v_a_4754_, v_a_4755_, v___x_7243__boxed_4760_, v_x_4757_);
lean_dec(v_a_4755_);
return v_res_4761_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5(lean_object* v_a_4762_, lean_object* v_a_4763_, lean_object* v_next_4764_, lean_object* v_x_4765_){
_start:
{
if (lean_ptr_tag(v_x_4765_) == 0)
{
lean_object* v_a_4767_; lean_object* v___x_4769_; uint8_t v_isShared_4770_; uint8_t v_isSharedCheck_4775_; 
lean_dec(v_next_4764_);
lean_dec_ref(v_a_4762_);
v_a_4767_ = lean_ctor_get(v_x_4765_, 0);
v_isSharedCheck_4775_ = !lean_is_exclusive(v_x_4765_);
if (v_isSharedCheck_4775_ == 0)
{
v___x_4769_ = v_x_4765_;
v_isShared_4770_ = v_isSharedCheck_4775_;
goto v_resetjp_4768_;
}
else
{
lean_inc(v_a_4767_);
lean_dec(v_x_4765_);
v___x_4769_ = lean_box(0);
v_isShared_4770_ = v_isSharedCheck_4775_;
goto v_resetjp_4768_;
}
v_resetjp_4768_:
{
lean_object* v___x_4772_; 
if (v_isShared_4770_ == 0)
{
v___x_4772_ = v___x_4769_;
goto v_reusejp_4771_;
}
else
{
lean_object* v_reuseFailAlloc_4774_; 
v_reuseFailAlloc_4774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4774_, 0, v_a_4767_);
v___x_4772_ = v_reuseFailAlloc_4774_;
goto v_reusejp_4771_;
}
v_reusejp_4771_:
{
lean_object* v___x_4773_; 
v___x_4773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4773_, 0, v___x_4772_);
return v___x_4773_;
}
}
}
else
{
lean_object* v_a_4776_; uint8_t v___x_4777_; 
v_a_4776_ = lean_ctor_get(v_x_4765_, 0);
lean_inc(v_a_4776_);
lean_dec_ref_known(v_x_4765_, 1);
v___x_4777_ = lean_unbox(v_a_4776_);
if (v___x_4777_ == 0)
{
lean_object* v_capacity_4778_; uint8_t v___x_4779_; lean_object* v___x_4780_; lean_object* v___f_4781_; lean_object* v___f_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; uint8_t v___x_4786_; lean_object* v___x_4787_; 
v_capacity_4778_ = lean_ctor_get(v_a_4762_, 2);
lean_inc(v_capacity_4778_);
v___x_4779_ = 1;
v___x_4780_ = lean_box(v___x_4779_);
lean_inc(v_a_4763_);
lean_inc_n(v_a_4776_, 2);
v___f_4781_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__3___boxed), 6, 4);
lean_closure_set(v___f_4781_, 0, v_a_4776_);
lean_closure_set(v___f_4781_, 1, v_a_4762_);
lean_closure_set(v___f_4781_, 2, v_a_4763_);
lean_closure_set(v___f_4781_, 3, v___x_4780_);
lean_inc(v_next_4764_);
v___f_4782_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_4782_, 0, v_next_4764_);
lean_closure_set(v___f_4782_, 1, v_a_4776_);
lean_closure_set(v___f_4782_, 2, v___f_4781_);
v___x_4783_ = lean_nat_mod(v_next_4764_, v_capacity_4778_);
lean_dec(v_capacity_4778_);
lean_dec(v_next_4764_);
v___x_4784_ = lean_unsigned_to_nat(0u);
v___x_4785_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v___x_4783_, v_a_4763_);
v___x_4786_ = lean_unbox(v_a_4776_);
lean_dec(v_a_4776_);
v___x_4787_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4784_, v___x_4786_, v___x_4785_, v___f_4782_);
return v___x_4787_;
}
else
{
lean_object* v___x_4788_; 
lean_dec(v_a_4776_);
lean_dec(v_next_4764_);
lean_dec_ref(v_a_4762_);
v___x_4788_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0));
return v___x_4788_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___boxed(lean_object* v_a_4789_, lean_object* v_a_4790_, lean_object* v_next_4791_, lean_object* v_x_4792_, lean_object* v___y_4793_){
_start:
{
lean_object* v_res_4794_; 
v_res_4794_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5(v_a_4789_, v_a_4790_, v_next_4791_, v_x_4792_);
lean_dec(v_a_4790_);
return v_res_4794_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6(lean_object* v_a_4795_, lean_object* v_next_4796_, lean_object* v_x_4797_){
_start:
{
if (lean_ptr_tag(v_x_4797_) == 0)
{
lean_object* v_a_4799_; lean_object* v___x_4801_; uint8_t v_isShared_4802_; uint8_t v_isSharedCheck_4807_; 
lean_dec(v_next_4796_);
v_a_4799_ = lean_ctor_get(v_x_4797_, 0);
v_isSharedCheck_4807_ = !lean_is_exclusive(v_x_4797_);
if (v_isSharedCheck_4807_ == 0)
{
v___x_4801_ = v_x_4797_;
v_isShared_4802_ = v_isSharedCheck_4807_;
goto v_resetjp_4800_;
}
else
{
lean_inc(v_a_4799_);
lean_dec(v_x_4797_);
v___x_4801_ = lean_box(0);
v_isShared_4802_ = v_isSharedCheck_4807_;
goto v_resetjp_4800_;
}
v_resetjp_4800_:
{
lean_object* v___x_4804_; 
if (v_isShared_4802_ == 0)
{
v___x_4804_ = v___x_4801_;
goto v_reusejp_4803_;
}
else
{
lean_object* v_reuseFailAlloc_4806_; 
v_reuseFailAlloc_4806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4806_, 0, v_a_4799_);
v___x_4804_ = v_reuseFailAlloc_4806_;
goto v_reusejp_4803_;
}
v_reusejp_4803_:
{
lean_object* v___x_4805_; 
v___x_4805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4805_, 0, v___x_4804_);
return v___x_4805_;
}
}
}
else
{
lean_object* v_a_4808_; lean_object* v___f_4809_; lean_object* v___x_4810_; uint8_t v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; 
v_a_4808_ = lean_ctor_get(v_x_4797_, 0);
lean_inc(v_a_4808_);
lean_dec_ref_known(v_x_4797_, 1);
lean_inc(v_a_4795_);
v___f_4809_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__5___boxed), 5, 3);
lean_closure_set(v___f_4809_, 0, v_a_4808_);
lean_closure_set(v___f_4809_, 1, v_a_4795_);
lean_closure_set(v___f_4809_, 2, v_next_4796_);
v___x_4810_ = lean_unsigned_to_nat(0u);
v___x_4811_ = 0;
v___x_4812_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(v_a_4795_);
v___x_4813_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4810_, v___x_4811_, v___x_4812_, v___f_4809_);
return v___x_4813_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6___boxed(lean_object* v_a_4814_, lean_object* v_next_4815_, lean_object* v_x_4816_, lean_object* v___y_4817_){
_start:
{
lean_object* v_res_4818_; 
v_res_4818_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6(v_a_4814_, v_next_4815_, v_x_4816_);
lean_dec(v_a_4814_);
return v_res_4818_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(lean_object* v_next_4819_, lean_object* v_a_4820_){
_start:
{
lean_object* v___f_4822_; lean_object* v___x_4823_; uint8_t v___x_4824_; lean_object* v___x_4825_; lean_object* v___x_4826_; lean_object* v___x_4827_; lean_object* v___x_4828_; 
lean_inc(v_a_4820_);
v___f_4822_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_4822_, 0, v_a_4820_);
lean_closure_set(v___f_4822_, 1, v_next_4819_);
v___x_4823_ = lean_unsigned_to_nat(0u);
v___x_4824_ = 0;
v___x_4825_ = lean_st_ref_get(v_a_4820_);
v___x_4826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4826_, 0, v___x_4825_);
v___x_4827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4827_, 0, v___x_4826_);
v___x_4828_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4823_, v___x_4824_, v___x_4827_, v___f_4822_);
return v___x_4828_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg___boxed(lean_object* v_next_4829_, lean_object* v_a_4830_, lean_object* v___y_4831_){
_start:
{
lean_object* v_res_4832_; 
v_res_4832_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(v_next_4829_, v_a_4830_);
lean_dec(v_a_4830_);
return v_res_4832_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2(lean_object* v_receiverId_4833_, lean_object* v_a_4834_, lean_object* v_x_4835_){
_start:
{
if (lean_ptr_tag(v_x_4835_) == 0)
{
lean_object* v_a_4837_; lean_object* v___x_4839_; uint8_t v_isShared_4840_; uint8_t v_isSharedCheck_4845_; 
lean_dec(v_receiverId_4833_);
v_a_4837_ = lean_ctor_get(v_x_4835_, 0);
v_isSharedCheck_4845_ = !lean_is_exclusive(v_x_4835_);
if (v_isSharedCheck_4845_ == 0)
{
v___x_4839_ = v_x_4835_;
v_isShared_4840_ = v_isSharedCheck_4845_;
goto v_resetjp_4838_;
}
else
{
lean_inc(v_a_4837_);
lean_dec(v_x_4835_);
v___x_4839_ = lean_box(0);
v_isShared_4840_ = v_isSharedCheck_4845_;
goto v_resetjp_4838_;
}
v_resetjp_4838_:
{
lean_object* v___x_4842_; 
if (v_isShared_4840_ == 0)
{
v___x_4842_ = v___x_4839_;
goto v_reusejp_4841_;
}
else
{
lean_object* v_reuseFailAlloc_4844_; 
v_reuseFailAlloc_4844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4844_, 0, v_a_4837_);
v___x_4842_ = v_reuseFailAlloc_4844_;
goto v_reusejp_4841_;
}
v_reusejp_4841_:
{
lean_object* v___x_4843_; 
v___x_4843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4843_, 0, v___x_4842_);
return v___x_4843_;
}
}
}
else
{
lean_object* v_a_4846_; lean_object* v_receivers_4847_; lean_object* v___x_4848_; 
v_a_4846_ = lean_ctor_get(v_x_4835_, 0);
lean_inc(v_a_4846_);
lean_dec_ref_known(v_x_4835_, 1);
v_receivers_4847_ = lean_ctor_get(v_a_4846_, 7);
lean_inc(v_receivers_4847_);
lean_dec(v_a_4846_);
v___x_4848_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_4847_, v_receiverId_4833_);
if (lean_obj_tag(v___x_4848_) == 1)
{
lean_object* v_val_4849_; lean_object* v___f_4850_; lean_object* v___x_4851_; uint8_t v___x_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; 
v_val_4849_ = lean_ctor_get(v___x_4848_, 0);
lean_inc(v_val_4849_);
lean_dec_ref_known(v___x_4848_, 1);
lean_inc(v_a_4834_);
v___f_4850_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4850_, 0, v_a_4834_);
lean_closure_set(v___f_4850_, 1, v_receiverId_4833_);
lean_closure_set(v___f_4850_, 2, v_receivers_4847_);
v___x_4851_ = lean_unsigned_to_nat(0u);
v___x_4852_ = 0;
v___x_4853_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(v_val_4849_, v_a_4834_);
v___x_4854_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4851_, v___x_4852_, v___x_4853_, v___f_4850_);
return v___x_4854_;
}
else
{
lean_object* v___x_4855_; 
lean_dec(v___x_4848_);
lean_dec(v_receivers_4847_);
lean_dec(v_receiverId_4833_);
v___x_4855_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__1___closed__0));
return v___x_4855_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2___boxed(lean_object* v_receiverId_4856_, lean_object* v_a_4857_, lean_object* v_x_4858_, lean_object* v___y_4859_){
_start:
{
lean_object* v_res_4860_; 
v_res_4860_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2(v_receiverId_4856_, v_a_4857_, v_x_4858_);
lean_dec(v_a_4857_);
return v_res_4860_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(lean_object* v_receiverId_4861_, lean_object* v_a_4862_){
_start:
{
lean_object* v___f_4864_; lean_object* v___x_4865_; uint8_t v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; 
lean_inc(v_a_4862_);
v___f_4864_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4864_, 0, v_receiverId_4861_);
lean_closure_set(v___f_4864_, 1, v_a_4862_);
v___x_4865_ = lean_unsigned_to_nat(0u);
v___x_4866_ = 0;
v___x_4867_ = lean_st_ref_get(v_a_4862_);
v___x_4868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4868_, 0, v___x_4867_);
v___x_4869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4869_, 0, v___x_4868_);
v___x_4870_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4865_, v___x_4866_, v___x_4869_, v___f_4864_);
return v___x_4870_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg___boxed(lean_object* v_receiverId_4871_, lean_object* v_a_4872_, lean_object* v___y_4873_){
_start:
{
lean_object* v_res_4874_; 
v_res_4874_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(v_receiverId_4871_, v_a_4872_);
lean_dec(v_a_4872_);
return v_res_4874_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5(lean_object* v_id_4879_, lean_object* v___y_4880_, lean_object* v___f_4881_, lean_object* v_x_4882_){
_start:
{
if (lean_ptr_tag(v_x_4882_) == 0)
{
lean_object* v_a_4884_; lean_object* v___x_4886_; uint8_t v_isShared_4887_; uint8_t v_isSharedCheck_4892_; 
lean_dec_ref(v___f_4881_);
lean_dec(v_id_4879_);
v_a_4884_ = lean_ctor_get(v_x_4882_, 0);
v_isSharedCheck_4892_ = !lean_is_exclusive(v_x_4882_);
if (v_isSharedCheck_4892_ == 0)
{
v___x_4886_ = v_x_4882_;
v_isShared_4887_ = v_isSharedCheck_4892_;
goto v_resetjp_4885_;
}
else
{
lean_inc(v_a_4884_);
lean_dec(v_x_4882_);
v___x_4886_ = lean_box(0);
v_isShared_4887_ = v_isSharedCheck_4892_;
goto v_resetjp_4885_;
}
v_resetjp_4885_:
{
lean_object* v___x_4889_; 
if (v_isShared_4887_ == 0)
{
v___x_4889_ = v___x_4886_;
goto v_reusejp_4888_;
}
else
{
lean_object* v_reuseFailAlloc_4891_; 
v_reuseFailAlloc_4891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4891_, 0, v_a_4884_);
v___x_4889_ = v_reuseFailAlloc_4891_;
goto v_reusejp_4888_;
}
v_reusejp_4888_:
{
lean_object* v___x_4890_; 
v___x_4890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4890_, 0, v___x_4889_);
return v___x_4890_;
}
}
}
else
{
lean_object* v_a_4893_; uint8_t v___x_4894_; 
v_a_4893_ = lean_ctor_get(v_x_4882_, 0);
lean_inc(v_a_4893_);
lean_dec_ref_known(v_x_4882_, 1);
v___x_4894_ = lean_unbox(v_a_4893_);
lean_dec(v_a_4893_);
if (v___x_4894_ == 0)
{
lean_object* v___x_4895_; 
lean_dec_ref(v___f_4881_);
lean_dec(v_id_4879_);
v___x_4895_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___closed__1));
return v___x_4895_;
}
else
{
lean_object* v___x_4896_; uint8_t v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; 
v___x_4896_ = lean_unsigned_to_nat(0u);
v___x_4897_ = 0;
v___x_4898_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(v_id_4879_, v___y_4880_);
v___x_4899_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4896_, v___x_4897_, v___x_4898_, v___f_4881_);
return v___x_4899_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___boxed(lean_object* v_id_4900_, lean_object* v___y_4901_, lean_object* v___f_4902_, lean_object* v_x_4903_, lean_object* v___y_4904_){
_start:
{
lean_object* v_res_4905_; 
v_res_4905_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5(v_id_4900_, v___y_4901_, v___f_4902_, v_x_4903_);
lean_dec(v___y_4901_);
return v_res_4905_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6(lean_object* v_val_4906_, lean_object* v_x_4907_){
_start:
{
if (lean_ptr_tag(v_x_4907_) == 0)
{
lean_object* v_a_4909_; lean_object* v___x_4911_; uint8_t v_isShared_4912_; uint8_t v_isSharedCheck_4917_; 
v_a_4909_ = lean_ctor_get(v_x_4907_, 0);
v_isSharedCheck_4917_ = !lean_is_exclusive(v_x_4907_);
if (v_isSharedCheck_4917_ == 0)
{
v___x_4911_ = v_x_4907_;
v_isShared_4912_ = v_isSharedCheck_4917_;
goto v_resetjp_4910_;
}
else
{
lean_inc(v_a_4909_);
lean_dec(v_x_4907_);
v___x_4911_ = lean_box(0);
v_isShared_4912_ = v_isSharedCheck_4917_;
goto v_resetjp_4910_;
}
v_resetjp_4910_:
{
lean_object* v___x_4914_; 
if (v_isShared_4912_ == 0)
{
v___x_4914_ = v___x_4911_;
goto v_reusejp_4913_;
}
else
{
lean_object* v_reuseFailAlloc_4916_; 
v_reuseFailAlloc_4916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4916_, 0, v_a_4909_);
v___x_4914_ = v_reuseFailAlloc_4916_;
goto v_reusejp_4913_;
}
v_reusejp_4913_:
{
lean_object* v___x_4915_; 
v___x_4915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4915_, 0, v___x_4914_);
return v___x_4915_;
}
}
}
else
{
lean_object* v_a_4918_; lean_object* v___x_4920_; uint8_t v_isShared_4921_; uint8_t v_isSharedCheck_4929_; 
v_a_4918_ = lean_ctor_get(v_x_4907_, 0);
v_isSharedCheck_4929_ = !lean_is_exclusive(v_x_4907_);
if (v_isSharedCheck_4929_ == 0)
{
v___x_4920_ = v_x_4907_;
v_isShared_4921_ = v_isSharedCheck_4929_;
goto v_resetjp_4919_;
}
else
{
lean_inc(v_a_4918_);
lean_dec(v_x_4907_);
v___x_4920_ = lean_box(0);
v_isShared_4921_ = v_isSharedCheck_4929_;
goto v_resetjp_4919_;
}
v_resetjp_4919_:
{
lean_object* v_pos_4922_; uint8_t v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4926_; 
v_pos_4922_ = lean_ctor_get(v_a_4918_, 1);
lean_inc(v_pos_4922_);
lean_dec(v_a_4918_);
v___x_4923_ = lean_nat_dec_eq(v_pos_4922_, v_val_4906_);
lean_dec(v_pos_4922_);
v___x_4924_ = lean_box(v___x_4923_);
if (v_isShared_4921_ == 0)
{
lean_ctor_set(v___x_4920_, 0, v___x_4924_);
v___x_4926_ = v___x_4920_;
goto v_reusejp_4925_;
}
else
{
lean_object* v_reuseFailAlloc_4928_; 
v_reuseFailAlloc_4928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4928_, 0, v___x_4924_);
v___x_4926_ = v_reuseFailAlloc_4928_;
goto v_reusejp_4925_;
}
v_reusejp_4925_:
{
lean_object* v___x_4927_; 
v___x_4927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4927_, 0, v___x_4926_);
return v___x_4927_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6___boxed(lean_object* v_val_4930_, lean_object* v_x_4931_, lean_object* v___y_4932_){
_start:
{
lean_object* v_res_4933_; 
v_res_4933_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6(v_val_4930_, v_x_4931_);
lean_dec(v_val_4930_);
return v_res_4933_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7(lean_object* v___x_4934_, uint8_t v_closed_4935_, lean_object* v___f_4936_, lean_object* v_x_4937_){
_start:
{
if (lean_ptr_tag(v_x_4937_) == 0)
{
lean_object* v_a_4939_; lean_object* v___x_4941_; uint8_t v_isShared_4942_; uint8_t v_isSharedCheck_4947_; 
lean_dec_ref(v___f_4936_);
lean_dec(v___x_4934_);
v_a_4939_ = lean_ctor_get(v_x_4937_, 0);
v_isSharedCheck_4947_ = !lean_is_exclusive(v_x_4937_);
if (v_isSharedCheck_4947_ == 0)
{
v___x_4941_ = v_x_4937_;
v_isShared_4942_ = v_isSharedCheck_4947_;
goto v_resetjp_4940_;
}
else
{
lean_inc(v_a_4939_);
lean_dec(v_x_4937_);
v___x_4941_ = lean_box(0);
v_isShared_4942_ = v_isSharedCheck_4947_;
goto v_resetjp_4940_;
}
v_resetjp_4940_:
{
lean_object* v___x_4944_; 
if (v_isShared_4942_ == 0)
{
v___x_4944_ = v___x_4941_;
goto v_reusejp_4943_;
}
else
{
lean_object* v_reuseFailAlloc_4946_; 
v_reuseFailAlloc_4946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4946_, 0, v_a_4939_);
v___x_4944_ = v_reuseFailAlloc_4946_;
goto v_reusejp_4943_;
}
v_reusejp_4943_:
{
lean_object* v___x_4945_; 
v___x_4945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4945_, 0, v___x_4944_);
return v___x_4945_;
}
}
}
else
{
lean_object* v_a_4948_; lean_object* v___x_4950_; uint8_t v_isShared_4951_; uint8_t v_isSharedCheck_4958_; 
v_a_4948_ = lean_ctor_get(v_x_4937_, 0);
v_isSharedCheck_4958_ = !lean_is_exclusive(v_x_4937_);
if (v_isSharedCheck_4958_ == 0)
{
v___x_4950_ = v_x_4937_;
v_isShared_4951_ = v_isSharedCheck_4958_;
goto v_resetjp_4949_;
}
else
{
lean_inc(v_a_4948_);
lean_dec(v_x_4937_);
v___x_4950_ = lean_box(0);
v_isShared_4951_ = v_isSharedCheck_4958_;
goto v_resetjp_4949_;
}
v_resetjp_4949_:
{
lean_object* v___x_4952_; lean_object* v___x_4954_; 
v___x_4952_ = lean_st_ref_get(v_a_4948_);
lean_dec(v_a_4948_);
if (v_isShared_4951_ == 0)
{
lean_ctor_set(v___x_4950_, 0, v___x_4952_);
v___x_4954_ = v___x_4950_;
goto v_reusejp_4953_;
}
else
{
lean_object* v_reuseFailAlloc_4957_; 
v_reuseFailAlloc_4957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4957_, 0, v___x_4952_);
v___x_4954_ = v_reuseFailAlloc_4957_;
goto v_reusejp_4953_;
}
v_reusejp_4953_:
{
lean_object* v___x_4955_; lean_object* v___x_4956_; 
v___x_4955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4955_, 0, v___x_4954_);
v___x_4956_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4934_, v_closed_4935_, v___x_4955_, v___f_4936_);
return v___x_4956_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7___boxed(lean_object* v___x_4959_, lean_object* v_closed_4960_, lean_object* v___f_4961_, lean_object* v_x_4962_, lean_object* v___y_4963_){
_start:
{
uint8_t v_closed_boxed_4964_; lean_object* v_res_4965_; 
v_closed_boxed_4964_ = lean_unbox(v_closed_4960_);
v_res_4965_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7(v___x_4959_, v_closed_boxed_4964_, v___f_4961_, v_x_4962_);
return v_res_4965_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8(lean_object* v_id_4966_, lean_object* v___x_4967_, lean_object* v___y_4968_, lean_object* v_x_4969_){
_start:
{
if (lean_ptr_tag(v_x_4969_) == 0)
{
lean_object* v_a_4971_; lean_object* v___x_4973_; uint8_t v_isShared_4974_; uint8_t v_isSharedCheck_4979_; 
lean_dec(v___x_4967_);
v_a_4971_ = lean_ctor_get(v_x_4969_, 0);
v_isSharedCheck_4979_ = !lean_is_exclusive(v_x_4969_);
if (v_isSharedCheck_4979_ == 0)
{
v___x_4973_ = v_x_4969_;
v_isShared_4974_ = v_isSharedCheck_4979_;
goto v_resetjp_4972_;
}
else
{
lean_inc(v_a_4971_);
lean_dec(v_x_4969_);
v___x_4973_ = lean_box(0);
v_isShared_4974_ = v_isSharedCheck_4979_;
goto v_resetjp_4972_;
}
v_resetjp_4972_:
{
lean_object* v___x_4976_; 
if (v_isShared_4974_ == 0)
{
v___x_4976_ = v___x_4973_;
goto v_reusejp_4975_;
}
else
{
lean_object* v_reuseFailAlloc_4978_; 
v_reuseFailAlloc_4978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4978_, 0, v_a_4971_);
v___x_4976_ = v_reuseFailAlloc_4978_;
goto v_reusejp_4975_;
}
v_reusejp_4975_:
{
lean_object* v___x_4977_; 
v___x_4977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4977_, 0, v___x_4976_);
return v___x_4977_;
}
}
}
else
{
lean_object* v_a_4980_; lean_object* v___x_4982_; uint8_t v_isShared_4983_; uint8_t v_isSharedCheck_5010_; 
v_a_4980_ = lean_ctor_get(v_x_4969_, 0);
v_isSharedCheck_5010_ = !lean_is_exclusive(v_x_4969_);
if (v_isSharedCheck_5010_ == 0)
{
v___x_4982_ = v_x_4969_;
v_isShared_4983_ = v_isSharedCheck_5010_;
goto v_resetjp_4981_;
}
else
{
lean_inc(v_a_4980_);
lean_dec(v_x_4969_);
v___x_4982_ = lean_box(0);
v_isShared_4983_ = v_isSharedCheck_5010_;
goto v_resetjp_4981_;
}
v_resetjp_4981_:
{
lean_object* v_capacity_4984_; lean_object* v_size_4985_; lean_object* v_receivers_4986_; uint8_t v_closed_4987_; 
v_capacity_4984_ = lean_ctor_get(v_a_4980_, 2);
lean_inc(v_capacity_4984_);
v_size_4985_ = lean_ctor_get(v_a_4980_, 3);
lean_inc(v_size_4985_);
v_receivers_4986_ = lean_ctor_get(v_a_4980_, 7);
lean_inc(v_receivers_4986_);
v_closed_4987_ = lean_ctor_get_uint8(v_a_4980_, sizeof(void*)*10);
lean_dec(v_a_4980_);
if (v_closed_4987_ == 0)
{
lean_object* v___x_4988_; 
v___x_4988_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe_spec__1___redArg(v_receivers_4986_, v_id_4966_);
lean_dec(v_receivers_4986_);
if (lean_obj_tag(v___x_4988_) == 1)
{
lean_object* v_val_4989_; lean_object* v___x_4991_; uint8_t v_isShared_4992_; uint8_t v_isSharedCheck_5007_; 
v_val_4989_ = lean_ctor_get(v___x_4988_, 0);
v_isSharedCheck_5007_ = !lean_is_exclusive(v___x_4988_);
if (v_isSharedCheck_5007_ == 0)
{
v___x_4991_ = v___x_4988_;
v_isShared_4992_ = v_isSharedCheck_5007_;
goto v_resetjp_4990_;
}
else
{
lean_inc(v_val_4989_);
lean_dec(v___x_4988_);
v___x_4991_ = lean_box(0);
v_isShared_4992_ = v_isSharedCheck_5007_;
goto v_resetjp_4990_;
}
v_resetjp_4990_:
{
uint8_t v___x_4993_; 
v___x_4993_ = lean_nat_dec_eq(v_size_4985_, v___x_4967_);
lean_dec(v_size_4985_);
if (v___x_4993_ == 0)
{
lean_object* v___f_4994_; lean_object* v___x_4995_; lean_object* v___f_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; 
lean_del_object(v___x_4991_);
lean_del_object(v___x_4982_);
lean_inc(v_val_4989_);
v___f_4994_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_4994_, 0, v_val_4989_);
v___x_4995_ = lean_box(v_closed_4987_);
lean_inc(v___x_4967_);
v___f_4996_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__7___boxed), 5, 3);
lean_closure_set(v___f_4996_, 0, v___x_4967_);
lean_closure_set(v___f_4996_, 1, v___x_4995_);
lean_closure_set(v___f_4996_, 2, v___f_4994_);
v___x_4997_ = lean_nat_mod(v_val_4989_, v_capacity_4984_);
lean_dec(v_capacity_4984_);
lean_dec(v_val_4989_);
v___x_4998_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_getSlot___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__1___redArg(v___x_4997_, v___y_4968_);
v___x_4999_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_4967_, v___x_4993_, v___x_4998_, v___f_4996_);
return v___x_4999_;
}
else
{
lean_object* v___x_5000_; lean_object* v___x_5002_; 
lean_dec(v_val_4989_);
lean_dec(v_capacity_4984_);
lean_dec(v___x_4967_);
v___x_5000_ = lean_box(v_closed_4987_);
if (v_isShared_4983_ == 0)
{
lean_ctor_set(v___x_4982_, 0, v___x_5000_);
v___x_5002_ = v___x_4982_;
goto v_reusejp_5001_;
}
else
{
lean_object* v_reuseFailAlloc_5006_; 
v_reuseFailAlloc_5006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5006_, 0, v___x_5000_);
v___x_5002_ = v_reuseFailAlloc_5006_;
goto v_reusejp_5001_;
}
v_reusejp_5001_:
{
lean_object* v___x_5004_; 
if (v_isShared_4992_ == 0)
{
lean_ctor_set_tag(v___x_4991_, 0);
lean_ctor_set(v___x_4991_, 0, v___x_5002_);
v___x_5004_ = v___x_4991_;
goto v_reusejp_5003_;
}
else
{
lean_object* v_reuseFailAlloc_5005_; 
v_reuseFailAlloc_5005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5005_, 0, v___x_5002_);
v___x_5004_ = v_reuseFailAlloc_5005_;
goto v_reusejp_5003_;
}
v_reusejp_5003_:
{
return v___x_5004_;
}
}
}
}
}
else
{
lean_object* v___x_5008_; 
lean_dec(v___x_4988_);
lean_dec(v_size_4985_);
lean_dec(v_capacity_4984_);
lean_del_object(v___x_4982_);
lean_dec(v___x_4967_);
v___x_5008_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1));
return v___x_5008_;
}
}
else
{
lean_object* v___x_5009_; 
lean_dec(v_receivers_4986_);
lean_dec(v_size_4985_);
lean_dec(v_capacity_4984_);
lean_del_object(v___x_4982_);
lean_dec(v___x_4967_);
v___x_5009_ = ((lean_object*)(l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg___closed__1));
return v___x_5009_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8___boxed(lean_object* v_id_5011_, lean_object* v___x_5012_, lean_object* v___y_5013_, lean_object* v_x_5014_, lean_object* v___y_5015_){
_start:
{
lean_object* v_res_5016_; 
v_res_5016_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8(v_id_5011_, v___x_5012_, v___y_5013_, v_x_5014_);
lean_dec(v___y_5013_);
lean_dec(v_id_5011_);
return v_res_5016_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9(lean_object* v_id_5017_, lean_object* v___f_5018_, lean_object* v___y_5019_){
_start:
{
lean_object* v___f_5021_; lean_object* v___x_5022_; lean_object* v___f_5023_; uint8_t v___x_5024_; lean_object* v___x_5025_; lean_object* v___x_5026_; lean_object* v___x_5027_; lean_object* v___x_5028_; lean_object* v___x_5029_; 
lean_inc_n(v___y_5019_, 2);
lean_inc(v_id_5017_);
v___f_5021_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__5___boxed), 5, 3);
lean_closure_set(v___f_5021_, 0, v_id_5017_);
lean_closure_set(v___f_5021_, 1, v___y_5019_);
lean_closure_set(v___f_5021_, 2, v___f_5018_);
v___x_5022_ = lean_unsigned_to_nat(0u);
v___f_5023_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__8___boxed), 5, 3);
lean_closure_set(v___f_5023_, 0, v_id_5017_);
lean_closure_set(v___f_5023_, 1, v___x_5022_);
lean_closure_set(v___f_5023_, 2, v___y_5019_);
v___x_5024_ = 0;
v___x_5025_ = lean_st_ref_get(v___y_5019_);
v___x_5026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5026_, 0, v___x_5025_);
v___x_5027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5027_, 0, v___x_5026_);
v___x_5028_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5022_, v___x_5024_, v___x_5027_, v___f_5023_);
v___x_5029_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5022_, v___x_5024_, v___x_5028_, v___f_5021_);
return v___x_5029_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9___boxed(lean_object* v_id_5030_, lean_object* v___f_5031_, lean_object* v___y_5032_, lean_object* v___y_5033_){
_start:
{
lean_object* v_res_5034_; 
v_res_5034_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9(v_id_5030_, v___f_5031_, v___y_5032_);
lean_dec(v___y_5032_);
return v_res_5034_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(lean_object* v_ch_5037_){
_start:
{
lean_object* v_state_5038_; lean_object* v_id_5039_; lean_object* v___f_5040_; lean_object* v___f_5041_; lean_object* v___f_5042_; lean_object* v___f_5043_; lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; 
v_state_5038_ = lean_ctor_get(v_ch_5037_, 0);
lean_inc_ref_n(v_state_5038_, 2);
v_id_5039_ = lean_ctor_get(v_ch_5037_, 1);
lean_inc(v_id_5039_);
v___f_5040_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__0));
v___f_5041_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_5041_, 0, v_ch_5037_);
v___f_5042_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___closed__1));
v___f_5043_ = lean_alloc_closure((void*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__9___boxed), 4, 2);
lean_closure_set(v___f_5043_, 0, v_id_5039_);
lean_closure_set(v___f_5043_, 1, v___f_5042_);
v___x_5044_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_5044_, 0, lean_box(0));
lean_closure_set(v___x_5044_, 1, lean_box(0));
lean_closure_set(v___x_5044_, 2, v_state_5038_);
lean_closure_set(v___x_5044_, 3, v___f_5043_);
v___x_5045_ = lean_alloc_closure((void*)(l_Std_Mutex_atomically___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__2___boxed), 5, 4);
lean_closure_set(v___x_5045_, 0, lean_box(0));
lean_closure_set(v___x_5045_, 1, lean_box(0));
lean_closure_set(v___x_5045_, 2, v_state_5038_);
lean_closure_set(v___x_5045_, 3, v___f_5040_);
v___x_5046_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5046_, 0, v___x_5044_);
lean_ctor_set(v___x_5046_, 1, v___f_5041_);
lean_ctor_set(v___x_5046_, 2, v___x_5045_);
return v___x_5046_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector(lean_object* v_00_u03b1_5047_, lean_object* v_ch_5048_){
_start:
{
lean_object* v___x_5049_; 
v___x_5049_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(v_ch_5048_);
return v___x_5049_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0(lean_object* v_00_u03b1_5050_, lean_object* v_receiverId_5051_, lean_object* v_a_5052_){
_start:
{
lean_object* v___x_5054_; 
v___x_5054_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___redArg(v_receiverId_5051_, v_a_5052_);
return v___x_5054_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0___boxed(lean_object* v_00_u03b1_5055_, lean_object* v_receiverId_5056_, lean_object* v_a_5057_, lean_object* v___y_5058_){
_start:
{
lean_object* v_res_5059_; 
v_res_5059_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0(v_00_u03b1_5055_, v_receiverId_5056_, v_a_5057_);
lean_dec(v_a_5057_);
return v_res_5059_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3(lean_object* v_00_u03b1_5060_, lean_object* v_q_5061_, lean_object* v___y_5062_){
_start:
{
lean_object* v___x_5064_; 
v___x_5064_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___redArg(v_q_5061_, v___y_5062_);
return v___x_5064_;
}
}
LEAN_EXPORT lean_object* l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3___boxed(lean_object* v_00_u03b1_5065_, lean_object* v_q_5066_, lean_object* v___y_5067_, lean_object* v___y_5068_){
_start:
{
lean_object* v_res_5069_; 
v_res_5069_ = l_Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3(v_00_u03b1_5065_, v_q_5066_, v___y_5067_);
lean_dec(v___y_5067_);
return v_res_5069_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3(lean_object* v_00_u03b1_5070_, lean_object* v_slot_5071_, lean_object* v_next_5072_, lean_object* v_a_5073_){
_start:
{
lean_object* v___x_5075_; 
v___x_5075_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___redArg(v_slot_5071_, v_next_5072_);
return v___x_5075_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b1_5076_, lean_object* v_slot_5077_, lean_object* v_next_5078_, lean_object* v_a_5079_, lean_object* v___y_5080_){
_start:
{
lean_object* v_res_5081_; 
v_res_5081_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getSlotValue___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__3(v_00_u03b1_5076_, v_slot_5077_, v_next_5078_, v_a_5079_);
lean_dec(v_a_5079_);
lean_dec(v_next_5078_);
lean_dec(v_slot_5077_);
return v_res_5081_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_5082_, lean_object* v_a_5083_){
_start:
{
lean_object* v___x_5085_; 
v___x_5085_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___redArg(v_a_5083_);
return v___x_5085_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_5086_, lean_object* v_a_5087_, lean_object* v___y_5088_){
_start:
{
lean_object* v_res_5089_; 
v_res_5089_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_isEmpty___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0_spec__4(v_00_u03b1_5086_, v_a_5087_);
lean_dec(v_a_5087_);
return v_res_5089_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0(lean_object* v_00_u03b1_5090_, lean_object* v_next_5091_, lean_object* v_a_5092_){
_start:
{
lean_object* v___x_5094_; 
v___x_5094_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___redArg(v_next_5091_, v_a_5092_);
return v___x_5094_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0___boxed(lean_object* v_00_u03b1_5095_, lean_object* v_next_5096_, lean_object* v_a_5097_, lean_object* v___y_5098_){
_start:
{
lean_object* v_res_5099_; 
v_res_5099_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_getValueByPosition___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv_x27___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__0_spec__0(v_00_u03b1_5095_, v_next_5096_, v_a_5097_);
lean_dec(v_a_5097_);
return v_res_5099_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4(lean_object* v_00_u03b1_5100_, lean_object* v_x_5101_, lean_object* v_x_5102_, lean_object* v___y_5103_){
_start:
{
lean_object* v___x_5105_; 
v___x_5105_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___redArg(v_x_5101_, v_x_5102_);
return v___x_5105_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4___boxed(lean_object* v_00_u03b1_5106_, lean_object* v_x_5107_, lean_object* v_x_5108_, lean_object* v___y_5109_, lean_object* v___y_5110_){
_start:
{
lean_object* v_res_5111_; 
v_res_5111_ = l_List_filterAuxM___at___00Std_Queue_filterM___at___00__private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector_spec__3_spec__4(v_00_u03b1_5106_, v_x_5107_, v_x_5108_, v___y_5109_);
lean_dec(v___y_5109_);
return v_res_5111_;
}
}
static lean_object* _init_l_Std_Broadcast_new___auto__1(void){
_start:
{
lean_object* v___x_5112_; 
v___x_5112_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26);
return v___x_5112_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new___redArg(lean_object* v_capacity_5113_){
_start:
{
lean_object* v___x_5115_; 
v___x_5115_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_5113_);
return v___x_5115_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new___redArg___boxed(lean_object* v_capacity_5116_, lean_object* v_a_5117_){
_start:
{
lean_object* v_res_5118_; 
v_res_5118_ = l_Std_Broadcast_new___redArg(v_capacity_5116_);
return v_res_5118_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new(lean_object* v_00_u03b1_5119_, lean_object* v_capacity_5120_, lean_object* v_h_5121_){
_start:
{
lean_object* v___x_5123_; 
v___x_5123_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_5120_);
return v___x_5123_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_new___boxed(lean_object* v_00_u03b1_5124_, lean_object* v_capacity_5125_, lean_object* v_h_5126_, lean_object* v_a_5127_){
_start:
{
lean_object* v_res_5128_; 
v_res_5128_ = l_Std_Broadcast_new(v_00_u03b1_5124_, v_capacity_5125_, v_h_5126_);
return v_res_5128_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___redArg(lean_object* v_ch_5129_, lean_object* v_v_5130_){
_start:
{
lean_object* v___x_5132_; 
v___x_5132_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_5129_, v_v_5130_);
return v___x_5132_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___redArg___boxed(lean_object* v_ch_5133_, lean_object* v_v_5134_, lean_object* v_a_5135_){
_start:
{
lean_object* v_res_5136_; 
v_res_5136_ = l_Std_Broadcast_trySend___redArg(v_ch_5133_, v_v_5134_);
return v_res_5136_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend(lean_object* v_00_u03b1_5137_, lean_object* v_ch_5138_, lean_object* v_v_5139_){
_start:
{
lean_object* v___x_5141_; 
v___x_5141_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_5138_, v_v_5139_);
return v___x_5141_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_trySend___boxed(lean_object* v_00_u03b1_5142_, lean_object* v_ch_5143_, lean_object* v_v_5144_, lean_object* v_a_5145_){
_start:
{
lean_object* v_res_5146_; 
v_res_5146_ = l_Std_Broadcast_trySend(v_00_u03b1_5142_, v_ch_5143_, v_v_5144_);
return v_res_5146_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___redArg(lean_object* v_ch_5147_){
_start:
{
lean_object* v___x_5149_; 
v___x_5149_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_ch_5147_);
if (lean_ptr_tag(v___x_5149_) == 0)
{
lean_object* v_a_5150_; lean_object* v___x_5152_; uint8_t v_isShared_5153_; uint8_t v_isSharedCheck_5157_; 
v_a_5150_ = lean_ctor_get(v___x_5149_, 0);
v_isSharedCheck_5157_ = !lean_is_exclusive(v___x_5149_);
if (v_isSharedCheck_5157_ == 0)
{
v___x_5152_ = v___x_5149_;
v_isShared_5153_ = v_isSharedCheck_5157_;
goto v_resetjp_5151_;
}
else
{
lean_inc(v_a_5150_);
lean_dec(v___x_5149_);
v___x_5152_ = lean_box(0);
v_isShared_5153_ = v_isSharedCheck_5157_;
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
lean_object* v_reuseFailAlloc_5156_; 
v_reuseFailAlloc_5156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5156_, 0, v_a_5150_);
v___x_5155_ = v_reuseFailAlloc_5156_;
goto v_reusejp_5154_;
}
v_reusejp_5154_:
{
return v___x_5155_;
}
}
}
else
{
lean_object* v_a_5158_; lean_object* v___x_5160_; uint8_t v_isShared_5161_; uint8_t v_isSharedCheck_5165_; 
v_a_5158_ = lean_ctor_get(v___x_5149_, 0);
v_isSharedCheck_5165_ = !lean_is_exclusive(v___x_5149_);
if (v_isSharedCheck_5165_ == 0)
{
v___x_5160_ = v___x_5149_;
v_isShared_5161_ = v_isSharedCheck_5165_;
goto v_resetjp_5159_;
}
else
{
lean_inc(v_a_5158_);
lean_dec(v___x_5149_);
v___x_5160_ = lean_box(0);
v_isShared_5161_ = v_isSharedCheck_5165_;
goto v_resetjp_5159_;
}
v_resetjp_5159_:
{
lean_object* v___x_5163_; 
if (v_isShared_5161_ == 0)
{
v___x_5163_ = v___x_5160_;
goto v_reusejp_5162_;
}
else
{
lean_object* v_reuseFailAlloc_5164_; 
v_reuseFailAlloc_5164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5164_, 0, v_a_5158_);
v___x_5163_ = v_reuseFailAlloc_5164_;
goto v_reusejp_5162_;
}
v_reusejp_5162_:
{
return v___x_5163_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___redArg___boxed(lean_object* v_ch_5166_, lean_object* v_a_5167_){
_start:
{
lean_object* v_res_5168_; 
v_res_5168_ = l_Std_Broadcast_subscribe___redArg(v_ch_5166_);
return v_res_5168_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe(lean_object* v_00_u03b1_5169_, lean_object* v_ch_5170_){
_start:
{
lean_object* v___x_5172_; 
v___x_5172_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_subscribe___redArg(v_ch_5170_);
if (lean_ptr_tag(v___x_5172_) == 0)
{
lean_object* v_a_5173_; lean_object* v___x_5175_; uint8_t v_isShared_5176_; uint8_t v_isSharedCheck_5180_; 
v_a_5173_ = lean_ctor_get(v___x_5172_, 0);
v_isSharedCheck_5180_ = !lean_is_exclusive(v___x_5172_);
if (v_isSharedCheck_5180_ == 0)
{
v___x_5175_ = v___x_5172_;
v_isShared_5176_ = v_isSharedCheck_5180_;
goto v_resetjp_5174_;
}
else
{
lean_inc(v_a_5173_);
lean_dec(v___x_5172_);
v___x_5175_ = lean_box(0);
v_isShared_5176_ = v_isSharedCheck_5180_;
goto v_resetjp_5174_;
}
v_resetjp_5174_:
{
lean_object* v___x_5178_; 
if (v_isShared_5176_ == 0)
{
v___x_5178_ = v___x_5175_;
goto v_reusejp_5177_;
}
else
{
lean_object* v_reuseFailAlloc_5179_; 
v_reuseFailAlloc_5179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5179_, 0, v_a_5173_);
v___x_5178_ = v_reuseFailAlloc_5179_;
goto v_reusejp_5177_;
}
v_reusejp_5177_:
{
return v___x_5178_;
}
}
}
else
{
lean_object* v_a_5181_; lean_object* v___x_5183_; uint8_t v_isShared_5184_; uint8_t v_isSharedCheck_5188_; 
v_a_5181_ = lean_ctor_get(v___x_5172_, 0);
v_isSharedCheck_5188_ = !lean_is_exclusive(v___x_5172_);
if (v_isSharedCheck_5188_ == 0)
{
v___x_5183_ = v___x_5172_;
v_isShared_5184_ = v_isSharedCheck_5188_;
goto v_resetjp_5182_;
}
else
{
lean_inc(v_a_5181_);
lean_dec(v___x_5172_);
v___x_5183_ = lean_box(0);
v_isShared_5184_ = v_isSharedCheck_5188_;
goto v_resetjp_5182_;
}
v_resetjp_5182_:
{
lean_object* v___x_5186_; 
if (v_isShared_5184_ == 0)
{
v___x_5186_ = v___x_5183_;
goto v_reusejp_5185_;
}
else
{
lean_object* v_reuseFailAlloc_5187_; 
v_reuseFailAlloc_5187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5187_, 0, v_a_5181_);
v___x_5186_ = v_reuseFailAlloc_5187_;
goto v_reusejp_5185_;
}
v_reusejp_5185_:
{
return v___x_5186_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_subscribe___boxed(lean_object* v_00_u03b1_5189_, lean_object* v_ch_5190_, lean_object* v_a_5191_){
_start:
{
lean_object* v_res_5192_; 
v_res_5192_ = l_Std_Broadcast_subscribe(v_00_u03b1_5189_, v_ch_5190_);
return v_res_5192_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close___redArg(lean_object* v_ch_5193_){
_start:
{
lean_object* v___x_5195_; 
v___x_5195_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_5193_);
if (lean_ptr_tag(v___x_5195_) == 0)
{
lean_object* v_a_5196_; lean_object* v___x_5198_; uint8_t v_isShared_5199_; uint8_t v_isSharedCheck_5203_; 
v_a_5196_ = lean_ctor_get(v___x_5195_, 0);
v_isSharedCheck_5203_ = !lean_is_exclusive(v___x_5195_);
if (v_isSharedCheck_5203_ == 0)
{
v___x_5198_ = v___x_5195_;
v_isShared_5199_ = v_isSharedCheck_5203_;
goto v_resetjp_5197_;
}
else
{
lean_inc(v_a_5196_);
lean_dec(v___x_5195_);
v___x_5198_ = lean_box(0);
v_isShared_5199_ = v_isSharedCheck_5203_;
goto v_resetjp_5197_;
}
v_resetjp_5197_:
{
lean_object* v___x_5201_; 
if (v_isShared_5199_ == 0)
{
v___x_5201_ = v___x_5198_;
goto v_reusejp_5200_;
}
else
{
lean_object* v_reuseFailAlloc_5202_; 
v_reuseFailAlloc_5202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5202_, 0, v_a_5196_);
v___x_5201_ = v_reuseFailAlloc_5202_;
goto v_reusejp_5200_;
}
v_reusejp_5200_:
{
return v___x_5201_;
}
}
}
else
{
lean_object* v_a_5204_; lean_object* v___x_5206_; uint8_t v_isShared_5207_; uint8_t v_isSharedCheck_5221_; 
v_a_5204_ = lean_ctor_get(v___x_5195_, 0);
v_isSharedCheck_5221_ = !lean_is_exclusive(v___x_5195_);
if (v_isSharedCheck_5221_ == 0)
{
v___x_5206_ = v___x_5195_;
v_isShared_5207_ = v_isSharedCheck_5221_;
goto v_resetjp_5205_;
}
else
{
lean_inc(v_a_5204_);
lean_dec(v___x_5195_);
v___x_5206_ = lean_box(0);
v_isShared_5207_ = v_isSharedCheck_5221_;
goto v_resetjp_5205_;
}
v_resetjp_5205_:
{
uint8_t v___x_5208_; 
v___x_5208_ = lean_unbox(v_a_5204_);
lean_dec(v_a_5204_);
switch(v___x_5208_)
{
case 0:
{
lean_object* v___x_5209_; lean_object* v___x_5211_; 
v___x_5209_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__0));
if (v_isShared_5207_ == 0)
{
lean_ctor_set(v___x_5206_, 0, v___x_5209_);
v___x_5211_ = v___x_5206_;
goto v_reusejp_5210_;
}
else
{
lean_object* v_reuseFailAlloc_5212_; 
v_reuseFailAlloc_5212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5212_, 0, v___x_5209_);
v___x_5211_ = v_reuseFailAlloc_5212_;
goto v_reusejp_5210_;
}
v_reusejp_5210_:
{
return v___x_5211_;
}
}
case 1:
{
lean_object* v___x_5213_; lean_object* v___x_5215_; 
v___x_5213_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__1));
if (v_isShared_5207_ == 0)
{
lean_ctor_set(v___x_5206_, 0, v___x_5213_);
v___x_5215_ = v___x_5206_;
goto v_reusejp_5214_;
}
else
{
lean_object* v_reuseFailAlloc_5216_; 
v_reuseFailAlloc_5216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5216_, 0, v___x_5213_);
v___x_5215_ = v_reuseFailAlloc_5216_;
goto v_reusejp_5214_;
}
v_reusejp_5214_:
{
return v___x_5215_;
}
}
case 2:
{
lean_object* v___x_5217_; lean_object* v___x_5219_; 
v___x_5217_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__2));
if (v_isShared_5207_ == 0)
{
lean_ctor_set(v___x_5206_, 0, v___x_5217_);
v___x_5219_ = v___x_5206_;
goto v_reusejp_5218_;
}
else
{
lean_object* v_reuseFailAlloc_5220_; 
v_reuseFailAlloc_5220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5220_, 0, v___x_5217_);
v___x_5219_ = v_reuseFailAlloc_5220_;
goto v_reusejp_5218_;
}
v_reusejp_5218_:
{
return v___x_5219_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close___redArg___boxed(lean_object* v_ch_5222_, lean_object* v_a_5223_){
_start:
{
lean_object* v_res_5224_; 
v_res_5224_ = l_Std_Broadcast_close___redArg(v_ch_5222_);
return v_res_5224_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close(lean_object* v_00_u03b1_5225_, lean_object* v_ch_5226_){
_start:
{
lean_object* v___x_5228_; 
v___x_5228_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_close___redArg(v_ch_5226_);
if (lean_ptr_tag(v___x_5228_) == 0)
{
lean_object* v_a_5229_; lean_object* v___x_5231_; uint8_t v_isShared_5232_; uint8_t v_isSharedCheck_5236_; 
v_a_5229_ = lean_ctor_get(v___x_5228_, 0);
v_isSharedCheck_5236_ = !lean_is_exclusive(v___x_5228_);
if (v_isSharedCheck_5236_ == 0)
{
v___x_5231_ = v___x_5228_;
v_isShared_5232_ = v_isSharedCheck_5236_;
goto v_resetjp_5230_;
}
else
{
lean_inc(v_a_5229_);
lean_dec(v___x_5228_);
v___x_5231_ = lean_box(0);
v_isShared_5232_ = v_isSharedCheck_5236_;
goto v_resetjp_5230_;
}
v_resetjp_5230_:
{
lean_object* v___x_5234_; 
if (v_isShared_5232_ == 0)
{
v___x_5234_ = v___x_5231_;
goto v_reusejp_5233_;
}
else
{
lean_object* v_reuseFailAlloc_5235_; 
v_reuseFailAlloc_5235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5235_, 0, v_a_5229_);
v___x_5234_ = v_reuseFailAlloc_5235_;
goto v_reusejp_5233_;
}
v_reusejp_5233_:
{
return v___x_5234_;
}
}
}
else
{
lean_object* v_a_5237_; lean_object* v___x_5239_; uint8_t v_isShared_5240_; uint8_t v_isSharedCheck_5254_; 
v_a_5237_ = lean_ctor_get(v___x_5228_, 0);
v_isSharedCheck_5254_ = !lean_is_exclusive(v___x_5228_);
if (v_isSharedCheck_5254_ == 0)
{
v___x_5239_ = v___x_5228_;
v_isShared_5240_ = v_isSharedCheck_5254_;
goto v_resetjp_5238_;
}
else
{
lean_inc(v_a_5237_);
lean_dec(v___x_5228_);
v___x_5239_ = lean_box(0);
v_isShared_5240_ = v_isSharedCheck_5254_;
goto v_resetjp_5238_;
}
v_resetjp_5238_:
{
uint8_t v___x_5241_; 
v___x_5241_ = lean_unbox(v_a_5237_);
lean_dec(v_a_5237_);
switch(v___x_5241_)
{
case 0:
{
lean_object* v___x_5242_; lean_object* v___x_5244_; 
v___x_5242_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__0));
if (v_isShared_5240_ == 0)
{
lean_ctor_set(v___x_5239_, 0, v___x_5242_);
v___x_5244_ = v___x_5239_;
goto v_reusejp_5243_;
}
else
{
lean_object* v_reuseFailAlloc_5245_; 
v_reuseFailAlloc_5245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5245_, 0, v___x_5242_);
v___x_5244_ = v_reuseFailAlloc_5245_;
goto v_reusejp_5243_;
}
v_reusejp_5243_:
{
return v___x_5244_;
}
}
case 1:
{
lean_object* v___x_5246_; lean_object* v___x_5248_; 
v___x_5246_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__1));
if (v_isShared_5240_ == 0)
{
lean_ctor_set(v___x_5239_, 0, v___x_5246_);
v___x_5248_ = v___x_5239_;
goto v_reusejp_5247_;
}
else
{
lean_object* v_reuseFailAlloc_5249_; 
v_reuseFailAlloc_5249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5249_, 0, v___x_5246_);
v___x_5248_ = v_reuseFailAlloc_5249_;
goto v_reusejp_5247_;
}
v_reusejp_5247_:
{
return v___x_5248_;
}
}
case 2:
{
lean_object* v___x_5250_; lean_object* v___x_5252_; 
v___x_5250_ = ((lean_object*)(l_Std_instMonadLiftBroadcastIO___lam__0___closed__2));
if (v_isShared_5240_ == 0)
{
lean_ctor_set(v___x_5239_, 0, v___x_5250_);
v___x_5252_ = v___x_5239_;
goto v_reusejp_5251_;
}
else
{
lean_object* v_reuseFailAlloc_5253_; 
v_reuseFailAlloc_5253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5253_, 0, v___x_5250_);
v___x_5252_ = v_reuseFailAlloc_5253_;
goto v_reusejp_5251_;
}
v_reusejp_5251_:
{
return v___x_5252_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_close___boxed(lean_object* v_00_u03b1_5255_, lean_object* v_ch_5256_, lean_object* v_a_5257_){
_start:
{
lean_object* v_res_5258_; 
v_res_5258_ = l_Std_Broadcast_close(v_00_u03b1_5255_, v_ch_5256_);
return v_res_5258_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___lam__0(lean_object* v_x_5259_){
_start:
{
lean_object* v___y_5262_; 
if (lean_ptr_tag(v_x_5259_) == 0)
{
lean_object* v_a_5266_; uint8_t v___x_5267_; 
v_a_5266_ = lean_ctor_get(v_x_5259_, 0);
lean_inc(v_a_5266_);
lean_dec_ref_known(v_x_5259_, 1);
v___x_5267_ = lean_unbox(v_a_5266_);
lean_dec(v_a_5266_);
switch(v___x_5267_)
{
case 0:
{
lean_object* v___x_5268_; 
v___x_5268_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__0));
v___y_5262_ = v___x_5268_;
goto v___jp_5261_;
}
case 1:
{
lean_object* v___x_5269_; 
v___x_5269_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__1));
v___y_5262_ = v___x_5269_;
goto v___jp_5261_;
}
case 2:
{
lean_object* v___x_5270_; 
v___x_5270_ = ((lean_object*)(l_Std_instToStringBroadcastError___lam__0___closed__2));
v___y_5262_ = v___x_5270_;
goto v___jp_5261_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_5271_; lean_object* v___x_5273_; uint8_t v_isShared_5274_; uint8_t v_isSharedCheck_5279_; 
v_a_5271_ = lean_ctor_get(v_x_5259_, 0);
v_isSharedCheck_5279_ = !lean_is_exclusive(v_x_5259_);
if (v_isSharedCheck_5279_ == 0)
{
v___x_5273_ = v_x_5259_;
v_isShared_5274_ = v_isSharedCheck_5279_;
goto v_resetjp_5272_;
}
else
{
lean_inc(v_a_5271_);
lean_dec(v_x_5259_);
v___x_5273_ = lean_box(0);
v_isShared_5274_ = v_isSharedCheck_5279_;
goto v_resetjp_5272_;
}
v_resetjp_5272_:
{
lean_object* v___x_5276_; 
if (v_isShared_5274_ == 0)
{
v___x_5276_ = v___x_5273_;
goto v_reusejp_5275_;
}
else
{
lean_object* v_reuseFailAlloc_5278_; 
v_reuseFailAlloc_5278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5278_, 0, v_a_5271_);
v___x_5276_ = v_reuseFailAlloc_5278_;
goto v_reusejp_5275_;
}
v_reusejp_5275_:
{
lean_object* v___x_5277_; 
v___x_5277_ = lean_task_pure(v___x_5276_);
return v___x_5277_;
}
}
}
v___jp_5261_:
{
lean_object* v___x_5263_; lean_object* v___x_5264_; lean_object* v___x_5265_; 
lean_inc_ref(v___y_5262_);
v___x_5263_ = lean_mk_io_user_error(v___y_5262_);
v___x_5264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5264_, 0, v___x_5263_);
v___x_5265_ = lean_task_pure(v___x_5264_);
return v___x_5265_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___lam__0___boxed(lean_object* v_x_5280_, lean_object* v___y_5281_){
_start:
{
lean_object* v_res_5282_; 
v_res_5282_ = l_Std_Broadcast_send___redArg___lam__0(v_x_5280_);
return v_res_5282_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg(lean_object* v_ch_5284_, lean_object* v_v_5285_){
_start:
{
lean_object* v___f_5287_; lean_object* v___x_5288_; lean_object* v___x_5289_; uint8_t v___x_5290_; lean_object* v___x_5291_; 
v___f_5287_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5288_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5284_, v_v_5285_);
v___x_5289_ = lean_unsigned_to_nat(0u);
v___x_5290_ = 1;
v___x_5291_ = lean_io_bind_task(v___x_5288_, v___f_5287_, v___x_5289_, v___x_5290_);
return v___x_5291_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___redArg___boxed(lean_object* v_ch_5292_, lean_object* v_v_5293_, lean_object* v_a_5294_){
_start:
{
lean_object* v_res_5295_; 
v_res_5295_ = l_Std_Broadcast_send___redArg(v_ch_5292_, v_v_5293_);
return v_res_5295_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send(lean_object* v_00_u03b1_5296_, lean_object* v_ch_5297_, lean_object* v_v_5298_){
_start:
{
lean_object* v___f_5300_; lean_object* v___x_5301_; lean_object* v___x_5302_; uint8_t v___x_5303_; lean_object* v___x_5304_; 
v___f_5300_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5301_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5297_, v_v_5298_);
v___x_5302_ = lean_unsigned_to_nat(0u);
v___x_5303_ = 1;
v___x_5304_ = lean_io_bind_task(v___x_5301_, v___f_5300_, v___x_5302_, v___x_5303_);
return v___x_5304_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_send___boxed(lean_object* v_00_u03b1_5305_, lean_object* v_ch_5306_, lean_object* v_v_5307_, lean_object* v_a_5308_){
_start:
{
lean_object* v_res_5309_; 
v_res_5309_ = l_Std_Broadcast_send(v_00_u03b1_5305_, v_ch_5306_, v_v_5307_);
return v_res_5309_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___redArg(lean_object* v_ch_5310_){
_start:
{
lean_object* v___x_5312_; 
v___x_5312_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5310_);
return v___x_5312_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___redArg___boxed(lean_object* v_ch_5313_, lean_object* v_a_5314_){
_start:
{
lean_object* v_res_5315_; 
v_res_5315_ = l_Std_Broadcast_Receiver_tryRecv___redArg(v_ch_5313_);
return v_res_5315_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv(lean_object* v_00_u03b1_5316_, lean_object* v_ch_5317_){
_start:
{
lean_object* v___x_5319_; 
v___x_5319_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5317_);
return v___x_5319_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_tryRecv___boxed(lean_object* v_00_u03b1_5320_, lean_object* v_ch_5321_, lean_object* v_a_5322_){
_start:
{
lean_object* v_res_5323_; 
v_res_5323_ = l_Std_Broadcast_Receiver_tryRecv(v_00_u03b1_5320_, v_ch_5321_);
return v_res_5323_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___redArg(lean_object* v_ch_5324_){
_start:
{
lean_object* v___x_5326_; 
v___x_5326_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_5324_);
return v___x_5326_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___redArg___boxed(lean_object* v_ch_5327_, lean_object* v_a_5328_){
_start:
{
lean_object* v_res_5329_; 
v_res_5329_ = l_Std_Broadcast_Receiver_recv___redArg(v_ch_5327_);
return v_res_5329_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv(lean_object* v_00_u03b1_5330_, lean_object* v_inst_5331_, lean_object* v_ch_5332_){
_start:
{
lean_object* v___x_5334_; 
v___x_5334_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_5332_);
return v___x_5334_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recv___boxed(lean_object* v_00_u03b1_5335_, lean_object* v_inst_5336_, lean_object* v_ch_5337_, lean_object* v_a_5338_){
_start:
{
lean_object* v_res_5339_; 
v_res_5339_ = l_Std_Broadcast_Receiver_recv(v_00_u03b1_5335_, v_inst_5336_, v_ch_5337_);
lean_dec(v_inst_5336_);
return v_res_5339_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector___redArg(lean_object* v_ch_5340_){
_start:
{
lean_object* v___x_5341_; 
v___x_5341_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(v_ch_5340_);
return v___x_5341_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector(lean_object* v_00_u03b1_5342_, lean_object* v_inst_5343_, lean_object* v_ch_5344_){
_start:
{
lean_object* v___x_5345_; 
v___x_5345_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg(v_ch_5344_);
return v___x_5345_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_recvSelector___boxed(lean_object* v_00_u03b1_5346_, lean_object* v_inst_5347_, lean_object* v_ch_5348_){
_start:
{
lean_object* v_res_5349_; 
v_res_5349_ = l_Std_Broadcast_Receiver_recvSelector(v_00_u03b1_5346_, v_inst_5347_, v_ch_5348_);
lean_dec(v_inst_5347_);
return v_res_5349_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___redArg(lean_object* v_ch_5350_){
_start:
{
lean_object* v___x_5352_; 
v___x_5352_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_ch_5350_);
return v___x_5352_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___redArg___boxed(lean_object* v_ch_5353_, lean_object* v_a_5354_){
_start:
{
lean_object* v_res_5355_; 
v_res_5355_ = l_Std_Broadcast_Receiver_unsubscribe___redArg(v_ch_5353_);
return v_res_5355_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe(lean_object* v_00_u03b1_5356_, lean_object* v_ch_5357_){
_start:
{
lean_object* v___x_5359_; 
v___x_5359_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_unsubscribe___redArg(v_ch_5357_);
return v___x_5359_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_unsubscribe___boxed(lean_object* v_00_u03b1_5360_, lean_object* v_ch_5361_, lean_object* v_a_5362_){
_start:
{
lean_object* v_res_5363_; 
v_res_5363_ = l_Std_Broadcast_Receiver_unsubscribe(v_00_u03b1_5360_, v_ch_5361_);
return v_res_5363_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___redArg(lean_object* v_f_5364_, lean_object* v_ch_5365_, lean_object* v_prio_5366_){
_start:
{
lean_object* v___x_5368_; 
v___x_5368_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_5364_, v_ch_5365_, v_prio_5366_);
return v___x_5368_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___redArg___boxed(lean_object* v_f_5369_, lean_object* v_ch_5370_, lean_object* v_prio_5371_, lean_object* v_a_5372_){
_start:
{
lean_object* v_res_5373_; 
v_res_5373_ = l_Std_Broadcast_Receiver_forAsync___redArg(v_f_5369_, v_ch_5370_, v_prio_5371_);
return v_res_5373_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync(lean_object* v_00_u03b1_5374_, lean_object* v_f_5375_, lean_object* v_ch_5376_, lean_object* v_prio_5377_){
_start:
{
lean_object* v___x_5379_; 
v___x_5379_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_forAsync___redArg(v_f_5375_, v_ch_5376_, v_prio_5377_);
return v___x_5379_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_forAsync___boxed(lean_object* v_00_u03b1_5380_, lean_object* v_f_5381_, lean_object* v_ch_5382_, lean_object* v_prio_5383_, lean_object* v_a_5384_){
_start:
{
lean_object* v_res_5385_; 
v_res_5385_ = l_Std_Broadcast_Receiver_forAsync(v_00_u03b1_5380_, v_f_5381_, v_ch_5382_, v_prio_5383_);
return v_res_5385_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg(){
_start:
{
lean_object* v___x_5392_; 
v___x_5392_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___closed__2));
return v___x_5392_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg___boxed(lean_object* v___dummy_5393_){
_start:
{
lean_object* v_res_5394_; 
v_res_5394_ = l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg();
return v_res_5394_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5395_; 
v___x_5395_ = l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___redArg();
return v___x_5395_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited(lean_object* v_00_u03b1_5396_, lean_object* v_inst_5397_){
_start:
{
lean_object* v___x_5398_; 
v___x_5398_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0, &l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0_once, _init_l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___closed__0);
return v___x_5398_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited___boxed(lean_object* v_00_u03b1_5399_, lean_object* v_inst_5400_){
_start:
{
lean_object* v_res_5401_; 
v_res_5401_ = l_Std_Broadcast_Receiver_instAsyncStreamOptionOfInhabited(v_00_u03b1_5399_, v_inst_5400_);
lean_dec(v_inst_5400_);
return v_res_5401_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__0(lean_object* v_a_5402_){
_start:
{
lean_object* v___x_5403_; 
v___x_5403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5403_, 0, v_a_5402_);
return v___x_5403_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1(lean_object* v___f_5404_, lean_object* v_x_5405_){
_start:
{
if (lean_ptr_tag(v_x_5405_) == 0)
{
lean_object* v_a_5407_; lean_object* v___x_5409_; uint8_t v_isShared_5410_; uint8_t v_isSharedCheck_5415_; 
lean_dec_ref(v___f_5404_);
v_a_5407_ = lean_ctor_get(v_x_5405_, 0);
v_isSharedCheck_5415_ = !lean_is_exclusive(v_x_5405_);
if (v_isSharedCheck_5415_ == 0)
{
v___x_5409_ = v_x_5405_;
v_isShared_5410_ = v_isSharedCheck_5415_;
goto v_resetjp_5408_;
}
else
{
lean_inc(v_a_5407_);
lean_dec(v_x_5405_);
v___x_5409_ = lean_box(0);
v_isShared_5410_ = v_isSharedCheck_5415_;
goto v_resetjp_5408_;
}
v_resetjp_5408_:
{
lean_object* v___x_5412_; 
if (v_isShared_5410_ == 0)
{
v___x_5412_ = v___x_5409_;
goto v_reusejp_5411_;
}
else
{
lean_object* v_reuseFailAlloc_5414_; 
v_reuseFailAlloc_5414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5414_, 0, v_a_5407_);
v___x_5412_ = v_reuseFailAlloc_5414_;
goto v_reusejp_5411_;
}
v_reusejp_5411_:
{
lean_object* v___x_5413_; 
v___x_5413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5413_, 0, v___x_5412_);
return v___x_5413_;
}
}
}
else
{
lean_object* v_a_5416_; 
v_a_5416_ = lean_ctor_get(v_x_5405_, 0);
lean_inc(v_a_5416_);
lean_dec_ref_known(v_x_5405_, 1);
if (lean_obj_tag(v_a_5416_) == 0)
{
lean_object* v_a_5417_; lean_object* v___x_5419_; uint8_t v_isShared_5420_; uint8_t v_isSharedCheck_5425_; 
lean_dec_ref(v___f_5404_);
v_a_5417_ = lean_ctor_get(v_a_5416_, 0);
v_isSharedCheck_5425_ = !lean_is_exclusive(v_a_5416_);
if (v_isSharedCheck_5425_ == 0)
{
v___x_5419_ = v_a_5416_;
v_isShared_5420_ = v_isSharedCheck_5425_;
goto v_resetjp_5418_;
}
else
{
lean_inc(v_a_5417_);
lean_dec(v_a_5416_);
v___x_5419_ = lean_box(0);
v_isShared_5420_ = v_isSharedCheck_5425_;
goto v_resetjp_5418_;
}
v_resetjp_5418_:
{
lean_object* v___x_5422_; 
if (v_isShared_5420_ == 0)
{
v___x_5422_ = v___x_5419_;
goto v_reusejp_5421_;
}
else
{
lean_object* v_reuseFailAlloc_5424_; 
v_reuseFailAlloc_5424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5424_, 0, v_a_5417_);
v___x_5422_ = v_reuseFailAlloc_5424_;
goto v_reusejp_5421_;
}
v_reusejp_5421_:
{
lean_object* v___x_5423_; 
v___x_5423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5423_, 0, v___x_5422_);
return v___x_5423_;
}
}
}
else
{
lean_object* v_a_5426_; lean_object* v___x_5427_; uint8_t v___x_5428_; lean_object* v___x_5429_; lean_object* v___x_5430_; 
v_a_5426_ = lean_ctor_get(v_a_5416_, 0);
lean_inc(v_a_5426_);
lean_dec_ref_known(v_a_5416_, 1);
v___x_5427_ = lean_unsigned_to_nat(0u);
v___x_5428_ = 1;
v___x_5429_ = lean_task_map(v___f_5404_, v_a_5426_, v___x_5427_, v___x_5428_);
v___x_5430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5430_, 0, v___x_5429_);
return v___x_5430_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1___boxed(lean_object* v___f_5431_, lean_object* v_x_5432_, lean_object* v___y_5433_){
_start:
{
lean_object* v_res_5434_; 
v_res_5434_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__1(v___f_5431_, v_x_5432_);
return v_res_5434_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2(lean_object* v___f_5435_, lean_object* v_receiver_5436_){
_start:
{
lean_object* v___x_5438_; uint8_t v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; lean_object* v___x_5442_; lean_object* v___x_5443_; lean_object* v___x_5444_; 
v___x_5438_ = lean_unsigned_to_nat(0u);
v___x_5439_ = 0;
v___x_5440_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_receiver_5436_);
v___x_5441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5441_, 0, v___x_5440_);
v___x_5442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5442_, 0, v___x_5441_);
v___x_5443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5443_, 0, v___x_5442_);
v___x_5444_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5438_, v___x_5439_, v___x_5443_, v___f_5435_);
return v___x_5444_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2___boxed(lean_object* v___f_5445_, lean_object* v_receiver_5446_, lean_object* v___y_5447_){
_start:
{
lean_object* v_res_5448_; 
v_res_5448_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___lam__2(v___f_5445_, v_receiver_5446_);
return v_res_5448_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg(){
_start:
{
lean_object* v___f_5455_; 
v___f_5455_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___closed__2));
return v___f_5455_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg___boxed(lean_object* v___dummy_5456_){
_start:
{
lean_object* v_res_5457_; 
v_res_5457_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg();
return v_res_5457_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5458_; 
v___x_5458_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___redArg();
return v___x_5458_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited(lean_object* v_00_u03b1_5459_, lean_object* v_inst_5460_){
_start:
{
lean_object* v___x_5461_; 
v___x_5461_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0, &l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0_once, _init_l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___closed__0);
return v___x_5461_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited___boxed(lean_object* v_00_u03b1_5462_, lean_object* v_inst_5463_){
_start:
{
lean_object* v_res_5464_; 
v_res_5464_ = l_Std_Broadcast_Receiver_instAsyncReadOptionOfInhabited(v_00_u03b1_5462_, v_inst_5463_);
lean_dec(v_inst_5463_);
return v_res_5464_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0(lean_object* v_x_5469_){
_start:
{
if (lean_ptr_tag(v_x_5469_) == 0)
{
lean_object* v_a_5471_; lean_object* v___x_5473_; uint8_t v_isShared_5474_; uint8_t v_isSharedCheck_5479_; 
v_a_5471_ = lean_ctor_get(v_x_5469_, 0);
v_isSharedCheck_5479_ = !lean_is_exclusive(v_x_5469_);
if (v_isSharedCheck_5479_ == 0)
{
v___x_5473_ = v_x_5469_;
v_isShared_5474_ = v_isSharedCheck_5479_;
goto v_resetjp_5472_;
}
else
{
lean_inc(v_a_5471_);
lean_dec(v_x_5469_);
v___x_5473_ = lean_box(0);
v_isShared_5474_ = v_isSharedCheck_5479_;
goto v_resetjp_5472_;
}
v_resetjp_5472_:
{
lean_object* v___x_5476_; 
if (v_isShared_5474_ == 0)
{
v___x_5476_ = v___x_5473_;
goto v_reusejp_5475_;
}
else
{
lean_object* v_reuseFailAlloc_5478_; 
v_reuseFailAlloc_5478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5478_, 0, v_a_5471_);
v___x_5476_ = v_reuseFailAlloc_5478_;
goto v_reusejp_5475_;
}
v_reusejp_5475_:
{
lean_object* v___x_5477_; 
v___x_5477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5477_, 0, v___x_5476_);
return v___x_5477_;
}
}
}
else
{
lean_object* v_a_5480_; lean_object* v___x_5481_; lean_object* v___x_5482_; uint8_t v___x_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; 
v_a_5480_ = lean_ctor_get(v_x_5469_, 0);
lean_inc(v_a_5480_);
lean_dec_ref_known(v_x_5469_, 1);
v___x_5481_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___closed__1));
v___x_5482_ = lean_unsigned_to_nat(0u);
v___x_5483_ = 0;
v___x_5484_ = lean_task_map(v___x_5481_, v_a_5480_, v___x_5482_, v___x_5483_);
v___x_5485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5485_, 0, v___x_5484_);
return v___x_5485_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0___boxed(lean_object* v_x_5486_, lean_object* v___y_5487_){
_start:
{
lean_object* v_res_5488_; 
v_res_5488_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__0(v_x_5486_);
return v_res_5488_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2(lean_object* v___f_5489_, lean_object* v___f_5490_, lean_object* v_receiver_5491_, lean_object* v_x_5492_){
_start:
{
lean_object* v___x_5494_; uint8_t v___x_5495_; lean_object* v___x_5496_; uint8_t v___x_5497_; lean_object* v___x_5498_; lean_object* v___x_5499_; lean_object* v___x_5500_; lean_object* v___x_5501_; 
v___x_5494_ = lean_unsigned_to_nat(0u);
v___x_5495_ = 0;
v___x_5496_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_receiver_5491_, v_x_5492_);
v___x_5497_ = 1;
v___x_5498_ = lean_io_bind_task(v___x_5496_, v___f_5489_, v___x_5494_, v___x_5497_);
v___x_5499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5499_, 0, v___x_5498_);
v___x_5500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5500_, 0, v___x_5499_);
v___x_5501_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_box(0), lean_box(0), v___x_5494_, v___x_5495_, v___x_5500_, v___f_5490_);
return v___x_5501_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2___boxed(lean_object* v___f_5502_, lean_object* v___f_5503_, lean_object* v_receiver_5504_, lean_object* v_x_5505_, lean_object* v___y_5506_){
_start:
{
lean_object* v_res_5507_; 
v_res_5507_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__2(v___f_5502_, v___f_5503_, v_receiver_5504_, v_x_5505_);
return v_res_5507_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1(lean_object* v_x_5508_){
_start:
{
lean_object* v___x_5510_; 
v___x_5510_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
return v___x_5510_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1___boxed(lean_object* v_x_5511_, lean_object* v___y_5512_){
_start:
{
lean_object* v_res_5513_; 
v_res_5513_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__1(v_x_5511_);
lean_dec_ref(v_x_5511_);
return v_res_5513_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3(lean_object* v___f_5514_, lean_object* v_socket_5515_, lean_object* v_x_5516_, lean_object* v___y_5517_){
_start:
{
lean_object* v___x_5519_; 
v___x_5519_ = lean_apply_3(v___f_5514_, v_socket_5515_, v___y_5517_, lean_box(0));
return v___x_5519_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3___boxed(lean_object* v___f_5520_, lean_object* v_socket_5521_, lean_object* v_x_5522_, lean_object* v___y_5523_, lean_object* v___y_5524_){
_start:
{
lean_object* v_res_5525_; 
v_res_5525_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3(v___f_5520_, v_socket_5521_, v_x_5522_, v___y_5523_);
return v_res_5525_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4(lean_object* v___f_5526_, lean_object* v___x_5527_, lean_object* v_socket_5528_, lean_object* v_data_5529_){
_start:
{
lean_object* v___x_5531_; lean_object* v___x_5532_; lean_object* v___x_5533_; uint8_t v___x_5534_; 
v___x_5531_ = lean_unsigned_to_nat(0u);
v___x_5532_ = lean_array_get_size(v_data_5529_);
v___x_5533_ = lean_box(0);
v___x_5534_ = lean_nat_dec_lt(v___x_5531_, v___x_5532_);
if (v___x_5534_ == 0)
{
lean_object* v___x_5535_; 
lean_dec_ref(v_data_5529_);
lean_dec_ref(v_socket_5528_);
lean_dec_ref(v___x_5527_);
lean_dec_ref(v___f_5526_);
v___x_5535_ = ((lean_object*)(l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recvSelector___redArg___lam__0___closed__1));
return v___x_5535_;
}
else
{
lean_object* v___f_5536_; size_t v___x_5537_; size_t v___x_5538_; lean_object* v___x_470__overap_5539_; lean_object* v___x_5540_; 
v___f_5536_ = lean_alloc_closure((void*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__3___boxed), 5, 2);
lean_closure_set(v___f_5536_, 0, v___f_5526_);
lean_closure_set(v___f_5536_, 1, v_socket_5528_);
v___x_5537_ = ((size_t)0ULL);
v___x_5538_ = lean_usize_of_nat(v___x_5532_);
v___x_470__overap_5539_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_5527_, v___f_5536_, v_data_5529_, v___x_5537_, v___x_5538_, v___x_5533_);
v___x_5540_ = lean_apply_1(v___x_470__overap_5539_, lean_box(0));
return v___x_5540_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4___boxed(lean_object* v___f_5541_, lean_object* v___x_5542_, lean_object* v_socket_5543_, lean_object* v_data_5544_, lean_object* v___y_5545_){
_start:
{
lean_object* v_res_5546_; 
v_res_5546_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4(v___f_5541_, v___x_5542_, v_socket_5543_, v_data_5544_);
return v_res_5546_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3(void){
_start:
{
lean_object* v___x_5552_; 
v___x_5552_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_5552_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4(void){
_start:
{
lean_object* v___x_5553_; lean_object* v___f_5554_; lean_object* v___f_5555_; 
v___x_5553_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__3);
v___f_5554_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__1));
v___f_5555_ = lean_alloc_closure((void*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___lam__4___boxed), 5, 2);
lean_closure_set(v___f_5555_, 0, v___f_5554_);
lean_closure_set(v___f_5555_, 1, v___x_5553_);
return v___f_5555_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5(void){
_start:
{
lean_object* v___f_5556_; lean_object* v___f_5557_; lean_object* v___f_5558_; lean_object* v___x_5559_; 
v___f_5556_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__2));
v___f_5557_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__4);
v___f_5558_ = ((lean_object*)(l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__1));
v___x_5559_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5559_, 0, v___f_5558_);
lean_ctor_set(v___x_5559_, 1, v___f_5557_);
lean_ctor_set(v___x_5559_, 2, v___f_5556_);
return v___x_5559_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg(){
_start:
{
lean_object* v___x_5561_; 
v___x_5561_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___closed__5);
return v___x_5561_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg___boxed(lean_object* v___dummy_5562_){
_start:
{
lean_object* v_res_5563_; 
v_res_5563_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg();
return v_res_5563_;
}
}
static lean_object* _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0(void){
_start:
{
lean_object* v___x_5564_; 
v___x_5564_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___redArg();
return v___x_5564_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited(lean_object* v_00_u03b1_5565_, lean_object* v_inst_5566_){
_start:
{
lean_object* v___x_5567_; 
v___x_5567_ = lean_obj_once(&l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0, &l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0_once, _init_l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___closed__0);
return v___x_5567_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited___boxed(lean_object* v_00_u03b1_5568_, lean_object* v_inst_5569_){
_start:
{
lean_object* v_res_5570_; 
v_res_5570_ = l_Std_Broadcast_Receiver_instAsyncWriteOfInhabited(v_00_u03b1_5568_, v_inst_5569_);
lean_dec(v_inst_5569_);
return v_res_5570_;
}
}
static lean_object* _init_l_Std_Broadcast_Sync_new___auto__3(void){
_start:
{
lean_object* v___x_5571_; 
v___x_5571_ = lean_obj_once(&l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26, &l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26_once, _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1___closed__26);
return v___x_5571_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___redArg(lean_object* v_capacity_5572_){
_start:
{
lean_object* v___x_5574_; 
v___x_5574_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_5572_);
return v___x_5574_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___redArg___boxed(lean_object* v_capacity_5575_, lean_object* v_a_5576_){
_start:
{
lean_object* v_res_5577_; 
v_res_5577_ = l_Std_Broadcast_Sync_new___redArg(v_capacity_5575_);
return v_res_5577_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new(lean_object* v_00_u03b1_5578_, lean_object* v_capacity_5579_, lean_object* v_h_5580_){
_start:
{
lean_object* v___x_5582_; 
v___x_5582_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_new___redArg(v_capacity_5579_);
return v___x_5582_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_new___boxed(lean_object* v_00_u03b1_5583_, lean_object* v_capacity_5584_, lean_object* v_h_5585_, lean_object* v_a_5586_){
_start:
{
lean_object* v_res_5587_; 
v_res_5587_ = l_Std_Broadcast_Sync_new(v_00_u03b1_5583_, v_capacity_5584_, v_h_5585_);
return v_res_5587_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___redArg(lean_object* v_ch_5588_, lean_object* v_v_5589_){
_start:
{
lean_object* v___x_5591_; 
v___x_5591_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_5588_, v_v_5589_);
return v___x_5591_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___redArg___boxed(lean_object* v_ch_5592_, lean_object* v_v_5593_, lean_object* v_a_5594_){
_start:
{
lean_object* v_res_5595_; 
v_res_5595_ = l_Std_Broadcast_Sync_trySend___redArg(v_ch_5592_, v_v_5593_);
return v_res_5595_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend(lean_object* v_00_u03b1_5596_, lean_object* v_ch_5597_, lean_object* v_v_5598_){
_start:
{
lean_object* v___x_5600_; 
v___x_5600_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_trySend___redArg(v_ch_5597_, v_v_5598_);
return v___x_5600_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_trySend___boxed(lean_object* v_00_u03b1_5601_, lean_object* v_ch_5602_, lean_object* v_v_5603_, lean_object* v_a_5604_){
_start:
{
lean_object* v_res_5605_; 
v_res_5605_ = l_Std_Broadcast_Sync_trySend(v_00_u03b1_5601_, v_ch_5602_, v_v_5603_);
return v_res_5605_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___redArg(lean_object* v_ch_5607_, lean_object* v_v_5608_){
_start:
{
lean_object* v___f_5610_; lean_object* v___x_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; uint8_t v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; 
v___f_5610_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5611_ = ((lean_object*)(l_Std_Broadcast_Sync_send___redArg___closed__0));
v___x_5612_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5607_, v_v_5608_);
v___x_5613_ = lean_unsigned_to_nat(0u);
v___x_5614_ = 1;
v___x_5615_ = lean_io_bind_task(v___x_5612_, v___f_5610_, v___x_5613_, v___x_5614_);
v___x_5616_ = lean_io_wait(v___x_5615_);
v___x_5617_ = l_IO_ofExcept___redArg(v___x_5611_, v___x_5616_);
return v___x_5617_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___redArg___boxed(lean_object* v_ch_5618_, lean_object* v_v_5619_, lean_object* v_a_5620_){
_start:
{
lean_object* v_res_5621_; 
v_res_5621_ = l_Std_Broadcast_Sync_send___redArg(v_ch_5618_, v_v_5619_);
return v_res_5621_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send(lean_object* v_00_u03b1_5622_, lean_object* v_ch_5623_, lean_object* v_v_5624_){
_start:
{
lean_object* v___f_5626_; lean_object* v___x_5627_; lean_object* v___x_5628_; lean_object* v___x_5629_; uint8_t v___x_5630_; lean_object* v___x_5631_; lean_object* v___x_5632_; lean_object* v___x_5633_; 
v___f_5626_ = ((lean_object*)(l_Std_Broadcast_send___redArg___closed__0));
v___x_5627_ = ((lean_object*)(l_Std_Broadcast_Sync_send___redArg___closed__0));
v___x_5628_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_send___redArg(v_ch_5623_, v_v_5624_);
v___x_5629_ = lean_unsigned_to_nat(0u);
v___x_5630_ = 1;
v___x_5631_ = lean_io_bind_task(v___x_5628_, v___f_5626_, v___x_5629_, v___x_5630_);
v___x_5632_ = lean_io_wait(v___x_5631_);
v___x_5633_ = l_IO_ofExcept___redArg(v___x_5627_, v___x_5632_);
return v___x_5633_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_send___boxed(lean_object* v_00_u03b1_5634_, lean_object* v_ch_5635_, lean_object* v_v_5636_, lean_object* v_a_5637_){
_start:
{
lean_object* v_res_5638_; 
v_res_5638_ = l_Std_Broadcast_Sync_send(v_00_u03b1_5634_, v_ch_5635_, v_v_5636_);
return v_res_5638_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___redArg(lean_object* v_ch_5639_){
_start:
{
lean_object* v___x_5641_; 
v___x_5641_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5639_);
return v___x_5641_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___redArg___boxed(lean_object* v_ch_5642_, lean_object* v_a_5643_){
_start:
{
lean_object* v_res_5644_; 
v_res_5644_ = l_Std_Broadcast_Sync_Receiver_tryRecv___redArg(v_ch_5642_);
return v_res_5644_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv(lean_object* v_00_u03b1_5645_, lean_object* v_ch_5646_){
_start:
{
lean_object* v___x_5648_; 
v___x_5648_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_tryRecv___redArg(v_ch_5646_);
return v___x_5648_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_tryRecv___boxed(lean_object* v_00_u03b1_5649_, lean_object* v_ch_5650_, lean_object* v_a_5651_){
_start:
{
lean_object* v_res_5652_; 
v_res_5652_ = l_Std_Broadcast_Sync_Receiver_tryRecv(v_00_u03b1_5649_, v_ch_5650_);
return v_res_5652_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___redArg(lean_object* v_ch_5653_){
_start:
{
lean_object* v___x_5655_; lean_object* v___x_5656_; 
v___x_5655_ = l___private_Std_Sync_Broadcast_0__Std_Bounded_Receiver_recv___redArg(v_ch_5653_);
v___x_5656_ = lean_io_wait(v___x_5655_);
return v___x_5656_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___redArg___boxed(lean_object* v_ch_5657_, lean_object* v_a_5658_){
_start:
{
lean_object* v_res_5659_; 
v_res_5659_ = l_Std_Broadcast_Sync_Receiver_recv___redArg(v_ch_5657_);
return v_res_5659_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv(lean_object* v_00_u03b1_5660_, lean_object* v_inst_5661_, lean_object* v_ch_5662_){
_start:
{
lean_object* v___x_5664_; 
v___x_5664_ = l_Std_Broadcast_Sync_Receiver_recv___redArg(v_ch_5662_);
return v___x_5664_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_recv___boxed(lean_object* v_00_u03b1_5665_, lean_object* v_inst_5666_, lean_object* v_ch_5667_, lean_object* v_a_5668_){
_start:
{
lean_object* v_res_5669_; 
v_res_5669_ = l_Std_Broadcast_Sync_Receiver_recv(v_00_u03b1_5665_, v_inst_5666_, v_ch_5667_);
lean_dec(v_inst_5666_);
return v_res_5669_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__1(lean_object* v_toPure_5670_, lean_object* v_b_5671_, lean_object* v_f_5672_, lean_object* v_toBind_5673_, lean_object* v___f_5674_, lean_object* v_a_5675_){
_start:
{
if (!lean_is_scalar(v_a_5675_))
{
lean_object* v_val_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; 
lean_dec(v_toPure_5670_);
v_val_5677_ = lean_ctor_get(v_a_5675_, 0);
lean_inc(v_val_5677_);
lean_dec_ref_known(v_a_5675_, 1);
v___x_5678_ = lean_apply_2(v_f_5672_, v_val_5677_, v_b_5671_);
v___x_5679_ = lean_apply_4(v_toBind_5673_, lean_box(0), lean_box(0), v___x_5678_, v___f_5674_);
return v___x_5679_;
}
else
{
lean_object* v___x_5676_; 
lean_dec(v___f_5674_);
lean_dec(v_toBind_5673_);
lean_dec(v_f_5672_);
v___x_5676_ = lean_apply_2(v_toPure_5670_, lean_box(0), v_b_5671_);
return v___x_5676_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg(lean_object* v_inst_5680_, lean_object* v_inst_5681_, lean_object* v_inst_5682_, lean_object* v_ch_5683_, lean_object* v_f_5684_, lean_object* v_b_5685_){
_start:
{
lean_object* v_toApplicative_5686_; lean_object* v_toBind_5687_; lean_object* v_toPure_5688_; lean_object* v___x_5689_; lean_object* v___x_5690_; lean_object* v___f_5691_; lean_object* v___f_5692_; lean_object* v___x_5693_; 
v_toApplicative_5686_ = lean_ctor_get(v_inst_5681_, 0);
v_toBind_5687_ = lean_ctor_get(v_inst_5681_, 1);
lean_inc_n(v_toBind_5687_, 2);
v_toPure_5688_ = lean_ctor_get(v_toApplicative_5686_, 1);
lean_inc_n(v_toPure_5688_, 2);
lean_inc_ref(v_ch_5683_);
lean_inc(v_inst_5680_);
v___x_5689_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_recv___boxed), 4, 3);
lean_closure_set(v___x_5689_, 0, lean_box(0));
lean_closure_set(v___x_5689_, 1, v_inst_5680_);
lean_closure_set(v___x_5689_, 2, v_ch_5683_);
lean_inc(v_inst_5682_);
v___x_5690_ = lean_apply_2(v_inst_5682_, lean_box(0), v___x_5689_);
lean_inc(v_f_5684_);
v___f_5691_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__0), 7, 6);
lean_closure_set(v___f_5691_, 0, v_toPure_5688_);
lean_closure_set(v___f_5691_, 1, v_inst_5680_);
lean_closure_set(v___f_5691_, 2, v_inst_5681_);
lean_closure_set(v___f_5691_, 3, v_inst_5682_);
lean_closure_set(v___f_5691_, 4, v_ch_5683_);
lean_closure_set(v___f_5691_, 5, v_f_5684_);
v___f_5692_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__1), 6, 5);
lean_closure_set(v___f_5692_, 0, v_toPure_5688_);
lean_closure_set(v___f_5692_, 1, v_b_5685_);
lean_closure_set(v___f_5692_, 2, v_f_5684_);
lean_closure_set(v___f_5692_, 3, v_toBind_5687_);
lean_closure_set(v___f_5692_, 4, v___f_5691_);
v___x_5693_ = lean_apply_4(v_toBind_5687_, lean_box(0), lean_box(0), v___x_5690_, v___f_5692_);
return v___x_5693_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn___redArg___lam__0(lean_object* v_toPure_5694_, lean_object* v_inst_5695_, lean_object* v_inst_5696_, lean_object* v_inst_5697_, lean_object* v_ch_5698_, lean_object* v_f_5699_, lean_object* v_____do__lift_5700_){
_start:
{
if (lean_ptr_tag(v_____do__lift_5700_) == 0)
{
lean_object* v_a_5701_; lean_object* v___x_5702_; 
lean_dec(v_f_5699_);
lean_dec_ref(v_ch_5698_);
lean_dec(v_inst_5697_);
lean_dec_ref(v_inst_5696_);
lean_dec(v_inst_5695_);
v_a_5701_ = lean_ctor_get(v_____do__lift_5700_, 0);
lean_inc(v_a_5701_);
lean_dec_ref_known(v_____do__lift_5700_, 1);
v___x_5702_ = lean_apply_2(v_toPure_5694_, lean_box(0), v_a_5701_);
return v___x_5702_;
}
else
{
lean_object* v_a_5703_; lean_object* v___x_5704_; 
lean_dec(v_toPure_5694_);
v_a_5703_ = lean_ctor_get(v_____do__lift_5700_, 0);
lean_inc(v_a_5703_);
lean_dec_ref_known(v_____do__lift_5700_, 1);
v___x_5704_ = l_Std_Broadcast_Sync_Receiver_forIn___redArg(v_inst_5695_, v_inst_5696_, v_inst_5697_, v_ch_5698_, v_f_5699_, v_a_5703_);
return v___x_5704_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_forIn(lean_object* v_00_u03b1_5705_, lean_object* v_m_5706_, lean_object* v_00_u03b2_5707_, lean_object* v_inst_5708_, lean_object* v_inst_5709_, lean_object* v_inst_5710_, lean_object* v_ch_5711_, lean_object* v_f_5712_, lean_object* v_b_5713_){
_start:
{
lean_object* v___x_5714_; 
v___x_5714_ = l_Std_Broadcast_Sync_Receiver_forIn___redArg(v_inst_5708_, v_inst_5709_, v_inst_5710_, v_ch_5711_, v_f_5712_, v_b_5713_);
return v___x_5714_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0(lean_object* v_inst_5715_, lean_object* v_inst_5716_, lean_object* v_inst_5717_, lean_object* v_00_u03b2_5718_, lean_object* v_ch_5719_, lean_object* v_b_5720_, lean_object* v_f_5721_){
_start:
{
lean_object* v___x_5722_; 
v___x_5722_ = l_Std_Broadcast_Sync_Receiver_forIn___redArg(v_inst_5715_, v_inst_5716_, v_inst_5717_, v_ch_5719_, v_f_5721_, v_b_5720_);
return v___x_5722_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg(lean_object* v_inst_5723_, lean_object* v_inst_5724_, lean_object* v_inst_5725_){
_start:
{
lean_object* v___f_5726_; 
v___f_5726_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5726_, 0, v_inst_5723_);
lean_closure_set(v___f_5726_, 1, v_inst_5724_);
lean_closure_set(v___f_5726_, 2, v_inst_5725_);
return v___f_5726_;
}
}
LEAN_EXPORT lean_object* l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO(lean_object* v_00_u03b1_5727_, lean_object* v_m_5728_, lean_object* v_inst_5729_, lean_object* v_inst_5730_, lean_object* v_inst_5731_){
_start:
{
lean_object* v___f_5732_; 
v___f_5732_ = lean_alloc_closure((void*)(l_Std_Broadcast_Sync_Receiver_instForInOfInhabitedOfMonadOfMonadLiftTBaseIO___redArg___lam__0), 7, 3);
lean_closure_set(v___f_5732_, 0, v_inst_5729_);
lean_closure_set(v___f_5732_, 1, v_inst_5730_);
lean_closure_set(v___f_5732_, 2, v_inst_5731_);
return v___f_5732_;
}
}
lean_object* runtime_initialize_Std_Data(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Queue(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Vector(uint8_t builtin);
lean_object* runtime_initialize_Std_Sync_Mutex(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_IO(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Sync_Broadcast(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Queue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_Mutex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Sync_Broadcast(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1 = _init_l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1();
lean_mark_persistent(l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1);
l_Std_Broadcast_new___auto__1 = _init_l_Std_Broadcast_new___auto__1();
lean_mark_persistent(l_Std_Broadcast_new___auto__1);
l_Std_Broadcast_Sync_new___auto__3 = _init_l_Std_Broadcast_Sync_new___auto__3();
lean_mark_persistent(l_Std_Broadcast_Sync_new___auto__3);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data(uint8_t builtin);
lean_object* initialize_Init_Data_Queue(uint8_t builtin);
lean_object* initialize_Init_Data_Vector(uint8_t builtin);
lean_object* initialize_Std_Sync_Mutex(uint8_t builtin);
lean_object* initialize_Std_Async_IO(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Sync_Broadcast(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Queue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Vector(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Sync_Mutex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_Broadcast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Sync_Broadcast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Sync_Broadcast(builtin);
}
#ifdef __cplusplus
}
#endif
